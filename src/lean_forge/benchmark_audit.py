"""Directory-scale spec-vacuity and integrity benchmark auditor for Lean 4 suites.

Designed to audit any directory of Lean 4 source files (such as public AI-prover
benchmarks like miniF2F / PutnamBench or internal formal-verification repositories)
and emit reproducible JSON + Markdown spec-vacuity scorecards.
"""

from __future__ import annotations

import json
import re
import time
from collections import Counter
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence

from .audit import AuditReport, audit_file, sha256_file, strip_lean_comments_and_strings
from .bundle import discover_lean_files
from .multi_kernel import discover_kernel_binaries, verify_file_multi_kernel
from .verify import LeanVerifier, resolve_lean_binaries

_THEOREM_DECL_RE = re.compile(
    r"(?:^|\n)\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(?:theorem|lemma)\s+(?:«[^»]+»|[^\W\d][\w'.]*)"
)


@dataclass(frozen=True)
class FileBenchmarkEntry:
    path: str
    rel_path: str
    sha256: str
    lines: int
    theorem_count: int
    static_ok: bool
    issue_codes: Tuple[str, ...]
    issue_count: int
    elapsed_ms: float
    live_verify_ok: Optional[bool] = None
    multi_kernel_ok: Optional[bool] = None
    multi_kernel_passed: int = 0
    multi_kernel_total: int = 0

    def to_dict(self) -> Dict[str, Any]:
        d = asdict(self)
        d["issue_codes"] = list(self.issue_codes)
        return d


@dataclass(frozen=True)
class BenchmarkAuditScorecard:
    root: str
    total_files: int
    clean_files: int
    flagged_files: int
    total_lines: int
    total_theorems: int
    total_issues: int
    elapsed_ms: float
    issue_code_counts: Dict[str, int]
    available_kernels: List[str]
    live_verified: bool
    multi_kernel_checked: bool
    entries: List[FileBenchmarkEntry] = field(default_factory=list)

    @property
    def clean_rate(self) -> float:
        return (self.clean_files / self.total_files) if self.total_files else 1.0

    def to_dict(self) -> Dict[str, Any]:
        return {
            "root": self.root,
            "total_files": self.total_files,
            "clean_files": self.clean_files,
            "flagged_files": self.flagged_files,
            "clean_rate": round(self.clean_rate, 6),
            "total_lines": self.total_lines,
            "total_theorems": self.total_theorems,
            "total_issues": self.total_issues,
            "elapsed_ms": round(self.elapsed_ms, 3),
            "issue_code_counts": dict(self.issue_code_counts),
            "available_kernels": list(self.available_kernels),
            "live_verified": self.live_verified,
            "multi_kernel_checked": self.multi_kernel_checked,
            "entries": [e.to_dict() for e in self.entries],
        }


def _count_theorems(source: str) -> int:
    code, _ = strip_lean_comments_and_strings(source)
    return len(_THEOREM_DECL_RE.findall(code))


def audit_benchmark_directory(
    root: str | Path,
    *,
    files: Optional[Sequence[str | Path]] = None,
    max_files: Optional[int] = None,
    live_verify: bool = False,
    run_multi_kernel: bool = False,
    timeout_s: float = 120.0,
) -> BenchmarkAuditScorecard:
    """Audit a directory (or explicit list) of Lean 4 files and return a scorecard."""
    t0 = time.perf_counter()
    root_path = Path(root).resolve()
    if files is not None:
        targets = [Path(f).resolve() for f in files]
    else:
        targets = discover_lean_files(root_path)
    if max_files is not None:
        targets = targets[: max(0, int(max_files))]

    kernels_map = discover_kernel_binaries()
    available_kernels = sorted(k for k, v in kernels_map.items() if v)

    verifier: Optional[LeanVerifier] = None
    if live_verify:
        lean_bin, _ = resolve_lean_binaries()
        if lean_bin:
            verifier = LeanVerifier(
                strict_warnings=True,
                run_leanchecker=True,
                check_axioms=True,
                timeout_s=timeout_s,
            )

    entries: List[FileBenchmarkEntry] = []
    code_counts: Counter[str] = Counter()
    total_lines = 0
    total_theorems = 0
    total_issues = 0
    clean_files = 0

    for fp in targets:
        ft0 = time.perf_counter()
        text = fp.read_text(encoding="utf-8", errors="replace")
        n_lines = len(text.splitlines())
        n_thms = _count_theorems(text)
        rep: AuditReport = audit_file(fp)
        codes = tuple(sorted(set(rep.issue_codes)))
        for issue in rep.issues:
            code_counts[issue.code] += 1

        live_ok: Optional[bool] = None
        if verifier is not None and rep.ok:
            vres = verifier.verify_file(fp)
            live_ok = bool(vres.ok)

        mk_ok: Optional[bool] = None
        mk_passed = 0
        mk_total = 0
        if run_multi_kernel and rep.ok and kernels_map.get("leanexport"):
            mk_rep = verify_file_multi_kernel(fp, timeout_s=timeout_s)
            mk_ok = bool(mk_rep.ok)
            mk_total = len(mk_rep.verdicts)
            mk_passed = sum(1 for v in mk_rep.verdicts if v.ok)

        try:
            rel = str(fp.relative_to(root_path))
        except ValueError:
            rel = fp.name

        elapsed_file_ms = (time.perf_counter() - ft0) * 1000.0
        entry = FileBenchmarkEntry(
            path=str(fp),
            rel_path=rel,
            sha256=sha256_file(fp),
            lines=n_lines,
            theorem_count=n_thms,
            static_ok=rep.ok,
            issue_codes=codes,
            issue_count=len(rep.issues),
            elapsed_ms=round(elapsed_file_ms, 3),
            live_verify_ok=live_ok,
            multi_kernel_ok=mk_ok,
            multi_kernel_passed=mk_passed,
            multi_kernel_total=mk_total,
        )
        entries.append(entry)
        total_lines += n_lines
        total_theorems += n_thms
        total_issues += len(rep.issues)
        if rep.ok and (live_ok is not False) and (mk_ok is not False):
            clean_files += 1

    total_ms = (time.perf_counter() - t0) * 1000.0
    return BenchmarkAuditScorecard(
        root=str(root_path),
        total_files=len(entries),
        clean_files=clean_files,
        flagged_files=len(entries) - clean_files,
        total_lines=total_lines,
        total_theorems=total_theorems,
        total_issues=total_issues,
        elapsed_ms=total_ms,
        issue_code_counts=dict(sorted(code_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        available_kernels=available_kernels,
        live_verified=bool(verifier is not None),
        multi_kernel_checked=bool(run_multi_kernel and kernels_map.get("leanexport")),
        entries=entries,
    )


def render_scorecard_markdown(scorecard: BenchmarkAuditScorecard) -> str:
    """Render a BenchmarkAuditScorecard as a clean GitHub-Flavored Markdown table."""
    lines: List[str] = [
        "# `lean-forge` Spec-Vacuity & Integrity Benchmark Scorecard",
        "",
        f"- **Root:** `{scorecard.root}`",
        f"- **Files audited:** `{scorecard.total_files}` (`{scorecard.clean_files}` CLEAN, `{scorecard.flagged_files}` FLAGGED, `{scorecard.clean_rate * 100:.1f}%` clean)",
        f"- **Scope:** `{scorecard.total_lines:,}` lines, `{scorecard.total_theorems:,}` theorems/lemmas",
        f"- **Total findings:** `{scorecard.total_issues}` (`{scorecard.elapsed_ms:.1f} ms` total)",
        f"- **Live Lean / Multi-Kernel:** live=`{scorecard.live_verified}`, multi-kernel=`{scorecard.multi_kernel_checked}` (detected binaries: `{', '.join(scorecard.available_kernels) or 'static-only'}`)",
        "",
    ]
    if scorecard.issue_code_counts:
        lines += [
            "## Finding Breakdown",
            "",
            "| Violation Code | Count |",
            "|---|---:|",
        ]
        for code, cnt in scorecard.issue_code_counts.items():
            lines.append(f"| `{code}` | {cnt} |")
        lines.append("")

    lines += [
        "## Per-File Scorecard",
        "",
        "| File | Lines | Theorems | Static Audit | Findings | SHA-256 (12) | Time (ms) |",
        "|---|---:|---:|---|---|---|---:|",
    ]
    for e in scorecard.entries:
        status = "CLEAN" if e.static_ok else "FLAGGED"
        findings = ", ".join(e.issue_codes) if e.issue_codes else "none"
        lines.append(
            f"| `{e.rel_path}` | {e.lines} | {e.theorem_count} | **{status}** | {findings} | `{e.sha256[:12]}` | {e.elapsed_ms:.2f} |"
        )
    lines.append("")
    return "\n".join(lines)


def write_scorecard_outputs(
    scorecard: BenchmarkAuditScorecard,
    *,
    json_out: Optional[str | Path] = None,
    md_out: Optional[str | Path] = None,
) -> None:
    """Persist scorecard to JSON and/or Markdown files."""
    if json_out is not None:
        p = Path(json_out)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(scorecard.to_dict(), indent=2) + "\n", encoding="utf-8")
    if md_out is not None:
        p = Path(md_out)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(render_scorecard_markdown(scorecard), encoding="utf-8")
