"""Reproducible Clean-Room Release Bundler for Lean 4 Proof Artifacts.

Audits every ``.lean`` file under a target directory, runs parallel ``lean`` +
``leanchecker --fresh`` + ``#print axioms`` verification, checks optional TDB
SHA-256 lockfiles, and writes:
  - ``VERIFICATION_MANIFEST.json`` (machine-verifiable checksums, Lean version,
    exact kernel axioms per theorem, and per-file audit/verify status)
  - ``VERIFICATION_SUMMARY.md`` (concise human-readable badge & audit table)
"""

from __future__ import annotations

import datetime as _dt
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .audit import sha256_file, verify_tdb_lockfile
from .verify import LeanVerifier, ParallelLeanPool, VerifyResult


@dataclass(frozen=True)
class BundleResult:
    """Result of bundling and verifying a directory of Lean 4 proofs."""

    ok: bool
    root_dir: str
    manifest_path: str
    summary_path: str
    manifest: Dict[str, Any]
    summary_markdown: str

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "root_dir": self.root_dir,
            "manifest_path": self.manifest_path,
            "summary_path": self.summary_path,
            "manifest": self.manifest,
        }


def discover_lean_files(root_dir: str | Path) -> List[Path]:
    """Return sorted ``.lean`` files under ``root_dir`` excluding hidden/build directories."""
    root = Path(root_dir).resolve()
    files: List[Path] = []
    skip_dirs = {".git", ".lake", "build", "__pycache__", ".venv", "venv"}
    for path in root.rglob("*.lean"):
        if any(part in skip_dirs or part.startswith(".") for part in path.relative_to(root).parts[:-1]):
            continue
        if path.is_file():
            files.append(path)
    files.sort(key=lambda p: p.relative_to(root).as_posix())
    return files


def render_verification_summary(manifest: Dict[str, Any]) -> str:
    """Render a clean Markdown verification summary with a status badge."""
    passed = bool(manifest.get("ok", False))
    n_files = int(manifest.get("n_files", 0))
    n_passed = int(manifest.get("n_passed", 0))
    lean_ver = str(manifest.get("lean_version", "unknown"))
    chk_avail = bool(manifest.get("leanchecker_available", False))
    badge_color = "brightgreen" if passed else "red"
    badge_label = f"verified-{n_passed}%2F{n_files}" if passed else f"failed-{n_passed}%2F{n_files}"
    badge_url = f"https://img.shields.io/badge/lean--forge-{badge_label}-{badge_color}"

    lines = [
        "# Lean 4 Clean-Room Verification Summary",
        "",
        f"![lean-forge verification]({badge_url})",
        "",
        f"- **Status:** {'PASS' if passed else 'FAIL'} ({n_passed}/{n_files} files verified)",
        f"- **Lean Toolchain:** `{lean_ver}`",
        f"- **`leanchecker --fresh`:** {'enabled & passed' if (chk_avail and passed) else ('available' if chk_avail else 'not installed')}",
        f"- **Generated (UTC):** `{manifest.get('generated_utc', '')}`",
        f"- **Bundle Wall Time:** `{manifest.get('wall_ms', 0.0):.1f} ms`",
        "",
        "| File | SHA-256 (short) | Audit | Lean | `leanchecker --fresh` | Axioms | Time (ms) |",
        "| --- | --- | --- | --- | --- | --- | ---: |",
    ]
    for entry in manifest.get("files", []):
        rel = entry["file"]
        short_sha = entry["sha256"][:12]
        aud = "PASS" if entry["passed_audit"] else "FAIL"
        ln = "PASS" if entry["passed_lean"] else "FAIL"
        chk_val = entry["passed_leanchecker"]
        chk_s = "PASS" if chk_val is True else ("SKIP" if chk_val is None else "FAIL")
        ax_val = entry["passed_axioms"]
        ax_s = "PASS" if ax_val is True else ("SKIP" if ax_val is None else "FAIL")
        lines.append(
            f"| `{rel}` | `{short_sha}` | {aud} | {ln} | {chk_s} | {ax_s} | {entry['total_ms']:.1f} |"
        )
    lines.append("")
    return "\n".join(lines)


def bundle_directory(
    root_dir: str | Path,
    *,
    output_dir: Optional[str | Path] = None,
    strict_warnings: bool = True,
    run_leanchecker: bool = True,
    leanchecker_fresh: bool = True,
    check_axioms: bool = True,
    max_workers: int = 4,
    tdb_lockfile: Optional[str | Path] = None,
    timeout_s: float = 60.0,
) -> BundleResult:
    """Audit, verify, and emit ``VERIFICATION_MANIFEST.json`` + ``VERIFICATION_SUMMARY.md``."""
    root = Path(root_dir).resolve()
    out_dir = Path(output_dir).resolve() if output_dir is not None else root
    out_dir.mkdir(parents=True, exist_ok=True)

    tdb_check: Optional[Dict[str, Any]] = None
    tdb_ok = True
    if tdb_lockfile is not None:
        res_lock = verify_tdb_lockfile(root, tdb_lockfile)
        tdb_check = res_lock.to_dict()
        tdb_ok = res_lock.ok

    lean_files = discover_lean_files(root)
    verifier = LeanVerifier(
        strict_warnings=strict_warnings,
        run_leanchecker=run_leanchecker,
        leanchecker_fresh=leanchecker_fresh,
        check_axioms=check_axioms,
        timeout_s=timeout_s,
    )
    pool = ParallelLeanPool(max_workers=max_workers, verifier=verifier)
    results_map, wall_ms = pool.verify_files(lean_files)

    file_records: List[Dict[str, Any]] = []
    n_passed = 0
    for fpath in lean_files:
        rel = fpath.relative_to(root).as_posix()
        res: VerifyResult = results_map[str(fpath)]
        if res.ok:
            n_passed += 1
        axioms_map: Dict[str, List[str]] = {}
        if res.axioms is not None:
            axioms_map = {k: list(v) for k, v in res.axioms.axioms_by_theorem.items()}
        file_records.append({
            "file": rel,
            "sha256": sha256_file(fpath),
            "bytes": fpath.stat().st_size,
            "ok": res.ok,
            "passed_audit": res.passed_audit,
            "passed_lean": res.passed_lean,
            "passed_leanchecker": res.passed_leanchecker,
            "passed_axioms": res.passed_axioms,
            "declared_theorems": list(res.audit.declared_theorems),
            "axioms_by_theorem": axioms_map,
            "audit_issues": [i.to_dict() for i in res.audit.issues],
            "errors": list(res.errors),
            "lean_compile_ms": round(res.lean_compile_ms, 2),
            "leanchecker_ms": round(res.leanchecker_ms, 2),
            "axiom_check_ms": round(res.axiom_check_ms, 2),
            "total_ms": round(res.total_ms, 2),
        })

    all_ok = tdb_ok and (len(lean_files) > 0) and (n_passed == len(lean_files))
    manifest: Dict[str, Any] = {
        "schema": "lean-forge.verification-manifest.v1",
        "ok": all_ok,
        "generated_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lean_version": verifier.lean_version,
        "leanchecker_available": verifier.has_leanchecker,
        "strict_warnings": strict_warnings,
        "n_files": len(lean_files),
        "n_passed": n_passed,
        "wall_ms": round(wall_ms, 2),
        "tdb_lock_check": tdb_check,
        "files": file_records,
    }

    manifest_path = out_dir / "VERIFICATION_MANIFEST.json"
    summary_path = out_dir / "VERIFICATION_SUMMARY.md"
    summary_md = render_verification_summary(manifest)
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    summary_path.write_text(summary_md, encoding="utf-8")

    return BundleResult(
        ok=all_ok,
        root_dir=str(root),
        manifest_path=str(manifest_path),
        summary_path=str(summary_path),
        manifest=manifest,
        summary_markdown=summary_md,
    )


def verify_manifest(
    root_dir: str | Path,
    manifest_path: str | Path,
    *,
    allow_extra_files: bool = False,
) -> Dict[str, Any]:
    """Check that every ``.lean`` file in ``root_dir`` matches ``VERIFICATION_MANIFEST.json``."""
    root = Path(root_dir).resolve()
    manifest = json.loads(Path(manifest_path).read_text(encoding="utf-8"))
    expected_map = {entry["file"]: entry for entry in manifest.get("files", [])}
    actual_files = {p.relative_to(root).as_posix(): p for p in discover_lean_files(root)}

    missing: List[str] = []
    mismatched: List[Dict[str, str]] = []
    extra: List[str] = []

    for rel, entry in sorted(expected_map.items()):
        p = actual_files.get(rel)
        if p is None:
            missing.append(rel)
            continue
        actual_sha = sha256_file(p)
        if actual_sha != entry["sha256"]:
            mismatched.append({"file": rel, "expected": entry["sha256"], "actual": actual_sha})

    for rel in sorted(actual_files):
        if rel not in expected_map:
            extra.append(rel)

    ok = (
        bool(manifest.get("ok", False))
        and not missing
        and not mismatched
        and (allow_extra_files or not extra)
    )
    return {
        "ok": ok,
        "manifest_ok": bool(manifest.get("ok", False)),
        "checked_files": len(expected_map),
        "missing_files": missing,
        "mismatched_files": mismatched,
        "extra_files": extra,
    }


__all__ = [
    "BundleResult",
    "bundle_directory",
    "discover_lean_files",
    "render_verification_summary",
    "verify_manifest",
]
