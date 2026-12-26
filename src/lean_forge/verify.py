"""Fast Parallel Lean 4 Verification, `leanchecker --fresh` Kernel Replay, and Axiom Checking.

Provides three complementary verification engines using only the Python standard library:
1. ``LeanVerifier``: Audits source, compiles to ``.olean`` with ``lean -DwarningAsError=true``,
   runs independent ``leanchecker --fresh`` kernel replay, and verifies ``#print axioms`` is
   strictly a subset of ``{propext, Classical.choice, Quot.sound}``.
2. ``ParallelLeanPool``: Runs ``LeanVerifier`` across a configurable worker pool for fast
   multi-file or multi-candidate verification.
3. ``PersistentLeanServer``: Keeps a live ``lean --server`` LSP process warm in memory with
   an elaborated preamble so incremental theorem verification takes milliseconds instead of
   paying cold-start overhead on every check.
"""

from __future__ import annotations

import atexit
import concurrent.futures
import json
import os
import queue
import re
import shutil
import signal
import subprocess
import tempfile
import threading
import time
import weakref
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .audit import (
    STANDARD_LEAN_AXIOMS,
    AuditReport,
    audit_source,
    sha256_text,
    strip_lean_comments_and_strings,
)
from .env_audit import (
    EnvironmentAuditReport,
    audit_olean_environment,
    discover_project_root,
    extract_local_imports,
    path_to_module_name,
    topological_import_waves,
)

_FORBIDDEN_AXIOM_SUBSTRINGS: Tuple[str, ...] = (
    "sorryAx",
    "ofReduceBool",
    "trustCompiler",
    "._native.",
)


def _safe_is_file(path: Path) -> bool:
    try:
        return path.is_file()
    except OSError:
        return False


def resolve_lean_binaries(
    lean_bin: str = "lean",
    leanchecker_bin: str = "leanchecker",
) -> Tuple[Optional[str], Optional[str]]:
    """Locate ``lean`` and ``leanchecker`` on PATH or ``~/.elan/bin``."""
    elan_dir = Path.home() / ".elan" / "bin"

    def _resolve_one(name: str) -> Optional[str]:
        if os.path.isabs(name) or "/" in name:
            p = Path(name)
            return str(p) if _safe_is_file(p) else None
        found = shutil.which(name)
        if found:
            return found
        cand = elan_dir / name
        if _safe_is_file(cand):
            return str(cand)
        return None

    return _resolve_one(lean_bin), _resolve_one(leanchecker_bin)


def get_lean_version(lean_bin: Optional[str] = None, timeout_s: float = 10.0) -> str:
    """Return the single-line ``lean --version`` string, or ``'unavailable'``."""
    resolved = lean_bin or resolve_lean_binaries()[0]
    if not resolved:
        return "unavailable"
    try:
        proc = subprocess.run(
            [resolved, "--version"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        out = (proc.stdout or proc.stderr or "").strip().splitlines()
        return out[0].strip() if out else "unknown"
    except Exception:
        return "unavailable"


def _extract_qualified_public_theorems(source: str) -> List[str]:
    """Extract fully-qualified public ``theorem``/``lemma`` names tracking ``namespace``/``section``/``end``."""
    code, _ = strip_lean_comments_and_strings(source)
    scope_stack: List[Tuple[str, List[str]]] = []
    theorems: List[str] = []
    ns_open_re = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
    sec_open_re = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
    end_re = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
    thm_re = re.compile(
        r"(?:^|\s)(?:@\[[^\]]*\]\s*)*"
        r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*)"
        r"(?:theorem|lemma)\s+(?P<name>«[^»]+»|[^\W\d][\w'.]*)"
    )

    for line in code.splitlines():
        m_open = ns_open_re.match(line)
        if m_open:
            parts = [p for p in m_open.group(1).split(".") if p]
            scope_stack.append(("namespace", parts))
            continue
        m_sec = sec_open_re.match(line)
        if m_sec:
            sec_name = m_sec.group(1)
            parts = [p for p in sec_name.split(".") if p] if sec_name else []
            scope_stack.append(("section", parts))
            continue
        m_end = end_re.match(line)
        if m_end:
            end_name = m_end.group(1)
            if end_name is None:
                if scope_stack:
                    scope_stack.pop()
            else:
                parts = [p for p in end_name.split(".") if p]
                # Pop matching named scope(s) from the top of the stack.
                rem = list(parts)
                while rem and scope_stack:
                    kind, sparts = scope_stack[-1]
                    if not sparts:
                        scope_stack.pop()
                        continue
                    if len(rem) >= len(sparts) and rem[-len(sparts) :] == sparts:
                        del rem[-len(sparts) :]
                        scope_stack.pop()
                    elif len(sparts) > len(rem) and sparts[-len(rem) :] == rem:
                        scope_stack[-1] = (kind, sparts[: -len(rem)])
                        rem.clear()
                    else:
                        break
            continue
        for m_thm in thm_re.finditer(line):
            mods = m_thm.group("mods").split()
            if "private" in mods:
                continue
            raw_name = m_thm.group("name")
            ns_parts = [p for kind, sparts in scope_stack if kind == "namespace" for p in sparts]
            full = ".".join(ns_parts + [raw_name]) if ns_parts else raw_name
            theorems.append(full)
    return list(dict.fromkeys(theorems))


def parse_print_axioms_output(text: str) -> Tuple[Dict[str, Tuple[str, ...]], List[Dict[str, Any]]]:
    """Parse ``#print axioms`` output into ``({theorem: axioms}, nonstandard_list)``."""
    joined_lines: List[str] = []
    for raw_ln in text.splitlines():
        s = raw_ln.strip()
        if not s:
            continue
        if joined_lines and (
            raw_ln.startswith("  ")
            or ("[" in joined_lines[-1] and "]" not in joined_lines[-1])
        ):
            joined_lines[-1] = joined_lines[-1] + " " + s
        else:
            joined_lines.append(s)

    axioms_by_thm: Dict[str, Tuple[str, ...]] = {}
    nonstandard: List[Dict[str, Any]] = []

    for ln in joined_lines:
        m_none = re.match(r"^'([^']+)'\s+does not depend on any axioms", ln)
        if m_none:
            axioms_by_thm[m_none.group(1)] = ()
            continue
        m_dep = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", ln)
        if m_dep:
            thm = m_dep.group(1)
            ax_items = tuple(a.strip() for a in m_dep.group(2).split(",") if a.strip())
            axioms_by_thm[thm] = ax_items
            bad = [
                a
                for a in ax_items
                if (a not in STANDARD_LEAN_AXIOMS)
                or any(tok in a for tok in _FORBIDDEN_AXIOM_SUBSTRINGS)
            ]
            if bad:
                nonstandard.append({"theorem": thm, "axioms": bad})
    return axioms_by_thm, nonstandard


@dataclass(frozen=True)
class AxiomReport:
    """Kernel axiom audit extracted via ``#print axioms``."""

    ran: bool
    ok: bool
    axioms_by_theorem: Dict[str, Tuple[str, ...]]
    nonstandard: Tuple[Dict[str, Any], ...]
    missing_theorems: Tuple[str, ...] = ()
    elapsed_ms: float = 0.0

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ran": self.ran,
            "ok": self.ok,
            "axioms_by_theorem": {k: list(v) for k, v in self.axioms_by_theorem.items()},
            "nonstandard": list(self.nonstandard),
            "missing_theorems": list(self.missing_theorems),
            "elapsed_ms": round(self.elapsed_ms, 2),
        }


@dataclass(frozen=True)
class VerifyResult:
    """End-to-end verification report for one Lean 4 file or source string."""

    ok: bool
    passed_audit: bool
    passed_lean: bool
    passed_leanchecker: Optional[bool]
    passed_axioms: Optional[bool]
    lean_compile_ms: float
    leanchecker_ms: float
    axiom_check_ms: float
    total_ms: float
    lean_version: str
    sha256: str
    audit: AuditReport
    axioms: Optional[AxiomReport]
    stdout: str = ""
    stderr: str = ""
    errors: Tuple[str, ...] = ()
    source_path: Optional[str] = None
    lean_called: bool = True
    passed_env_audit: Optional[bool] = None
    env_audit_ms: float = 0.0
    env_audit: Optional[EnvironmentAuditReport] = None

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "passed_audit": self.passed_audit,
            "passed_lean": self.passed_lean,
            "passed_leanchecker": self.passed_leanchecker,
            "passed_axioms": self.passed_axioms,
            "passed_env_audit": self.passed_env_audit,
            "lean_compile_ms": round(self.lean_compile_ms, 2),
            "leanchecker_ms": round(self.leanchecker_ms, 2),
            "axiom_check_ms": round(self.axiom_check_ms, 2),
            "env_audit_ms": round(self.env_audit_ms, 2),
            "total_ms": round(self.total_ms, 2),
            "lean_version": self.lean_version,
            "sha256": self.sha256,
            "source_path": self.source_path,
            "lean_called": self.lean_called,
            "errors": list(self.errors),
            "audit": self.audit.to_dict(),
            "axioms": self.axioms.to_dict() if self.axioms is not None else None,
            "env_audit": self.env_audit.to_dict() if self.env_audit is not None else None,
        }


def _run_cmd(
    args: Sequence[str],
    *,
    timeout_s: float,
    cwd: Optional[str] = None,
    env: Optional[Dict[str, str]] = None,
) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            list(args),
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(
            list(args),
            124,
            "",
            f"{Path(args[0]).name} timed out after {timeout_s:g}s",
        )


class LeanVerifier:
    """Standalone Lean 4 verifier combining hostile audit, ``lean``, ``leanchecker --fresh``, and ``#print axioms``."""

    def __init__(
        self,
        *,
        lean_bin: str = "lean",
        leanchecker_bin: str = "leanchecker",
        strict_warnings: bool = True,
        run_leanchecker: bool = True,
        leanchecker_fresh: bool = True,
        fresh_checker: Optional[bool] = None,
        allow_missing_leanchecker: bool = False,
        check_axioms: bool = True,
        check_environment: bool = True,
        allow_degraded_env_audit: bool = False,
        require_clean_audit: bool = True,
        timeout_s: float = 120.0,
        extra_lean_path: Optional[Sequence[str | Path]] = None,
    ) -> None:
        self.lean_bin, self.leanchecker_bin = resolve_lean_binaries(lean_bin, leanchecker_bin)
        self.strict_warnings = bool(strict_warnings)
        if fresh_checker is not None:
            self.leanchecker_fresh = bool(fresh_checker)
            self.run_leanchecker = True if fresh_checker else bool(run_leanchecker)
        else:
            self.run_leanchecker = bool(run_leanchecker)
            self.leanchecker_fresh = bool(leanchecker_fresh)
        self.allow_missing_leanchecker = bool(allow_missing_leanchecker)
        self.check_axioms = bool(check_axioms)
        self.check_environment = bool(check_environment)
        self.allow_degraded_env_audit = bool(allow_degraded_env_audit)
        self.require_clean_audit = bool(require_clean_audit)
        self.timeout_s = float(timeout_s)
        self.extra_lean_path = tuple(str(Path(p)) for p in (extra_lean_path or ()))
        self._lean_version: Optional[str] = None

    @property
    def lean_version(self) -> str:
        if self._lean_version is None:
            self._lean_version = get_lean_version(self.lean_bin)
        return self._lean_version

    @property
    def has_lean(self) -> bool:
        return self.lean_bin is not None

    @property
    def has_leanchecker(self) -> bool:
        return self.leanchecker_bin is not None

    def _build_env(self, *lead_dirs: Path) -> Dict[str, str]:
        env = dict(os.environ)
        parts = [str(d) for d in lead_dirs] + list(self.extra_lean_path)
        if env.get("LEAN_PATH"):
            parts.append(env["LEAN_PATH"])
        env["LEAN_PATH"] = os.pathsep.join(parts)
        return env

    def _run_axiom_check(
        self,
        source: str,
        theorem_names: Sequence[str],
        *,
        timeout_s: float,
        extra_dirs: Sequence[Path] = (),
    ) -> AxiomReport:
        if not self.lean_bin or not theorem_names:
            return AxiomReport(ran=False, ok=True, axioms_by_theorem={}, nonstandard=())

        t0 = time.perf_counter()
        print_lines = "\n".join(f"#print axioms {nm}" for nm in theorem_names)
        probe_src = source.rstrip() + "\n\n" + print_lines + "\n"
        with tempfile.TemporaryDirectory(prefix="lean_forge_axioms_") as td:
            td_path = Path(td)
            f_path = td_path / "AxiomCheck.lean"
            f_path.write_text(probe_src, encoding="utf-8")
            env = self._build_env(td_path, *extra_dirs)
            proc = _run_cmd(
                [self.lean_bin, "-R", str(td_path), str(f_path)],
                cwd=str(td_path),
                env=env,
                timeout_s=timeout_s,
            )
        elapsed_ms = (time.perf_counter() - t0) * 1e3
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        by_thm, nonstd = parse_print_axioms_output(combined)

        missing: List[str] = []
        for req in theorem_names:
            if req not in by_thm and not any(k.endswith(f".{req}") for k in by_thm):
                missing.append(req)

        ok = (proc.returncode == 0) and (len(nonstd) == 0) and (len(missing) == 0)
        return AxiomReport(
            ran=True,
            ok=ok,
            axioms_by_theorem=by_thm,
            nonstandard=tuple(nonstd),
            missing_theorems=tuple(missing),
            elapsed_ms=elapsed_ms,
        )

    def _run_post_compile_checks(
        self,
        *,
        module_name: str,
        source: str,
        build_dir: Path,
        env: Dict[str, str],
        theorem_names: Optional[Sequence[str]],
        use_chk: bool,
        use_fresh: bool,
        allow_missing_chk: bool,
        use_ax: bool,
        use_env_audit: bool,
        allow_degraded_env: bool,
        use_timeout: float,
        errors: List[str],
    ) -> Tuple[Optional[bool], float, Optional[AxiomReport], Optional[bool], float, Optional[EnvironmentAuditReport], Optional[bool], float, str, str]:
        """Run ``leanchecker``, Lean ``Environment`` walker, and axiom verification on a compiled ``.olean``."""
        chk_ms = 0.0
        passed_chk: Optional[bool] = None
        extra_stdout: List[str] = []
        extra_stderr: List[str] = []

        if use_chk:
            if self.leanchecker_bin is None:
                if allow_missing_chk:
                    passed_chk = None
                else:
                    passed_chk = False
                    flag = " --fresh" if use_fresh else ""
                    errors.append(
                        f"leanchecker{flag} binary not found on PATH or ~/.elan/bin "
                        "(fail-closed; pass run_leanchecker=False or allow_missing_leanchecker=True to opt out)"
                    )
            else:
                t_chk = time.perf_counter()
                chk_cmd = [self.leanchecker_bin]
                if use_fresh:
                    chk_cmd.append("--fresh")
                chk_cmd.append(module_name)
                p_chk = _run_cmd(
                    chk_cmd,
                    cwd=str(build_dir),
                    env=env,
                    timeout_s=use_timeout,
                )
                chk_ms = (time.perf_counter() - t_chk) * 1e3
                passed_chk = p_chk.returncode == 0
                if p_chk.stdout:
                    extra_stdout.append(p_chk.stdout)
                if p_chk.stderr:
                    extra_stderr.append(p_chk.stderr)
                if not passed_chk:
                    flag = " --fresh" if use_fresh else ""
                    errors.append(
                        f"leanchecker{flag} failed (rc={p_chk.returncode}): "
                        f"{(p_chk.stderr or p_chk.stdout).strip()[:400]}"
                    )

        env_report: Optional[EnvironmentAuditReport] = None
        passed_env: Optional[bool] = None
        env_ms = 0.0
        lean_paths = [build_dir, *(Path(p) for p in self.extra_lean_path)]
        if use_env_audit:
            env_report = audit_olean_environment(
                module_name,
                lean_paths,
                theorem_names=theorem_names,
                lean_bin=self.lean_bin or "lean",
                timeout_s=use_timeout,
                allow_degraded=allow_degraded_env,
            )
            env_ms = env_report.elapsed_ms
            passed_env = None if env_report.degraded else env_report.ok
            if not env_report.ok:
                if env_report.error:
                    errors.append(f"environment audit failed: {env_report.error}")
                for finding in env_report.findings:
                    errors.append(
                        f"env_audit[{finding.kind}] {finding.theorem} -> {finding.constant}: {finding.detail}"
                    )

        ax_report: Optional[AxiomReport] = None
        passed_ax: Optional[bool] = None
        ax_ms = 0.0
        if use_ax:
            if env_report is not None and env_report.ran:
                # Derive AxiomReport directly from the authoritative compiled Environment walk
                by_thm = dict(env_report.axioms_by_theorem)
                nonstd_grouped: Dict[str, List[str]] = {}
                for finding in env_report.findings:
                    if finding.kind in ("sorry_axiom", "compiler_trust_axiom", "nonstandard_axiom"):
                        nonstd_grouped.setdefault(finding.theorem, [])
                        if finding.constant not in nonstd_grouped[finding.theorem]:
                            nonstd_grouped[finding.theorem].append(finding.constant)
                nonstd_list = [
                    {"theorem": thm, "axioms": axs} for thm, axs in nonstd_grouped.items()
                ]
                missing_thms = list(env_report.missing_theorems)
                if theorem_names:
                    for req in theorem_names:
                        if req not in by_thm and not any(k.endswith(f".{req}") for k in by_thm):
                            if req not in missing_thms:
                                missing_thms.append(req)
                ax_ok = (len(nonstd_list) == 0) and (len(missing_thms) == 0)
                ax_report = AxiomReport(
                    ran=True,
                    ok=ax_ok,
                    axioms_by_theorem=by_thm,
                    nonstandard=tuple(nonstd_list),
                    missing_theorems=tuple(missing_thms),
                    elapsed_ms=env_report.elapsed_ms,
                )
                ax_ms = env_report.elapsed_ms
                passed_ax = ax_ok
                if not ax_ok:
                    if nonstd_list:
                        errors.append(f"nonstandard axioms detected: {tuple(nonstd_list)}")
                    if missing_thms:
                        errors.append(f"axioms not reported for: {tuple(missing_thms)}")
            else:
                target_thms = list(theorem_names) if theorem_names else _extract_qualified_public_theorems(source)
                if target_thms:
                    ax_report = self._run_axiom_check(
                        source,
                        target_thms,
                        timeout_s=use_timeout,
                        extra_dirs=(build_dir,),
                    )
                    ax_ms = ax_report.elapsed_ms
                    passed_ax = ax_report.ok
                    if not ax_report.ok:
                        if ax_report.nonstandard:
                            errors.append(f"nonstandard axioms detected: {ax_report.nonstandard}")
                        if ax_report.missing_theorems:
                            errors.append(f"axioms not reported for: {ax_report.missing_theorems}")
                else:
                    ax_report = AxiomReport(ran=False, ok=True, axioms_by_theorem={}, nonstandard=())
                    passed_ax = True

        return (
            passed_chk,
            chk_ms,
            ax_report,
            passed_ax,
            ax_ms,
            env_report,
            passed_env,
            env_ms,
            "\n".join(extra_stdout),
            "\n".join(extra_stderr),
        )

    def verify_source(
        self,
        source: str,
        *,
        theorem_names: Optional[Sequence[str]] = None,
        expected_signatures: Optional[Sequence[str]] = None,
        module_name: str = "LeanForgeModule",
        strict_warnings: Optional[bool] = None,
        run_leanchecker: Optional[bool] = None,
        fresh_checker: Optional[bool] = None,
        allow_missing_leanchecker: Optional[bool] = None,
        check_axioms: Optional[bool] = None,
        check_environment: Optional[bool] = None,
        allow_degraded_env_audit: Optional[bool] = None,
        audit_first: bool = True,
        timeout_s: Optional[float] = None,
        source_path: Optional[str] = None,
    ) -> VerifyResult:
        """Audit, compile, replay with ``leanchecker --fresh``, walk compiled ``Environment``, and check axioms."""
        t_start = time.perf_counter()
        use_strict = self.strict_warnings if strict_warnings is None else bool(strict_warnings)
        if fresh_checker is not None:
            use_fresh = bool(fresh_checker)
            use_chk = True if fresh_checker else (self.run_leanchecker if run_leanchecker is None else bool(run_leanchecker))
        else:
            use_chk = self.run_leanchecker if run_leanchecker is None else bool(run_leanchecker)
            use_fresh = self.leanchecker_fresh
        allow_missing_chk = (
            self.allow_missing_leanchecker
            if allow_missing_leanchecker is None
            else bool(allow_missing_leanchecker)
        )
        use_ax = self.check_axioms if check_axioms is None else bool(check_axioms)
        use_env_audit = self.check_environment if check_environment is None else bool(check_environment)
        allow_degraded_env = (
            self.allow_degraded_env_audit
            if allow_degraded_env_audit is None
            else bool(allow_degraded_env_audit)
        )
        use_timeout = self.timeout_s if timeout_s is None else float(timeout_s)

        digest = sha256_text(source)
        audit_rep = audit_source(
            source,
            expected_theorems=theorem_names,
            expected_signatures=expected_signatures,
            source_path=source_path,
        )
        passed_audit = audit_rep.clean if self.require_clean_audit else audit_rep.ok
        if audit_first and not passed_audit:
            errs = tuple(f"{i.code}: {i.message}" for i in audit_rep.issues if i.severity in ("critical", "warning"))
            return VerifyResult(
                ok=False,
                passed_audit=False,
                passed_lean=False,
                passed_leanchecker=None,
                passed_axioms=None,
                lean_compile_ms=0.0,
                leanchecker_ms=0.0,
                axiom_check_ms=0.0,
                total_ms=(time.perf_counter() - t_start) * 1e3,
                lean_version=self.lean_version,
                sha256=digest,
                audit=audit_rep,
                axioms=None,
                errors=errs,
                source_path=source_path,
                lean_called=False,
            )

        if not self.lean_bin:
            return VerifyResult(
                ok=False,
                passed_audit=passed_audit,
                passed_lean=False,
                passed_leanchecker=None,
                passed_axioms=None,
                lean_compile_ms=0.0,
                leanchecker_ms=0.0,
                axiom_check_ms=0.0,
                total_ms=(time.perf_counter() - t_start) * 1e3,
                lean_version="unavailable",
                sha256=digest,
                audit=audit_rep,
                axioms=None,
                errors=("lean binary not found on PATH or ~/.elan/bin",),
                source_path=source_path,
                lean_called=False,
            )

        safe_mod = re.sub(r"[^A-Za-z0-9_]", "_", module_name) or "LeanForgeModule"
        if safe_mod[0].isdigit():
            safe_mod = f"M_{safe_mod}"

        errors: List[str] = []
        passed_chk: Optional[bool] = None
        chk_ms = 0.0
        ax_report: Optional[AxiomReport] = None
        passed_ax: Optional[bool] = None
        ax_ms = 0.0
        env_report: Optional[EnvironmentAuditReport] = None
        passed_env: Optional[bool] = None
        env_ms = 0.0

        with tempfile.TemporaryDirectory(prefix="lean_forge_verify_") as td:
            td_path = Path(td)
            lean_file = td_path / f"{safe_mod}.lean"
            olean_file = td_path / f"{safe_mod}.olean"
            lean_file.write_text(source, encoding="utf-8")
            env = self._build_env(td_path)

            t_lean = time.perf_counter()
            cmd = [self.lean_bin]
            if use_strict:
                cmd.append("-DwarningAsError=true")
            cmd.extend(["-R", str(td_path), "-o", str(olean_file), str(lean_file)])
            p_lean = _run_cmd(cmd, cwd=str(td_path), env=env, timeout_s=use_timeout)
            lean_ms = (time.perf_counter() - t_lean) * 1e3
            passed_lean = p_lean.returncode == 0
            stdout_all = p_lean.stdout or ""
            stderr_all = p_lean.stderr or ""
            if not passed_lean:
                msg = (stderr_all or stdout_all).strip() or f"lean exited with code {p_lean.returncode}"
                errors.append(msg)
            else:
                (
                    passed_chk,
                    chk_ms,
                    ax_report,
                    passed_ax,
                    ax_ms,
                    env_report,
                    passed_env,
                    env_ms,
                    out_extra,
                    err_extra,
                ) = self._run_post_compile_checks(
                    module_name=safe_mod,
                    source=source,
                    build_dir=td_path,
                    env=env,
                    theorem_names=theorem_names,
                    use_chk=use_chk,
                    use_fresh=use_fresh,
                    allow_missing_chk=allow_missing_chk,
                    use_ax=use_ax,
                    use_env_audit=use_env_audit,
                    allow_degraded_env=allow_degraded_env,
                    use_timeout=use_timeout,
                    errors=errors,
                )
                if out_extra:
                    stdout_all = (stdout_all + "\n" + out_extra).strip()
                if err_extra:
                    stderr_all = (stderr_all + "\n" + err_extra).strip()

        ok = (
            (passed_audit if audit_first else True)
            and passed_lean
            and (passed_chk is not False)
            and (passed_env is not False)
            and (passed_ax is not False)
        )
        return VerifyResult(
            ok=ok,
            passed_audit=passed_audit,
            passed_lean=passed_lean,
            passed_leanchecker=passed_chk,
            passed_axioms=passed_ax,
            lean_compile_ms=lean_ms,
            leanchecker_ms=chk_ms,
            axiom_check_ms=ax_ms,
            total_ms=(time.perf_counter() - t_start) * 1e3,
            lean_version=self.lean_version,
            sha256=digest,
            audit=audit_rep,
            axioms=ax_report,
            stdout=stdout_all.strip(),
            stderr=stderr_all.strip(),
            errors=tuple(errors),
            source_path=source_path,
            lean_called=True,
            passed_env_audit=passed_env,
            env_audit_ms=env_ms,
            env_audit=env_report,
        )

    def verify_file(
        self,
        path: str | Path,
        *,
        theorem_names: Optional[Sequence[str]] = None,
        expected_signatures: Optional[Sequence[str]] = None,
        strict_warnings: Optional[bool] = None,
        run_leanchecker: Optional[bool] = None,
        fresh_checker: Optional[bool] = None,
        allow_missing_leanchecker: Optional[bool] = None,
        check_axioms: Optional[bool] = None,
        check_environment: Optional[bool] = None,
        allow_degraded_env_audit: Optional[bool] = None,
        audit_first: bool = True,
        timeout_s: Optional[float] = None,
        project_root: Optional[str | Path] = None,
        build_dir: Optional[str | Path] = None,
        precompiled_deps: bool = False,
    ) -> VerifyResult:
        """Read and verify a ``.lean`` file from disk, resolving multi-file local imports via ``LEAN_PATH``."""
        t_start = time.perf_counter()
        p = Path(path).resolve()
        src = p.read_text(encoding="utf-8")
        root = Path(project_root).resolve() if project_root is not None else discover_project_root(p)
        local_imports = extract_local_imports(p, root)

        # Single standalone file with no local imports and no external shared build_dir: fast path
        if build_dir is None and not local_imports:
            return self.verify_source(
                src,
                theorem_names=theorem_names,
                expected_signatures=expected_signatures,
                module_name=p.stem,
                strict_warnings=strict_warnings,
                run_leanchecker=run_leanchecker,
                fresh_checker=fresh_checker,
                allow_missing_leanchecker=allow_missing_leanchecker,
                check_axioms=check_axioms,
                check_environment=check_environment,
                allow_degraded_env_audit=allow_degraded_env_audit,
                audit_first=audit_first,
                timeout_s=timeout_s,
                source_path=str(path),
            )

        use_strict = self.strict_warnings if strict_warnings is None else bool(strict_warnings)
        if fresh_checker is not None:
            use_fresh = bool(fresh_checker)
            use_chk = True if fresh_checker else (self.run_leanchecker if run_leanchecker is None else bool(run_leanchecker))
        else:
            use_chk = self.run_leanchecker if run_leanchecker is None else bool(run_leanchecker)
            use_fresh = self.leanchecker_fresh
        allow_missing_chk = (
            self.allow_missing_leanchecker
            if allow_missing_leanchecker is None
            else bool(allow_missing_leanchecker)
        )
        use_ax = self.check_axioms if check_axioms is None else bool(check_axioms)
        use_env_audit = self.check_environment if check_environment is None else bool(check_environment)
        allow_degraded_env = (
            self.allow_degraded_env_audit
            if allow_degraded_env_audit is None
            else bool(allow_degraded_env_audit)
        )
        use_timeout = self.timeout_s if timeout_s is None else float(timeout_s)

        digest = sha256_text(src)
        audit_rep = audit_source(
            src,
            expected_theorems=theorem_names,
            expected_signatures=expected_signatures,
            source_path=str(path),
        )
        passed_audit = audit_rep.clean if self.require_clean_audit else audit_rep.ok
        if audit_first and not passed_audit:
            errs = tuple(f"{i.code}: {i.message}" for i in audit_rep.issues if i.severity in ("critical", "warning"))
            return VerifyResult(
                ok=False,
                passed_audit=False,
                passed_lean=False,
                passed_leanchecker=None,
                passed_axioms=None,
                lean_compile_ms=0.0,
                leanchecker_ms=0.0,
                axiom_check_ms=0.0,
                total_ms=(time.perf_counter() - t_start) * 1e3,
                lean_version=self.lean_version,
                sha256=digest,
                audit=audit_rep,
                axioms=None,
                errors=errs,
                source_path=str(path),
                lean_called=False,
            )

        if not self.lean_bin:
            return VerifyResult(
                ok=False,
                passed_audit=passed_audit,
                passed_lean=False,
                passed_leanchecker=None,
                passed_axioms=None,
                lean_compile_ms=0.0,
                leanchecker_ms=0.0,
                axiom_check_ms=0.0,
                total_ms=(time.perf_counter() - t_start) * 1e3,
                lean_version="unavailable",
                sha256=digest,
                audit=audit_rep,
                axioms=None,
                errors=("lean binary not found on PATH or ~/.elan/bin",),
                source_path=str(path),
                lean_called=False,
            )

        mod_name = path_to_module_name(p, root)
        errors: List[str] = []
        passed_lean = False
        lean_ms = 0.0
        passed_chk: Optional[bool] = None
        chk_ms = 0.0
        ax_report: Optional[AxiomReport] = None
        passed_ax: Optional[bool] = None
        ax_ms = 0.0
        env_report: Optional[EnvironmentAuditReport] = None
        passed_env: Optional[bool] = None
        env_ms = 0.0
        stdout_all = ""
        stderr_all = ""

        def _run_in_build_dir(bld_path: Path) -> None:
            nonlocal passed_lean, lean_ms, passed_chk, chk_ms
            nonlocal ax_report, passed_ax, ax_ms, env_report, passed_env, env_ms
            nonlocal stdout_all, stderr_all

            env = self._build_env(bld_path)

            # Compile transitive local dependencies into bld_path unless already compiled by caller
            if not precompiled_deps and local_imports:
                try:
                    waves, _ = topological_import_waves([p], root)
                except ValueError as exc:
                    errors.append(str(exc))
                    return
                for wave in waves:
                    for dep in wave:
                        if dep == p:
                            continue
                        rel_olean = dep.relative_to(root).with_suffix(".olean")
                        dep_olean = bld_path / rel_olean
                        dep_olean.parent.mkdir(parents=True, exist_ok=True)
                        dep_cmd = [self.lean_bin]
                        if use_strict:
                            dep_cmd.append("-DwarningAsError=true")
                        dep_cmd.extend(["-R", str(root), "-o", str(dep_olean), str(dep)])
                        p_dep = _run_cmd(dep_cmd, cwd=str(root), env=env, timeout_s=use_timeout)
                        if p_dep.returncode != 0:
                            dep_err = (p_dep.stderr or p_dep.stdout).strip() or f"rc={p_dep.returncode}"
                            errors.append(f"failed compiling local import {dep.relative_to(root).as_posix()}: {dep_err[:400]}")
                            return

            target_olean = bld_path / p.relative_to(root).with_suffix(".olean")
            target_olean.parent.mkdir(parents=True, exist_ok=True)
            t_lean = time.perf_counter()
            cmd = [self.lean_bin]
            if use_strict:
                cmd.append("-DwarningAsError=true")
            cmd.extend(["-R", str(root), "-o", str(target_olean), str(p)])
            p_lean = _run_cmd(cmd, cwd=str(root), env=env, timeout_s=use_timeout)
            lean_ms = (time.perf_counter() - t_lean) * 1e3
            passed_lean = p_lean.returncode == 0
            stdout_all = p_lean.stdout or ""
            stderr_all = p_lean.stderr or ""
            if not passed_lean:
                msg = (stderr_all or stdout_all).strip() or f"lean exited with code {p_lean.returncode}"
                errors.append(msg)
                return

            (
                passed_chk,
                chk_ms,
                ax_report,
                passed_ax,
                ax_ms,
                env_report,
                passed_env,
                env_ms,
                out_extra,
                err_extra,
            ) = self._run_post_compile_checks(
                module_name=mod_name,
                source=src,
                build_dir=bld_path,
                env=env,
                theorem_names=theorem_names,
                use_chk=use_chk,
                use_fresh=use_fresh,
                allow_missing_chk=allow_missing_chk,
                use_ax=use_ax,
                use_env_audit=use_env_audit,
                allow_degraded_env=allow_degraded_env,
                use_timeout=use_timeout,
                errors=errors,
            )
            if out_extra:
                stdout_all = (stdout_all + "\n" + out_extra).strip()
            if err_extra:
                stderr_all = (stderr_all + "\n" + err_extra).strip()

        if build_dir is not None:
            bld_path = Path(build_dir).resolve()
            bld_path.mkdir(parents=True, exist_ok=True)
            _run_in_build_dir(bld_path)
        else:
            with tempfile.TemporaryDirectory(prefix="lean_forge_multi_") as bld_td:
                _run_in_build_dir(Path(bld_td))

        ok = (
            (passed_audit if audit_first else True)
            and passed_lean
            and (passed_chk is not False)
            and (passed_env is not False)
            and (passed_ax is not False)
        )
        return VerifyResult(
            ok=ok,
            passed_audit=passed_audit,
            passed_lean=passed_lean,
            passed_leanchecker=passed_chk,
            passed_axioms=passed_ax,
            lean_compile_ms=lean_ms,
            leanchecker_ms=chk_ms,
            axiom_check_ms=ax_ms,
            total_ms=(time.perf_counter() - t_start) * 1e3,
            lean_version=self.lean_version,
            sha256=digest,
            audit=audit_rep,
            axioms=ax_report,
            stdout=stdout_all.strip(),
            stderr=stderr_all.strip(),
            errors=tuple(errors),
            source_path=str(path),
            lean_called=True,
            passed_env_audit=passed_env,
            env_audit_ms=env_ms,
            env_audit=env_report,
        )


def verify_file(
    path: str | Path,
    *,
    lean_bin: str = "lean",
    leanchecker_bin: str = "leanchecker",
    fresh_checker: bool = True,
    run_leanchecker: Optional[bool] = None,
    allow_missing_leanchecker: bool = False,
    strict_warnings: bool = True,
    check_axioms: bool = True,
    check_environment: bool = True,
    allow_degraded_env_audit: bool = False,
    require_clean_audit: bool = True,
    audit_first: bool = True,
    theorem_names: Optional[Sequence[str]] = None,
    expected_signatures: Optional[Sequence[str]] = None,
    project_root: Optional[str | Path] = None,
    extra_lean_path: Optional[Sequence[str | Path]] = None,
    timeout_s: float = 120.0,
) -> VerifyResult:
    """Verify a ``.lean`` file end-to-end (fail-closed when ``fresh_checker=True`` and ``leanchecker`` is missing)."""
    verifier = LeanVerifier(
        lean_bin=lean_bin,
        leanchecker_bin=leanchecker_bin,
        strict_warnings=strict_warnings,
        run_leanchecker=(True if fresh_checker else (True if run_leanchecker is None else run_leanchecker)),
        leanchecker_fresh=fresh_checker,
        allow_missing_leanchecker=allow_missing_leanchecker,
        check_axioms=check_axioms,
        check_environment=check_environment,
        allow_degraded_env_audit=allow_degraded_env_audit,
        require_clean_audit=require_clean_audit,
        timeout_s=timeout_s,
        extra_lean_path=extra_lean_path,
    )
    return verifier.verify_file(
        path,
        theorem_names=theorem_names,
        expected_signatures=expected_signatures,
        strict_warnings=strict_warnings,
        run_leanchecker=run_leanchecker,
        fresh_checker=fresh_checker,
        allow_missing_leanchecker=allow_missing_leanchecker,
        check_axioms=check_axioms,
        check_environment=check_environment,
        allow_degraded_env_audit=allow_degraded_env_audit,
        audit_first=audit_first,
        timeout_s=timeout_s,
        project_root=project_root,
    )


class ParallelLeanPool:
    """Thread-pooled parallel Lean 4 verifier with aggregate throughput metrics."""

    def __init__(
        self,
        *,
        max_workers: int = 4,
        verifier: Optional[LeanVerifier] = None,
        **verifier_kwargs: Any,
    ) -> None:
        self.max_workers = max(1, int(max_workers))
        self.verifier = verifier if verifier is not None else LeanVerifier(**verifier_kwargs)

    def verify_sources(
        self,
        items: Sequence[Tuple[str, str]],
        *,
        run_leanchecker: Optional[bool] = None,
        check_axioms: Optional[bool] = None,
        check_environment: Optional[bool] = None,
    ) -> Tuple[Dict[str, VerifyResult], float]:
        """Verify ``[(item_id, lean_source), ...]`` concurrently.

        Returns ``(results_by_id, wall_clock_ms)``.
        """
        if not items:
            return {}, 0.0
        t0 = time.perf_counter()

        def _one(pair: Tuple[str, str]) -> Tuple[str, VerifyResult]:
            item_id, src = pair
            res = self.verifier.verify_source(
                src,
                module_name=item_id,
                run_leanchecker=run_leanchecker,
                check_axioms=check_axioms,
                check_environment=check_environment,
            )
            return item_id, res

        out: Dict[str, VerifyResult] = {}
        if self.max_workers == 1 or len(items) == 1:
            for pair in items:
                k, r = _one(pair)
                out[k] = r
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=self.max_workers) as ex:
                futs = [ex.submit(_one, pair) for pair in items]
                for fut in concurrent.futures.as_completed(futs):
                    k, r = fut.result()
                    out[k] = r
        return out, (time.perf_counter() - t0) * 1e3

    def verify_files(
        self,
        paths: Sequence[str | Path],
        *,
        run_leanchecker: Optional[bool] = None,
        check_axioms: Optional[bool] = None,
        check_environment: Optional[bool] = None,
        project_root: Optional[str | Path] = None,
        shared_build_dir: bool = True,
    ) -> Tuple[Dict[str, VerifyResult], float]:
        """Verify a sequence of ``.lean`` files concurrently with topological ``LEAN_PATH`` waves."""
        if not paths:
            return {}, 0.0
        t0 = time.perf_counter()

        path_map: Dict[Path, str] = {Path(p).resolve(): str(p) for p in paths}
        resolved_list = list(path_map.keys())
        root = (
            Path(project_root).resolve()
            if project_root is not None
            else discover_project_root(resolved_list[0])
        )
        all_under_root = all(
            (rp == root or root in rp.parents) for rp in resolved_list
        )
        has_local_deps = all_under_root and any(
            extract_local_imports(rp, root) for rp in resolved_list
        )

        if shared_build_dir and has_local_deps:
            waves, _ = topological_import_waves(resolved_list, root)
            requested = set(resolved_list)
            out: Dict[str, VerifyResult] = {}
            with tempfile.TemporaryDirectory(prefix="lean_forge_pool_") as bld_td:
                bld_path = Path(bld_td)

                def _run_wave_item(rp: Path) -> Tuple[Path, VerifyResult]:
                    res = self.verifier.verify_file(
                        rp,
                        run_leanchecker=run_leanchecker,
                        check_axioms=check_axioms,
                        check_environment=check_environment,
                        project_root=root,
                        build_dir=bld_path,
                        precompiled_deps=True,
                    )
                    return rp, res

                for wave in waves:
                    if self.max_workers == 1 or len(wave) == 1:
                        wave_results = [_run_wave_item(rp) for rp in wave]
                    else:
                        wave_results = []
                        with concurrent.futures.ThreadPoolExecutor(max_workers=self.max_workers) as ex:
                            futs = [ex.submit(_run_wave_item, rp) for rp in wave]
                            for fut in concurrent.futures.as_completed(futs):
                                wave_results.append(fut.result())
                    for rp, res in wave_results:
                        if rp in requested:
                            out[path_map[rp]] = res
            return out, (time.perf_counter() - t0) * 1e3

        def _one(p: str | Path) -> Tuple[str, VerifyResult]:
            ps = str(p)
            res = self.verifier.verify_file(
                p,
                run_leanchecker=run_leanchecker,
                check_axioms=check_axioms,
                check_environment=check_environment,
                project_root=project_root,
            )
            return ps, res

        out = {}
        if self.max_workers == 1 or len(paths) == 1:
            for p in paths:
                k, r = _one(p)
                out[k] = r
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=self.max_workers) as ex:
                futs = [ex.submit(_one, p) for p in paths]
                for fut in concurrent.futures.as_completed(futs):
                    k, r = fut.result()
                    out[k] = r
        return out, (time.perf_counter() - t0) * 1e3


# ---------------------------------------------------------------------------
# Persistent Stateful Lean 4 LSP Server (Hot-Preamble Millisecond Replay)
# ---------------------------------------------------------------------------

_LIVE_LSP_SERVERS: "weakref.WeakSet[PersistentLeanServer]" = weakref.WeakSet()
_LSP_SEQ_LOCK = threading.Lock()
_LSP_SEQ = 0


def _next_lsp_seq() -> int:
    global _LSP_SEQ
    with _LSP_SEQ_LOCK:
        _LSP_SEQ += 1
        return _LSP_SEQ


def _atexit_close_lsp_servers() -> None:
    for srv in list(_LIVE_LSP_SERVERS):
        try:
            srv.close()
        except Exception:
            pass


atexit.register(_atexit_close_lsp_servers)


def _utf16_len(text: str) -> int:
    return len(text.encode("utf-16-le")) // 2


def _end_pos_after(base_line: int, base_col: int, text: str) -> Tuple[int, int]:
    if "\n" not in text:
        return base_line, base_col + _utf16_len(text)
    parts = text.split("\n")
    return base_line + len(parts) - 1, _utf16_len(parts[-1])


@dataclass(frozen=True)
class IncrementalVerifyResult:
    """Result of verifying a theorem on a hot ``PersistentLeanServer``."""

    ok: bool
    theorem_name: str
    axioms: Tuple[str, ...]
    passed_audit: bool
    errors: Tuple[str, ...]
    warnings: Tuple[str, ...]
    elapsed_ms: float
    lean_called: bool


class PersistentLeanServer:
    """Stateful ``lean --server`` (LSP) worker holding an elaborated preamble hot in RAM.

    Replaces only the tail slice after the preamble via ``textDocument/didChange``
    so repeated theorem verification avoids cold process startup.
    """

    def __init__(
        self,
        *,
        preamble: str = "",
        lean_bin: str = "lean",
        warning_as_error: bool = True,
        timeout_s: float = 30.0,
        auto_start: bool = True,
    ) -> None:
        resolved, _ = resolve_lean_binaries(lean_bin)
        if not resolved:
            raise FileNotFoundError(f"Could not resolve lean binary: {lean_bin!r}")
        self.lean_bin = resolved
        self.warning_as_error = bool(warning_as_error)
        self.timeout_s = float(timeout_s)
        self._preamble = (preamble.rstrip() + "\n\n") if preamble.strip() else "\n"
        self._seq_id = _next_lsp_seq()
        self._uri = f"file:///tmp/lean_forge_lsp_{os.getpid()}_{self._seq_id}.lean"

        self._proc: Optional[subprocess.Popen[bytes]] = None
        self._reader_thread: Optional[threading.Thread] = None
        self._msg_queue: "queue.Queue[Optional[Dict[str, Any]]]" = queue.Queue()
        self._lock = threading.Lock()
        self._doc_version = 0
        self._req_id = 0
        self._pre_line = 0
        self._pre_col = 0
        self._cur_line = 0
        self._cur_col = 0
        self.boot_ms = 0.0

        _LIVE_LSP_SERVERS.add(self)
        if auto_start:
            self.start()

    @property
    def is_alive(self) -> bool:
        return self._proc is not None and self._proc.poll() is None

    def __enter__(self) -> "PersistentLeanServer":
        if not self.is_alive:
            self.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def _spawn_reader(self, stdout_pipe: Any, target_q: "queue.Queue[Optional[Dict[str, Any]]]") -> threading.Thread:
        def _loop() -> None:
            try:
                while True:
                    headers: Dict[str, str] = {}
                    while True:
                        ln = stdout_pipe.readline()
                        if not ln:
                            target_q.put(None)
                            return
                        if ln in (b"\r\n", b"\n"):
                            break
                        if b":" in ln:
                            k, v = ln.decode("ascii", errors="replace").split(":", 1)
                            headers[k.strip().lower()] = v.strip()
                    cl_raw = headers.get("content-length")
                    if not cl_raw:
                        continue
                    cl = int(cl_raw)
                    body = stdout_pipe.read(cl)
                    if not body or len(body) < cl:
                        target_q.put(None)
                        return
                    try:
                        target_q.put(json.loads(body.decode("utf-8")))
                    except json.JSONDecodeError:
                        continue
            except Exception:
                target_q.put(None)

        t = threading.Thread(target=_loop, name=f"lean-forge-lsp-{self._seq_id}", daemon=True)
        t.start()
        return t

    def _send(self, payload: Dict[str, Any]) -> None:
        if self._proc is None or self._proc.stdin is None or self._proc.poll() is not None:
            raise RuntimeError("Lean LSP server is not running")
        raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        frame = f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw
        self._proc.stdin.write(frame)
        self._proc.stdin.flush()

    def _next_id(self) -> int:
        self._req_id += 1
        return self._req_id

    def _wait_response(
        self,
        req_id: int,
        *,
        target_version: Optional[int] = None,
    ) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
        deadline = time.perf_counter() + self.timeout_s
        diags: List[Dict[str, Any]] = []
        resp: Optional[Dict[str, Any]] = None
        got_prog = target_version is None
        got_diags = target_version is None
        grace_deadline: Optional[float] = None

        while True:
            if resp is not None and got_prog and got_diags:
                return resp, diags
            if resp is not None and got_prog:
                now = time.perf_counter()
                if grace_deadline is None:
                    grace_deadline = min(deadline, now + 0.15)
                elif now >= grace_deadline:
                    return resp, diags

            now = time.perf_counter()
            rem = deadline - now
            if rem <= 0.0:
                raise TimeoutError(f"Lean LSP request {req_id} timed out after {self.timeout_s:.1f}s")
            wait_s = min(rem, 0.25)
            if grace_deadline is not None:
                wait_s = min(wait_s, max(0.005, grace_deadline - now))
            try:
                msg = self._msg_queue.get(timeout=wait_s)
            except queue.Empty:
                if not self.is_alive:
                    raise RuntimeError("Lean LSP server exited unexpectedly")
                continue
            if msg is None:
                raise RuntimeError("Lean LSP stdout closed unexpectedly")

            meth = msg.get("method")
            if meth == "textDocument/publishDiagnostics":
                params = msg.get("params") or {}
                if params.get("uri") == self._uri:
                    ver = params.get("version")
                    if target_version is None or ver is None or ver == target_version:
                        diags = list(params.get("diagnostics", []))
                        got_diags = True
            elif meth == "$/lean/fileProgress" and target_version is not None:
                params = msg.get("params") or {}
                td = params.get("textDocument") or {}
                if td.get("uri") == self._uri:
                    ver = td.get("version")
                    if (ver is None or ver == target_version) and len(params.get("processing", [])) == 0:
                        got_prog = True
            if msg.get("id") == req_id:
                resp = msg

    def _kill_proc(self) -> None:
        proc = self._proc
        self._proc = None
        if proc is None:
            return
        try:
            if proc.poll() is None and proc.stdin is not None:
                try:
                    for p in (
                        {"jsonrpc": "2.0", "id": 999999, "method": "shutdown", "params": None},
                        {"jsonrpc": "2.0", "method": "exit", "params": None},
                    ):
                        raw = json.dumps(p).encode("utf-8")
                        proc.stdin.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
                    proc.stdin.flush()
                    proc.wait(timeout=0.35)
                except Exception:
                    pass
            if proc.poll() is None:
                if os.name == "posix":
                    try:
                        os.killpg(proc.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                else:
                    proc.terminate()
                try:
                    proc.wait(timeout=1.5)
                except subprocess.TimeoutExpired:
                    if os.name == "posix":
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                    else:
                        proc.kill()
                    try:
                        proc.wait(timeout=1.5)
                    except subprocess.TimeoutExpired:
                        pass
        finally:
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                if stream is not None:
                    try:
                        stream.close()
                    except Exception:
                        pass

    def start(self) -> float:
        """Start ``lean --server`` and elaborate the preamble once in RAM."""
        with self._lock:
            self._kill_proc()
            self._msg_queue = queue.Queue()
            self._doc_version = 1
            self._req_id = 0
            t0 = time.perf_counter()

            cmd = [self.lean_bin, "--server", "-Dserver.reportDelayMs=0"]
            if self.warning_as_error:
                cmd.append("-DwarningAsError=true")
            self._proc = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                start_new_session=(os.name == "posix"),
            )
            self._reader_thread = self._spawn_reader(self._proc.stdout, self._msg_queue)

            init_id = self._next_id()
            self._send({
                "jsonrpc": "2.0",
                "id": init_id,
                "method": "initialize",
                "params": {
                    "processId": None,
                    "rootUri": None,
                    "capabilities": {},
                    "initializationOptions": {"editDelay": 0, "hasWidgets": False},
                },
            })
            self._wait_response(init_id)
            self._send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
            self._send({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": self._uri,
                        "languageId": "lean4",
                        "version": self._doc_version,
                        "text": self._preamble,
                    }
                },
            })
            wid = self._next_id()
            self._send({
                "jsonrpc": "2.0",
                "id": wid,
                "method": "textDocument/waitForDiagnostics",
                "params": {"uri": self._uri, "version": self._doc_version},
            })
            _, init_diags = self._wait_response(wid, target_version=self._doc_version)
            init_errs = [d.get("message", "") for d in init_diags if d.get("severity") == 1]
            if init_errs:
                self._kill_proc()
                raise RuntimeError(f"Preamble elaboration failed: {init_errs[0][:400]}")

            self._pre_line, self._pre_col = _end_pos_after(0, 0, self._preamble)
            self._cur_line, self._cur_col = self._pre_line, self._pre_col
            self.boot_ms = (time.perf_counter() - t0) * 1e3
            return self.boot_ms

    def close(self) -> None:
        with self._lock:
            self._kill_proc()

    def verify_theorem(
        self,
        theorem_name: str,
        theorem_sig: str,
        proof_body: str,
        *,
        check_axioms: bool = True,
    ) -> IncrementalVerifyResult:
        """Audit and incrementally verify one theorem against the warm in-RAM preamble."""
        t0 = time.perf_counter()
        indented = "\n".join(f"  {ln}" if ln.strip() else "" for ln in proof_body.splitlines())
        snippet = f"{theorem_sig} := by\n{indented}\n"
        audit_rep = audit_source(snippet)
        if not audit_rep.clean:
            errs = tuple(f"{i.code}: {i.message}" for i in audit_rep.issues if i.severity in ("critical", "warning"))
            return IncrementalVerifyResult(
                ok=False,
                theorem_name=theorem_name,
                axioms=(),
                passed_audit=False,
                errors=errs,
                warnings=(),
                elapsed_ms=(time.perf_counter() - t0) * 1e3,
                lean_called=False,
            )

        tail = snippet + (f"#print axioms {theorem_name}\n" if check_axioms else "")
        with self._lock:
            if not self.is_alive:
                self.start()
            self._doc_version += 1
            ver = self._doc_version
            self._send({
                "jsonrpc": "2.0",
                "method": "textDocument/didChange",
                "params": {
                    "textDocument": {"uri": self._uri, "version": ver},
                    "contentChanges": [{
                        "range": {
                            "start": {"line": self._pre_line, "character": self._pre_col},
                            "end": {"line": self._cur_line, "character": self._cur_col},
                        },
                        "text": tail,
                    }],
                },
            })
            self._cur_line, self._cur_col = _end_pos_after(self._pre_line, self._pre_col, tail)
            wid = self._next_id()
            self._send({
                "jsonrpc": "2.0",
                "id": wid,
                "method": "textDocument/waitForDiagnostics",
                "params": {"uri": self._uri, "version": ver},
            })
            _, diags = self._wait_response(wid, target_version=ver)

        errors: List[str] = []
        warnings: List[str] = []
        infos: List[str] = []
        for d in diags:
            sev = int(d.get("severity", 1))
            msg = str(d.get("message", "")).strip()
            if sev == 1:
                errors.append(msg)
            elif sev == 2:
                warnings.append(msg)
                if self.warning_as_error:
                    errors.append(f"warning_as_error: {msg}")
            else:
                infos.append(msg)

        axioms_out: Tuple[str, ...] = ()
        ax_ok = True
        if check_axioms:
            by_thm, nonstd = parse_print_axioms_output("\n".join(infos))
            matched_key = next(
                (k for k in by_thm if k == theorem_name or k.endswith(f".{theorem_name}")),
                None,
            )
            if matched_key is None or nonstd:
                ax_ok = False
                if not errors:
                    errors.append(f"forbidden_or_missing_axioms: {nonstd or 'none_reported'}")
            else:
                axioms_out = by_thm[matched_key]

        return IncrementalVerifyResult(
            ok=(len(errors) == 0) and ax_ok,
            theorem_name=theorem_name,
            axioms=axioms_out,
            passed_audit=True,
            errors=tuple(errors),
            warnings=tuple(warnings),
            elapsed_ms=(time.perf_counter() - t0) * 1e3,
            lean_called=True,
        )


__all__ = [
    "AxiomReport",
    "IncrementalVerifyResult",
    "LeanVerifier",
    "ParallelLeanPool",
    "PersistentLeanServer",
    "VerifyResult",
    "get_lean_version",
    "parse_print_axioms_output",
    "resolve_lean_binaries",
    "verify_file",
]
