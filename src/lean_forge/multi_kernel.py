"""Multi-Kernel Paranoid Verification & Frozen Challenge Comparator for Lean 4.

Automates the gold-standard multi-kernel formal verification workflow bundled with
Lean 4.35+ toolchains using only the Python standard library:

1. **NDJSON Proof Export (`leanexport`)**: Exports either an entire compiled module or
   the exact transitive dependency cone of named headline theorems (`-- Const1 Const2`).
2. **Six-Kernel Paranoid Replay (`lake check --from-export --paranoid --json`)**:
   Replays the exported proof stream independently through:
   - ``Lean default`` (standard C++ kernel)
   - ``Lean paranoid`` (``leanchecker-paranoid``)
   - ``nanoda`` (independent Rust Lean 4 kernel)
   - ``lean4lean`` (Lean-in-Lean verified kernel)
   - ``con-leche`` (formally verified kernel with ``ConLeche.no_proof_of_False``)
   - ``con-ron`` (independent Rust port of ``con-leche``)
   while strictly checking that axioms stay inside ``{propext, Classical.choice, Quot.sound}``.
3. **Frozen Challenge Comparator (`lake comparator --paranoid --json`)**:
   Verifies that every named theorem in an untrusted solution module proves the exact
   statement defined in a trusted ``Challenge`` module, with zero custom axioms and full
   multi-kernel acceptance.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .audit import STANDARD_LEAN_AXIOMS, audit_file, audit_source

ALL_KERNEL_NAMES: Tuple[str, ...] = (
    "Lean default",
    "Lean paranoid",
    "nanoda",
    "lean4lean",
    "con-leche",
    "con-ron",
)


@dataclass(frozen=True)
class KernelVerdict:
    """Outcome of one independent Lean 4 proof kernel."""

    kernel_name: str
    passed: bool
    judgement: str
    declarations_checked: Optional[int] = None
    stdout_excerpt: str = ""
    stderr_excerpt: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return {
            "kernel_name": self.kernel_name,
            "passed": self.passed,
            "judgement": self.judgement,
            "declarations_checked": self.declarations_checked,
            "stdout_excerpt": self.stdout_excerpt,
            "stderr_excerpt": self.stderr_excerpt,
        }


@dataclass(frozen=True)
class MultiKernelReport:
    """Result of exporting and replaying a Lean 4 target across multiple independent kernels."""

    ok: bool
    mode: str
    toolchain: str
    target_module: str
    target_constants: Tuple[str, ...]
    export_sha256: str
    export_bytes: int
    axioms_used: Tuple[str, ...]
    nonstandard_axioms: Tuple[str, ...]
    kernels: Dict[str, KernelVerdict]
    elapsed_ms: float
    sandboxed: bool = False
    audit_clean: Optional[bool] = None
    errors: Tuple[str, ...] = field(default_factory=tuple)

    @property
    def passed_kernels(self) -> Tuple[str, ...]:
        return tuple(k for k, v in self.kernels.items() if v.passed)

    @property
    def failed_kernels(self) -> Tuple[str, ...]:
        return tuple(k for k, v in self.kernels.items() if not v.passed)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "mode": self.mode,
            "toolchain": self.toolchain,
            "target_module": self.target_module,
            "target_constants": list(self.target_constants),
            "export_sha256": self.export_sha256,
            "export_bytes": self.export_bytes,
            "axioms_used": list(self.axioms_used),
            "nonstandard_axioms": list(self.nonstandard_axioms),
            "passed_kernels": list(self.passed_kernels),
            "failed_kernels": list(self.failed_kernels),
            "kernels": {k: v.to_dict() for k, v in self.kernels.items()},
            "elapsed_ms": round(self.elapsed_ms, 2),
            "sandboxed": self.sandboxed,
            "audit_clean": self.audit_clean,
            "errors": list(self.errors),
        }


@dataclass(frozen=True)
class ComparatorReport:
    """Result of running ``lake comparator`` between a frozen Challenge and a Solution."""

    ok: bool
    judgement: str
    challenge_module: str
    solution_module: str
    theorems: Tuple[str, ...]
    axioms_used: Tuple[str, ...]
    nonstandard_axioms: Tuple[str, ...]
    kernels: Dict[str, KernelVerdict]
    elapsed_ms: float
    sandboxed: bool = False
    errors: Tuple[str, ...] = field(default_factory=tuple)
    raw_report: Optional[Dict[str, Any]] = None

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "judgement": self.judgement,
            "challenge_module": self.challenge_module,
            "solution_module": self.solution_module,
            "theorems": list(self.theorems),
            "axioms_used": list(self.axioms_used),
            "nonstandard_axioms": list(self.nonstandard_axioms),
            "kernels": {k: v.to_dict() for k, v in self.kernels.items()},
            "elapsed_ms": round(self.elapsed_ms, 2),
            "sandboxed": self.sandboxed,
            "errors": list(self.errors),
        }


def _toolchain_name_to_dir(toolchain_spec: str) -> Optional[Path]:
    """Convert a ``lean-toolchain`` spec like ``leanprover/lean4:v4.36.0`` into its elan dir."""
    spec = toolchain_spec.strip()
    if not spec:
        return None
    slug = spec.replace("/", "--").replace(":", "---")
    cand = Path.home() / ".elan" / "toolchains" / slug
    return cand if cand.is_dir() else None


def _safe_is_file(path: Path) -> bool:
    try:
        return path.is_file()
    except OSError:
        return False


def _safe_is_dir(path: Path) -> bool:
    try:
        return path.is_dir()
    except OSError:
        return False


def resolve_toolchain_dir(
    lake_dir: Optional[str | Path] = None,
    toolchain_spec: Optional[str] = None,
) -> Optional[Path]:
    """Locate the elan toolchain directory for ``lake_dir`` (or active default toolchain)."""
    if toolchain_spec:
        explicit = Path(toolchain_spec)
        if _safe_is_dir(explicit) and _safe_is_dir(explicit / "bin"):
            return explicit
        d = _toolchain_name_to_dir(toolchain_spec)
        if d is not None:
            return d

    if lake_dir is not None:
        tc_file = Path(lake_dir) / "lean-toolchain"
        if _safe_is_file(tc_file):
            d = _toolchain_name_to_dir(tc_file.read_text(encoding="utf-8"))
            if d is not None:
                return d

    # Fall back to active default toolchain from `lean --print-prefix`.
    lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
    if _safe_is_file(Path(lean_bin)):
        try:
            proc = subprocess.run(
                [lean_bin, "--print-prefix"],
                capture_output=True,
                text=True,
                timeout=10.0,
                check=False,
            )
            if proc.returncode == 0:
                prefix = Path(proc.stdout.strip())
                if _safe_is_dir(prefix) and _safe_is_dir(prefix / "bin"):
                    return prefix
        except Exception:
            pass
    return None


def discover_kernel_binaries(
    lake_dir: Optional[str | Path] = None,
    toolchain_spec: Optional[str] = None,
) -> Dict[str, Optional[str]]:
    """Discover Lean compiler, exporter, and independent external kernel binaries."""
    tc_dir = resolve_toolchain_dir(lake_dir=lake_dir, toolchain_spec=toolchain_spec)
    bin_dir = (tc_dir / "bin") if tc_dir is not None else None
    elan_bin = Path.home() / ".elan" / "bin"
    names = (
        "lean",
        "lake",
        "leanexport",
        "leanchecker",
        "leanchecker-paranoid",
        "nanoda_bin",
        "lean4lean",
        "con-leche",
        "con-ron",
    )
    out: Dict[str, Optional[str]] = {}
    for name in names:
        resolved: Optional[str] = None
        if bin_dir is not None and _safe_is_file(bin_dir / name):
            resolved = str(bin_dir / name)
        elif shutil.which(name):
            resolved = shutil.which(name)
        elif _safe_is_file(elan_bin / name):
            resolved = str(elan_bin / name)
        out[name] = resolved
    return out


def _sha256_file_stream(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _parse_decl_count(stdout: str, stderr: str) -> Optional[int]:
    combined = f"{stdout}\n{stderr}"
    for pat in (
        r"accepted\s+(\d+)\s+declarations",
        r"checked\s+(\d+)\s+declarations",
        r"Checked\s+(\d+)\s+declarations",
    ):
        m = re.search(pat, combined)
        if m:
            return int(m.group(1))
    return None


def _parse_axioms_string(axiom_text: str) -> Tuple[str, ...]:
    s = axiom_text.strip()
    if not s or "uses no axioms" in s.lower():
        return ()
    m = re.search(r"Uses axioms:\s*(.+)", s)
    raw = m.group(1) if m else s
    items = [tok.strip().strip("'\"") for tok in re.split(r"[,\s]+", raw) if tok.strip()]
    return tuple(dict.fromkeys(items))


def _extract_json_object(stdout: str) -> Optional[Dict[str, Any]]:
    text = stdout.strip()
    if not text:
        return None
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        idx = text.find("{")
        if idx >= 0:
            try:
                return json.loads(text[idx:])
            except json.JSONDecodeError:
                return None
        return None


def _parse_plain_text_lake_output(
    stdout: str,
    stderr: str,
    returncode: int,
) -> Optional[Tuple[Dict[str, KernelVerdict], Tuple[str, ...], str]]:
    """Parse Lean 4.35/4.36 plain-text ``lake check`` / ``lake comparator`` output."""
    combined = f"{stdout}\n{stderr}"
    if "kernel on solution" not in combined and "kernel accepts" not in combined and "Uses axioms:" not in combined and "Uses no axioms" not in combined:
        return None
    verdicts: Dict[str, KernelVerdict] = {}
    current: Optional[str] = None
    buf: List[str] = []
    axioms: Tuple[str, ...] = ()
    for raw in combined.splitlines():
        line = raw.strip()
        m_start = re.match(r"^Running\s+(.+?)\s+kernel on solution", line)
        if m_start:
            current = m_start.group(1).strip()
            buf = []
            continue
        m_acc = re.match(r"^(.+?)\s+kernel accepts the solution", line)
        if m_acc:
            kname = m_acc.group(1).strip()
            snippet = "\n".join(buf)
            verdicts[kname] = KernelVerdict(
                kernel_name=kname,
                passed=True,
                judgement="success",
                declarations_checked=_parse_decl_count(snippet, ""),
                stdout_excerpt=snippet[:400],
                stderr_excerpt="",
            )
            current = None
            buf = []
            continue
        m_rej = re.match(r"^(.+?)\s+kernel rejects the solution", line)
        if m_rej:
            kname = m_rej.group(1).strip()
            snippet = "\n".join(buf)
            verdicts[kname] = KernelVerdict(
                kernel_name=kname,
                passed=False,
                judgement="failure",
                declarations_checked=_parse_decl_count(snippet, ""),
                stdout_excerpt=snippet[:400],
                stderr_excerpt=line[:400],
            )
            current = None
            buf = []
            continue
        if line.startswith("Uses axioms:") or line.startswith("Uses no axioms"):
            axioms = _parse_axioms_string(line)
            continue
        if current is not None:
            buf.append(line)
    judgement = "accepted" if (returncode == 0 and verdicts and all(v.passed for v in verdicts.values())) else "rejected"
    return verdicts, axioms, judgement


def _parse_lake_kernel_reports(
    kernel_reports: Dict[str, Any],
) -> Dict[str, KernelVerdict]:
    verdicts: Dict[str, KernelVerdict] = {}
    for kname, info in kernel_reports.items():
        if not isinstance(info, dict):
            continue
        judgement = str(info.get("judgement", "unknown"))
        output = info.get("output", {}) or {}
        proc = output.get("proc", {}) if isinstance(output, dict) else {}
        out_s = str(proc.get("stdout", "")).strip() if isinstance(proc, dict) else ""
        err_s = str(proc.get("stderr", "")).strip() if isinstance(proc, dict) else ""
        if not out_s and isinstance(output, dict) and "str" in output:
            out_s = str(output["str"].get("string", "")).strip()
        verdicts[kname] = KernelVerdict(
            kernel_name=kname,
            passed=(judgement == "success"),
            judgement=judgement,
            declarations_checked=_parse_decl_count(out_s, err_s),
            stdout_excerpt=out_s[:400],
            stderr_excerpt=err_s[:400],
        )
    return verdicts


def export_module_ndjson(
    module_name: str,
    output_path: str | Path,
    *,
    lake_dir: Optional[str | Path] = None,
    lean_path: Optional[str] = None,
    target_constants: Optional[Sequence[str]] = None,
    toolchain_spec: Optional[str] = None,
    timeout_s: float = 300.0,
) -> Tuple[bool, str, int, str]:
    """Export a compiled Lean 4 module (or scoped constant cone) to NDJSON via ``leanexport``.

    Returns ``(ok, sha256_hex, byte_size, error_message)``.
    """
    out_p = Path(output_path)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    bins = discover_kernel_binaries(lake_dir=lake_dir, toolchain_spec=toolchain_spec)
    env = os.environ.copy()

    if lake_dir is not None:
        lake_bin = bins.get("lake")
        if not lake_bin:
            return False, "", 0, "lake binary not found"
        cmd = [lake_bin, "env", "leanexport", module_name]
        cwd = str(Path(lake_dir).resolve())
    else:
        exp_bin = bins.get("leanexport")
        if not exp_bin:
            return False, "", 0, "leanexport binary not found"
        cmd = [exp_bin, module_name]
        cwd = None
        if lean_path:
            env["LEAN_PATH"] = lean_path

    if target_constants:
        cmd.append("--")
        cmd.extend(target_constants)

    try:
        with out_p.open("wb") as fh:
            proc = subprocess.run(
                cmd,
                cwd=cwd,
                env=env,
                stdout=fh,
                stderr=subprocess.PIPE,
                timeout=timeout_s,
                check=False,
            )
    except subprocess.TimeoutExpired:
        return False, "", 0, f"leanexport timed out after {timeout_s:.1f}s"
    except Exception as exc:
        return False, "", 0, f"leanexport failed: {exc}"

    stderr_txt = proc.stderr.decode("utf-8", errors="replace").strip()
    if proc.returncode != 0:
        return False, "", 0, stderr_txt or f"leanexport exited with code {proc.returncode}"
    if "PANIC at " in stderr_txt or "not found in environment" in stderr_txt:
        return False, "", 0, stderr_txt[:500]
    size = out_p.stat().st_size
    if size == 0:
        return False, "", 0, "leanexport produced empty output"
    return True, _sha256_file_stream(out_p), size, ""


def verify_export_multi_kernel(
    ndjson_path: str | Path,
    *,
    target_module: str = "<export>",
    target_constants: Optional[Sequence[str]] = None,
    lake_dir: Optional[str | Path] = None,
    toolchain_spec: Optional[str] = None,
    paranoid: bool = True,
    allowed_axioms: Sequence[str] = STANDARD_LEAN_AXIOMS,
    use_sandbox: bool = False,
    timeout_s: float = 600.0,
) -> MultiKernelReport:
    """Replay an NDJSON export file through ``lake check --from-export --paranoid --json``."""
    t0 = time.perf_counter()
    ndp = Path(ndjson_path).resolve()
    tc_dir = resolve_toolchain_dir(lake_dir=lake_dir, toolchain_spec=toolchain_spec)
    tc_label = tc_dir.name if tc_dir is not None else "default"
    bins = discover_kernel_binaries(lake_dir=lake_dir, toolchain_spec=toolchain_spec)

    if not ndp.is_file():
        return MultiKernelReport(
            ok=False,
            mode="lake_check_paranoid" if paranoid else "lake_check",
            toolchain=tc_label,
            target_module=target_module,
            target_constants=tuple(target_constants or ()),
            export_sha256="",
            export_bytes=0,
            axioms_used=(),
            nonstandard_axioms=(),
            kernels={},
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            sandboxed=use_sandbox,
            errors=(f"NDJSON export file not found: {ndp}",),
        )

    export_sha = _sha256_file_stream(ndp)
    export_bytes = ndp.stat().st_size
    lake_bin = bins.get("lake")
    if not lake_bin:
        return MultiKernelReport(
            ok=False,
            mode="lake_check_paranoid" if paranoid else "lake_check",
            toolchain=tc_label,
            target_module=target_module,
            target_constants=tuple(target_constants or ()),
            export_sha256=export_sha,
            export_bytes=export_bytes,
            axioms_used=(),
            nonstandard_axioms=(),
            kernels={},
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            sandboxed=use_sandbox,
            errors=("lake binary not found",),
        )

    cmd = [lake_bin, "check", "--from-export", str(ndp), "--json"]
    if paranoid:
        cmd.append("--paranoid")
    if not use_sandbox:
        cmd.append("--inadvisably-no-sandbox")

    cwd = str(Path(lake_dir).resolve()) if lake_dir is not None else None
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return MultiKernelReport(
            ok=False,
            mode="lake_check_paranoid" if paranoid else "lake_check",
            toolchain=tc_label,
            target_module=target_module,
            target_constants=tuple(target_constants or ()),
            export_sha256=export_sha,
            export_bytes=export_bytes,
            axioms_used=(),
            nonstandard_axioms=(),
            kernels={},
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            sandboxed=use_sandbox,
            errors=(f"lake check timed out after {timeout_s:.1f}s",),
        )

    parsed = _extract_json_object(proc.stdout)
    errors: List[str] = []
    if parsed is not None:
        rep = parsed.get("report", {}) or {}
        kernels = _parse_lake_kernel_reports(rep.get("kernel_reports", {}) or {})
        ax_entry = rep.get("check_axioms", {}) or {}
        ax_str = ""
        if isinstance(ax_entry, dict):
            ax_out = ax_entry.get("output", {}) or {}
            if isinstance(ax_out, dict) and "str" in ax_out:
                ax_str = str(ax_out["str"].get("string", ""))
        axioms_used = _parse_axioms_string(ax_str)
        judgement = str(parsed.get("judgement", "rejected"))
        sandboxed_flag = bool(parsed.get("sandboxed", use_sandbox))
    else:
        plain = _parse_plain_text_lake_output(proc.stdout, proc.stderr, proc.returncode)
        if plain is None:
            err_msg = (proc.stderr or proc.stdout or f"lake check exited {proc.returncode}").strip()
            return MultiKernelReport(
                ok=False,
                mode="lake_check_paranoid" if paranoid else "lake_check",
                toolchain=tc_label,
                target_module=target_module,
                target_constants=tuple(target_constants or ()),
                export_sha256=export_sha,
                export_bytes=export_bytes,
                axioms_used=(),
                nonstandard_axioms=(),
                kernels={},
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                sandboxed=use_sandbox,
                errors=(err_msg[:500],),
            )
        kernels, axioms_used, judgement = plain
        sandboxed_flag = use_sandbox

    allowed_set = set(allowed_axioms)
    nonstandard = tuple(a for a in axioms_used if a not in allowed_set)
    if nonstandard:
        errors.append(f"Disallowed axioms used: {', '.join(nonstandard)}")

    if judgement != "accepted":
        errors.append(f"lake check judgement={judgement}")
    for kname, kv in kernels.items():
        if not kv.passed:
            errors.append(f"Kernel {kname} failed ({kv.judgement}): {kv.stderr_excerpt or kv.stdout_excerpt}")

    if paranoid and len(kernels) < 2:
        errors.append(f"Expected multiple kernels in paranoid mode, got {len(kernels)}")

    ok = (
        proc.returncode == 0
        and judgement == "accepted"
        and not nonstandard
        and bool(kernels)
        and all(v.passed for v in kernels.values())
        and not errors
    )
    return MultiKernelReport(
        ok=ok,
        mode="lake_check_paranoid" if paranoid else "lake_check",
        toolchain=tc_label,
        target_module=target_module,
        target_constants=tuple(target_constants or ()),
        export_sha256=export_sha,
        export_bytes=export_bytes,
        axioms_used=axioms_used,
        nonstandard_axioms=nonstandard,
        kernels=kernels,
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        sandboxed=sandboxed_flag,
        errors=tuple(errors),
    )


def verify_module_multi_kernel(
    module_name: str,
    *,
    lake_dir: str | Path,
    target_constants: Optional[Sequence[str]] = None,
    source_path: Optional[str | Path] = None,
    paranoid: bool = True,
    allowed_axioms: Sequence[str] = STANDARD_LEAN_AXIOMS,
    use_sandbox: bool = False,
    run_static_audit: bool = True,
    keep_export_path: Optional[str | Path] = None,
    timeout_s: float = 600.0,
) -> MultiKernelReport:
    """Export a Lake project module (or specific constants) and replay across all 6 kernels."""
    t0 = time.perf_counter()
    tc_dir = resolve_toolchain_dir(lake_dir=lake_dir)
    tc_label = tc_dir.name if tc_dir is not None else "default"

    audit_clean: Optional[bool] = None
    if run_static_audit and source_path is not None and Path(source_path).is_file():
        aud = audit_file(source_path)
        audit_clean = aud.clean
        if not aud.clean:
            codes = ", ".join(aud.issue_codes)
            return MultiKernelReport(
                ok=False,
                mode="lake_check_paranoid" if paranoid else "lake_check",
                toolchain=tc_label,
                target_module=module_name,
                target_constants=tuple(target_constants or ()),
                export_sha256="",
                export_bytes=0,
                axioms_used=(),
                nonstandard_axioms=(),
                kernels={},
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                sandboxed=use_sandbox,
                audit_clean=False,
                errors=(f"Static hostile audit failed: {codes}",),
            )

    with tempfile.TemporaryDirectory(prefix="lean_forge_mk_") as td:
        ndjson_p = Path(keep_export_path) if keep_export_path else (Path(td) / f"{module_name}.ndjson")
        ok_exp, exp_sha, exp_bytes, exp_err = export_module_ndjson(
            module_name,
            ndjson_p,
            lake_dir=lake_dir,
            target_constants=target_constants,
            timeout_s=timeout_s,
        )
        if not ok_exp:
            return MultiKernelReport(
                ok=False,
                mode="lake_check_paranoid" if paranoid else "lake_check",
                toolchain=tc_label,
                target_module=module_name,
                target_constants=tuple(target_constants or ()),
                export_sha256=exp_sha,
                export_bytes=exp_bytes,
                axioms_used=(),
                nonstandard_axioms=(),
                kernels={},
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                sandboxed=use_sandbox,
                audit_clean=audit_clean,
                errors=(exp_err,),
            )

        rep = verify_export_multi_kernel(
            ndjson_p,
            target_module=module_name,
            target_constants=target_constants,
            lake_dir=lake_dir,
            paranoid=paranoid,
            allowed_axioms=allowed_axioms,
            use_sandbox=use_sandbox,
            timeout_s=timeout_s,
        )
        return MultiKernelReport(
            ok=rep.ok,
            mode=rep.mode,
            toolchain=rep.toolchain,
            target_module=rep.target_module,
            target_constants=rep.target_constants,
            export_sha256=rep.export_sha256,
            export_bytes=rep.export_bytes,
            axioms_used=rep.axioms_used,
            nonstandard_axioms=rep.nonstandard_axioms,
            kernels=rep.kernels,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            sandboxed=rep.sandboxed,
            audit_clean=audit_clean,
            errors=rep.errors,
        )


def verify_file_multi_kernel(
    source_path: str | Path,
    *,
    module_name: Optional[str] = None,
    target_constants: Optional[Sequence[str]] = None,
    toolchain_spec: Optional[str] = None,
    paranoid: bool = True,
    strict_warnings: bool = True,
    allowed_axioms: Sequence[str] = STANDARD_LEAN_AXIOMS,
    run_static_audit: bool = True,
    use_sandbox: bool = False,
    timeout_s: float = 300.0,
) -> MultiKernelReport:
    """Compile a standalone ``.lean`` file, export NDJSON, and replay across all 6 kernels."""
    t0 = time.perf_counter()
    src_p = Path(source_path).resolve()
    mod = module_name or re.sub(r"[^A-Za-z0-9_]", "_", src_p.stem)
    tc_dir = resolve_toolchain_dir(toolchain_spec=toolchain_spec)
    tc_label = tc_dir.name if tc_dir is not None else "default"
    bins = discover_kernel_binaries(toolchain_spec=toolchain_spec)

    audit_clean: Optional[bool] = None
    if run_static_audit:
        aud = audit_file(src_p)
        audit_clean = aud.clean
        if not aud.clean:
            return MultiKernelReport(
                ok=False,
                mode="lake_check_paranoid" if paranoid else "lake_check",
                toolchain=tc_label,
                target_module=mod,
                target_constants=tuple(target_constants or ()),
                export_sha256="",
                export_bytes=0,
                axioms_used=(),
                nonstandard_axioms=(),
                kernels={},
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                sandboxed=use_sandbox,
                audit_clean=False,
                errors=(f"Static hostile audit failed: {', '.join(aud.issue_codes)}",),
            )

    lean_bin = bins.get("lean")
    if not lean_bin or tc_dir is None:
        return MultiKernelReport(
            ok=False,
            mode="lake_check_paranoid" if paranoid else "lake_check",
            toolchain=tc_label,
            target_module=mod,
            target_constants=tuple(target_constants or ()),
            export_sha256="",
            export_bytes=0,
            axioms_used=(),
            nonstandard_axioms=(),
            kernels={},
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            sandboxed=use_sandbox,
            audit_clean=audit_clean,
            errors=("lean toolchain binaries not found",),
        )

    with tempfile.TemporaryDirectory(prefix="lean_forge_file_mk_") as td:
        tdp = Path(td)
        olean = tdp / f"{mod}.olean"
        lean_lib = tc_dir / "lib" / "lean"
        lean_path = f"{tdp}:{lean_lib}"
        env = os.environ.copy()
        env["LEAN_PATH"] = lean_path
        compile_cmd = [lean_bin, "-R", str(src_p.parent)]
        if strict_warnings:
            compile_cmd.append("-DwarningAsError=true")
        compile_cmd.extend(["-o", str(olean), str(src_p)])
        cproc = subprocess.run(
            compile_cmd,
            cwd=str(src_p.parent),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if cproc.returncode != 0:
            err = (cproc.stderr or cproc.stdout or f"lean compile failed ({cproc.returncode})").strip()
            return MultiKernelReport(
                ok=False,
                mode="lake_check_paranoid" if paranoid else "lake_check",
                toolchain=tc_label,
                target_module=mod,
                target_constants=tuple(target_constants or ()),
                export_sha256="",
                export_bytes=0,
                axioms_used=(),
                nonstandard_axioms=(),
                kernels={},
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                sandboxed=use_sandbox,
                audit_clean=audit_clean,
                errors=(err[:500],),
            )

        ndjson_p = tdp / f"{mod}.ndjson"
        ok_exp, exp_sha, exp_bytes, exp_err = export_module_ndjson(
            mod,
            ndjson_p,
            lean_path=lean_path,
            target_constants=target_constants,
            toolchain_spec=toolchain_spec,
            timeout_s=timeout_s,
        )
        if not ok_exp:
            return MultiKernelReport(
                ok=False,
                mode="lake_check_paranoid" if paranoid else "lake_check",
                toolchain=tc_label,
                target_module=mod,
                target_constants=tuple(target_constants or ()),
                export_sha256=exp_sha,
                export_bytes=exp_bytes,
                axioms_used=(),
                nonstandard_axioms=(),
                kernels={},
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                sandboxed=use_sandbox,
                audit_clean=audit_clean,
                errors=(exp_err,),
            )

        rep = verify_export_multi_kernel(
            ndjson_p,
            target_module=mod,
            target_constants=target_constants,
            toolchain_spec=toolchain_spec,
            paranoid=paranoid,
            allowed_axioms=allowed_axioms,
            use_sandbox=use_sandbox,
            timeout_s=timeout_s,
        )
        return MultiKernelReport(
            ok=rep.ok,
            mode=rep.mode,
            toolchain=rep.toolchain,
            target_module=rep.target_module,
            target_constants=rep.target_constants,
            export_sha256=rep.export_sha256,
            export_bytes=rep.export_bytes,
            axioms_used=rep.axioms_used,
            nonstandard_axioms=rep.nonstandard_axioms,
            kernels=rep.kernels,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            sandboxed=rep.sandboxed,
            audit_clean=audit_clean,
            errors=rep.errors,
        )


def verify_source_multi_kernel(
    source: str,
    *,
    module_name: str = "LeanForgeInline",
    target_constants: Optional[Sequence[str]] = None,
    toolchain_spec: Optional[str] = None,
    paranoid: bool = True,
    strict_warnings: bool = True,
    allowed_axioms: Sequence[str] = STANDARD_LEAN_AXIOMS,
    run_static_audit: bool = True,
    use_sandbox: bool = False,
    timeout_s: float = 300.0,
) -> MultiKernelReport:
    """Write an inline Lean 4 source string to a temporary file and run multi-kernel verification."""
    if run_static_audit:
        aud = audit_source(source, source_path=f"{module_name}.lean")
        if not aud.clean:
            tc_dir = resolve_toolchain_dir(toolchain_spec=toolchain_spec)
            return MultiKernelReport(
                ok=False,
                mode="lake_check_paranoid" if paranoid else "lake_check",
                toolchain=tc_dir.name if tc_dir else "default",
                target_module=module_name,
                target_constants=tuple(target_constants or ()),
                export_sha256="",
                export_bytes=0,
                axioms_used=(),
                nonstandard_axioms=(),
                kernels={},
                elapsed_ms=0.0,
                sandboxed=use_sandbox,
                audit_clean=False,
                errors=(f"Static hostile audit failed: {', '.join(aud.issue_codes)}",),
            )
    with tempfile.TemporaryDirectory(prefix="lean_forge_src_mk_") as td:
        p = Path(td) / f"{module_name}.lean"
        p.write_text(source, encoding="utf-8")
        rep = verify_file_multi_kernel(
            p,
            module_name=module_name,
            target_constants=target_constants,
            toolchain_spec=toolchain_spec,
            paranoid=paranoid,
            strict_warnings=strict_warnings,
            allowed_axioms=allowed_axioms,
            run_static_audit=False,
            use_sandbox=use_sandbox,
            timeout_s=timeout_s,
        )
        if run_static_audit:
            return MultiKernelReport(
                ok=rep.ok,
                mode=rep.mode,
                toolchain=rep.toolchain,
                target_module=rep.target_module,
                target_constants=rep.target_constants,
                export_sha256=rep.export_sha256,
                export_bytes=rep.export_bytes,
                axioms_used=rep.axioms_used,
                nonstandard_axioms=rep.nonstandard_axioms,
                kernels=rep.kernels,
                elapsed_ms=rep.elapsed_ms,
                sandboxed=rep.sandboxed,
                audit_clean=True,
                errors=rep.errors,
            )
        return rep


def run_challenge_comparator(
    challenge_module: str,
    solution_module: str,
    theorems: Sequence[str],
    *,
    lake_dir: str | Path,
    permitted_axioms: Sequence[str] = STANDARD_LEAN_AXIOMS,
    paranoid: bool = True,
    use_sandbox: bool = False,
    timeout_s: float = 600.0,
) -> ComparatorReport:
    """Judge ``solution_module`` against a frozen ``challenge_module`` using ``lake comparator``."""
    t0 = time.perf_counter()
    ldir = Path(lake_dir).resolve()
    bins = discover_kernel_binaries(lake_dir=ldir)
    lake_bin = bins.get("lake")
    if not lake_bin:
        return ComparatorReport(
            ok=False,
            judgement="error",
            challenge_module=challenge_module,
            solution_module=solution_module,
            theorems=tuple(theorems),
            axioms_used=(),
            nonstandard_axioms=(),
            kernels={},
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            sandboxed=use_sandbox,
            errors=("lake binary not found",),
        )

    with tempfile.TemporaryDirectory(prefix="lean_forge_cmp_") as td:
        cfg_p = Path(td) / "comparator.json"
        cfg = {
            "challenge_module": challenge_module,
            "solution_module": solution_module,
            "theorem_names": list(theorems),
            "definition_names": [],
            "permitted_axioms": list(permitted_axioms),
        }
        cfg_p.write_text(json.dumps(cfg, indent=2), encoding="utf-8")

        cmd = [lake_bin, "comparator", "--config", str(cfg_p), "--json"]
        if paranoid:
            cmd.append("--paranoid")
        if not use_sandbox:
            cmd.append("--inadvisably-no-sandbox")

        try:
            proc = subprocess.run(
                cmd,
                cwd=str(ldir),
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return ComparatorReport(
                ok=False,
                judgement="timeout",
                challenge_module=challenge_module,
                solution_module=solution_module,
                theorems=tuple(theorems),
                axioms_used=(),
                nonstandard_axioms=(),
                kernels={},
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                sandboxed=use_sandbox,
                errors=(f"lake comparator timed out after {timeout_s:.1f}s",),
            )

        parsed = _extract_json_object(proc.stdout)
        if parsed is not None:
            rep = parsed.get("report", {}) or {}
            kernels = _parse_lake_kernel_reports(rep.get("kernel_reports", {}) or {})
            ax_entry = rep.get("check_axioms", {}) or {}
            ax_str = ""
            if isinstance(ax_entry, dict):
                ax_out = ax_entry.get("output", {}) or {}
                if isinstance(ax_out, dict) and "str" in ax_out:
                    ax_str = str(ax_out["str"].get("string", ""))
            axioms_used = _parse_axioms_string(ax_str)
            judgement = str(parsed.get("judgement", "rejected"))
            sandboxed_flag = bool(parsed.get("sandboxed", use_sandbox))
        else:
            plain = _parse_plain_text_lake_output(proc.stdout, proc.stderr, proc.returncode)
            if plain is None:
                err = (proc.stderr or proc.stdout or f"lake comparator exited {proc.returncode}").strip()
                return ComparatorReport(
                    ok=False,
                    judgement="error",
                    challenge_module=challenge_module,
                    solution_module=solution_module,
                    theorems=tuple(theorems),
                    axioms_used=(),
                    nonstandard_axioms=(),
                    kernels={},
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                    sandboxed=use_sandbox,
                    errors=(err[:500],),
                )
            kernels, axioms_used, judgement = plain
            sandboxed_flag = use_sandbox

        allowed_set = set(permitted_axioms)
        nonstandard = tuple(a for a in axioms_used if a not in allowed_set)
        errors: List[str] = []
        if judgement != "accepted":
            errors.append(f"comparator judgement={judgement}")
        if nonstandard:
            errors.append(f"Disallowed axioms: {', '.join(nonstandard)}")
        for kname, kv in kernels.items():
            if not kv.passed:
                errors.append(f"Kernel {kname} failed: {kv.stderr_excerpt or kv.stdout_excerpt}")

        ok = proc.returncode == 0 and judgement == "accepted" and not nonstandard and not errors
        return ComparatorReport(
            ok=ok,
            judgement=judgement,
            challenge_module=challenge_module,
            solution_module=solution_module,
            theorems=tuple(theorems),
            axioms_used=axioms_used,
            nonstandard_axioms=nonstandard,
            kernels=kernels,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            sandboxed=sandboxed_flag,
            errors=tuple(errors),
            raw_report=parsed,
        )
