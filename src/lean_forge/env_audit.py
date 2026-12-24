"""Compiled Lean 4 ``Environment`` Constant Walker & Kernel Dependency Auditor.

Goes beyond static source regexes by loading compiled ``.olean`` modules directly
through Lean 4's own ``Environment`` API (``importModules`` with ``trustLevel := 0``
and ``loadExts := true`` — without elaborating any untrusted syntax or macros)
and walking the full transitive dependency cone (``ConstantInfo.getUsedConstantsAsSet``)
of every target declaration.

Detects, at any import depth (including macro/``elab``-smuggled proofs):
  - ``sorryAx`` (``sorry_axiom``)
  - ``Lean.ofReduceBool`` / ``Lean.trustCompiler`` (``compiler_trust_axiom``)
  - Any non-standard ``ConstantInfo.axiomInfo`` outside ``{propext, Classical.choice, Quot.sound}``
  - Non-toolchain ``@[extern]`` constants (``Lean.isExtern``)
  - Non-toolchain ``@[implemented_by]`` constants (``Lean.Compiler.getImplementedBy?``)
  - Non-toolchain ``unsafe`` constants (``ConstantInfo.isUnsafe``)
  - Non-toolchain ``partial`` / ``opaque`` constants (``ConstantInfo.opaqueInfo``)

To avoid cold ``lean --run`` startup overhead on repeated calls, the tiny Lean walker
is compiled once per ``(lean_version, walker_sha256)`` into a native executable under
``~/.cache/lean-forge/`` via ``lean -c`` + ``leanc``, transparently falling back to
``lean --run`` if ``leanc`` is unavailable.
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .audit import STANDARD_LEAN_AXIOMS, strip_lean_comments_and_strings

_CACHE_LOCK = threading.Lock()
_WALKER_CACHE: Dict[Tuple[str, str], Optional[Path]] = {}

_FORBIDDEN_AXIOM_NAMES: frozenset[str] = frozenset({
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
})

_IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([A-Za-z_][A-Za-z0-9_'.]*(?:\s+[A-Za-z_][A-Za-z0-9_'.]*)*)"
)

_LEAN_WALKER_SOURCE = r"""import Lean.Environment
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr

open Lean

private def isStdAxiom (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

private def isSorryAxiom (n : Name) : Bool :=
  let s := n.toString
  n == `sorryAx || s.endsWith ".sorryAx"

private def isCompilerTrustAxiom (n : Name) : Bool :=
  let s := n.toString
  n == `Lean.ofReduceBool || n == `Lean.trustCompiler ||
  s.endsWith ".ofReduceBool" || s.endsWith ".trustCompiler" ||
  (s.splitOn "._native.").length > 1

private def isToolchainMod (modName : Name) : Bool :=
  let s := modName.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Lean" || s.startsWith "Lean." ||
  s == "Lake" || s.startsWith "Lake."

private def isFromToolchain (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some midx =>
    let modName := env.header.moduleNames[midx.toNat]!
    isToolchainMod modName
  | none => false

private def isDigitsList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all Char.isDigit

private def isCompilerEqLemma (n : Name) : Bool :=
  match n with
  | .str _ suffix =>
    let cs := suffix.toList
    suffix == "eq_def" ||
    (suffix.startsWith "eq_" && isDigitsList (cs.drop 3)) ||
    (suffix.startsWith "congr_eq_" && isDigitsList (cs.drop 9)) ||
    (suffix.startsWith "match_" && isDigitsList (cs.drop 6))
  | _ => false

private def isInternalHelper (n : Name) : Bool :=
  if n.isInternal then true
  else if isCompilerEqLemma n then true
  else
    let s := n.toString
    s.endsWith "._unsafe_rec" || s.endsWith "._cstage1" || s.endsWith "._cstage2" ||
    s.endsWith ".casesOn" || s.endsWith ".recOn" ||
    s.endsWith ".brecOn" || s.endsWith ".below" || s.endsWith ".noConfusion" ||
    s.endsWith ".noConfusionType" || s.endsWith ".binductionOn" || s.endsWith ".injEq"

private def isCompilerCtorIdxImpl (env : Environment) (n ib : Name) : Bool :=
  match n with
  | .str parent "ctorIdx" =>
    if ib == (n ++ `_impl) then
      match env.find? parent with
      | some (.inductInfo _) => true
      | _ => false
    else
      false
  | _ => false

private def constKindStr : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "defn"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  match args with
  | modStr :: roots =>
    let modName := modStr.toName
    let env ← importModules #[{ module := modName }] {} (trustLevel := 0) (loadExts := true)
    let targetNames : List Name :=
      if roots.isEmpty then
        match env.getModuleIdx? modName with
        | some midx =>
          let names := env.header.moduleData[midx.toNat]!.constNames
          names.toList.filter fun n =>
            if isInternalHelper n then false
            else
              match env.find? n with
              | some (.thmInfo _) => true
              | some (.defnInfo _) => true
              | some (.opaqueInfo _) => true
              | some (.axiomInfo _) => true
              | _ => false
        | none => []
      else
        roots.map String.toName
    let mut totalVisited : Nat := 0
    for r in targetNames do
      match env.find? r with
      | none => IO.println s!"MISSING|{r}"
      | some rootCi =>
        IO.println s!"TARGET|{r}|{constKindStr rootCi}"
        let mut visited : NameSet := {}
        let mut work : List Name := [r]
        while !work.isEmpty do
          match work with
          | [] => break
          | n :: rest =>
            work := rest
            if visited.contains n then continue
            visited := visited.insert n
            totalVisited := totalVisited + 1
            if let some ci := env.find? n then
              for d in ci.getUsedConstantsAsSet do
                if !visited.contains d then
                  work := d :: work
              match ci with
              | .axiomInfo _ =>
                IO.println s!"AXIOM|{r}|{n}|{isStdAxiom n}|{isSorryAxiom n}|{isCompilerTrustAxiom n}"
              | .opaqueInfo _ =>
                if !isFromToolchain env n then
                  if env.contains (n ++ `_unsafe_rec) then
                    IO.println s!"PARTIAL|{r}|{n}"
                  else
                    IO.println s!"OPAQUE|{r}|{n}"
              | _ => pure ()
              if ci.isUnsafe && !isFromToolchain env n then
                IO.println s!"UNSAFE|{r}|{n}"
              if isExtern env n && !isFromToolchain env n then
                IO.println s!"EXTERN|{r}|{n}"
              if let some ib := Compiler.getImplementedBy? env n then
                if !isFromToolchain env n && !isCompilerCtorIdxImpl env n ib then
                  IO.println s!"IMPLBY|{r}|{n}|{ib}"
    IO.println s!"STATS|{totalVisited}"
  | _ => IO.println "USAGE"
"""


@dataclass(frozen=True)
class EnvAuditFinding:
    """Single violation discovered while walking a compiled Lean ``Environment``."""

    theorem: str
    constant: str
    kind: str
    detail: str = ""

    def to_dict(self) -> Dict[str, Any]:
        out: Dict[str, Any] = {
            "theorem": self.theorem,
            "constant": self.constant,
            "kind": self.kind,
        }
        if self.detail:
            out["detail"] = self.detail
        return out


@dataclass(frozen=True)
class EnvironmentAuditReport:
    """Result of walking the transitive ``ConstantInfo`` cone in Lean's compiled ``Environment``."""

    ran: bool
    ok: bool
    degraded: bool
    module_name: str
    audited_theorems: Tuple[str, ...]
    audited_declarations: Tuple[str, ...]
    axioms_by_theorem: Dict[str, Tuple[str, ...]]
    findings: Tuple[EnvAuditFinding, ...]
    missing_theorems: Tuple[str, ...] = ()
    constants_visited: int = 0
    backend: str = "native_walker"
    elapsed_ms: float = 0.0
    error: Optional[str] = None

    @property
    def finding_kinds(self) -> Tuple[str, ...]:
        return tuple(f.kind for f in self.findings)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ran": self.ran,
            "ok": self.ok,
            "degraded": self.degraded,
            "module_name": self.module_name,
            "audited_theorems": list(self.audited_theorems),
            "audited_declarations": list(self.audited_declarations),
            "axioms_by_theorem": {k: list(v) for k, v in self.axioms_by_theorem.items()},
            "findings": [f.to_dict() for f in self.findings],
            "missing_theorems": list(self.missing_theorems),
            "constants_visited": self.constants_visited,
            "backend": self.backend,
            "elapsed_ms": round(self.elapsed_ms, 2),
            "error": self.error,
        }


def _resolve_tool(name: str) -> Optional[str]:
    if os.path.isabs(name) or "/" in name:
        p = Path(name)
        return str(p) if p.is_file() else None
    found = shutil.which(name)
    if found:
        return found
    cand = Path.home() / ".elan" / "bin" / name
    if cand.is_file():
        return str(cand)
    return None


def _resolve_leanc(lean_bin: str) -> Optional[str]:
    sibling = Path(lean_bin).resolve().parent / "leanc"
    if sibling.is_file():
        return str(sibling)
    return _resolve_tool("leanc")


def _get_lean_ver_tag(lean_bin: str) -> str:
    try:
        proc = subprocess.run(
            [lean_bin, "--version"],
            capture_output=True,
            text=True,
            timeout=10.0,
            check=False,
        )
        first = (proc.stdout or proc.stderr or "unknown").strip().splitlines()
        return first[0].strip() if first else "unknown"
    except Exception:
        return "unknown"


def _get_cache_dir() -> Path:
    cand = Path.home() / ".cache" / "lean-forge"
    try:
        cand.mkdir(parents=True, exist_ok=True)
        probe = cand / f".probe_{os.getpid()}"
        probe.write_bytes(b"")
        probe.unlink()
        return cand
    except OSError:
        fb = Path(tempfile.gettempdir()) / "lean_forge_cache"
        fb.mkdir(parents=True, exist_ok=True)
        return fb


def _ensure_compiled_walker(lean_bin: str, timeout_s: float = 90.0) -> Optional[Path]:
    """Compile and cache the native Lean Environment walker binary, or return ``None``."""
    if os.environ.get("LEAN_FORGE_DISABLE_NATIVE_WALKER", "").lower() in ("1", "true", "yes"):
        return None
    ver_tag = _get_lean_ver_tag(lean_bin)
    digest = hashlib.sha256((ver_tag + "\n" + _LEAN_WALKER_SOURCE).encode("utf-8")).hexdigest()[:16]
    cache_key = (lean_bin, digest)

    with _CACHE_LOCK:
        if cache_key in _WALKER_CACHE:
            cached = _WALKER_CACHE[cache_key]
            if cached is not None and cached.is_file():
                return cached

        cache_dir = _get_cache_dir()
        exe_ext = ".exe" if os.name == "nt" else ""
        exe_path = cache_dir / f"env_walker_{digest}{exe_ext}"
        if exe_path.is_file():
            _WALKER_CACHE[cache_key] = exe_path
            return exe_path

        leanc_bin = _resolve_leanc(lean_bin)
        if not leanc_bin:
            _WALKER_CACHE[cache_key] = None
            return None

        try:
            with tempfile.TemporaryDirectory(prefix="lean_forge_walker_build_") as td:
                td_p = Path(td)
                src_p = td_p / "EnvWalker.lean"
                c_p = td_p / "EnvWalker.c"
                tmp_exe = cache_dir / f".env_walker_{digest}_{os.getpid()}{exe_ext}"
                src_p.write_text(_LEAN_WALKER_SOURCE, encoding="utf-8")

                r_c = subprocess.run(
                    [lean_bin, "-R", str(td_p), "-c", str(c_p), str(src_p)],
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                )
                if r_c.returncode != 0 or not c_p.is_file():
                    _WALKER_CACHE[cache_key] = None
                    return None

                r_cc = subprocess.run(
                    [leanc_bin, "-O2", str(c_p), "-o", str(tmp_exe)],
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                )
                if r_cc.returncode != 0 or not tmp_exe.is_file():
                    tmp_exe.unlink(missing_ok=True)
                    _WALKER_CACHE[cache_key] = None
                    return None

                os.replace(tmp_exe, exe_path)
                _WALKER_CACHE[cache_key] = exe_path
                return exe_path
        except Exception:
            _WALKER_CACHE[cache_key] = None
            return None


def extract_import_modules(source: str) -> List[str]:
    """Extract all imported module names from a Lean 4 source string (comments/strings stripped)."""
    stripped, _ = strip_lean_comments_and_strings(source)
    mods: List[str] = []
    for line in stripped.splitlines():
        m = _IMPORT_LINE_RE.match(line)
        if not m:
            continue
        for tok in m.group(1).split():
            if tok and tok not in mods:
                mods.append(tok)
    return mods


def module_name_to_rel_path(module_name: str) -> Path:
    """Convert a dotted Lean module name like ``Pkg.Sub.Mod`` to ``Path('Pkg/Sub/Mod.lean')``."""
    parts = [p for p in module_name.split(".") if p]
    if not parts:
        raise ValueError(f"Invalid Lean module name: {module_name!r}")
    return Path(*parts).with_suffix(".lean")


def path_to_module_name(file_path: Path, project_root: Path) -> str:
    """Convert a ``.lean`` path under ``project_root`` to its dotted Lean module name."""
    rel = file_path.resolve().relative_to(project_root.resolve()).with_suffix("")
    return ".".join(rel.parts)


def extract_local_imports(file_path: Path, project_root: Path) -> List[Tuple[str, Path]]:
    """Return ``[(module_name, resolved_path), ...]`` for imports that exist locally under ``project_root``."""
    root = project_root.resolve()
    src = file_path.read_text(encoding="utf-8")
    local: List[Tuple[str, Path]] = []
    seen: set[Path] = set()
    for mod in extract_import_modules(src):
        cand = (root / module_name_to_rel_path(mod)).resolve()
        if cand.is_file() and cand not in seen:
            try:
                cand.relative_to(root)
            except ValueError:
                continue
            seen.add(cand)
            local.append((mod, cand))
    return local


def discover_project_root(file_path: Path, *, max_up: int = 6) -> Path:
    """Infer the Lean project root for ``file_path`` from its local imports or Lake marker files."""
    resolved = file_path.resolve()
    imports = extract_import_modules(resolved.read_text(encoding="utf-8"))
    cur = resolved.parent
    lake_root: Optional[Path] = None
    for _ in range(max_up + 1):
        for mod in imports:
            cand = cur / module_name_to_rel_path(mod)
            if cand.is_file():
                return cur
        if lake_root is None and (
            (cur / "lakefile.lean").is_file()
            or (cur / "lakefile.toml").is_file()
            or (cur / "lean-toolchain").is_file()
        ):
            lake_root = cur
        if cur.parent == cur:
            break
        cur = cur.parent
    return lake_root if lake_root is not None else resolved.parent


def topological_import_waves(
    files: Sequence[Path],
    project_root: Path,
) -> Tuple[List[List[Path]], Dict[Path, Tuple[Path, ...]]]:
    """Order ``files`` (plus any transitive local imports under ``project_root``) into parallel DAG waves.

    Returns ``(waves, deps_map)`` where ``deps_map[p]`` lists direct local dependencies of ``p``.
    Raises ``ValueError`` if a cyclic local import is detected.
    """
    root = project_root.resolve()
    all_nodes: set[Path] = set()
    deps_map: Dict[Path, Tuple[Path, ...]] = {}
    queue: List[Path] = [Path(p).resolve() for p in files]

    while queue:
        cur = queue.pop()
        if cur in all_nodes:
            continue
        all_nodes.add(cur)
        local_deps = [dep_path for _, dep_path in extract_local_imports(cur, root) if dep_path != cur]
        deps_map[cur] = tuple(local_deps)
        for dep in local_deps:
            if dep not in all_nodes:
                queue.append(dep)

    in_deg: Dict[Path, int] = {n: len(deps_map[n]) for n in all_nodes}
    rev_adj: Dict[Path, List[Path]] = {n: [] for n in all_nodes}
    for node, deps in deps_map.items():
        for dep in deps:
            rev_adj[dep].append(node)

    waves: List[List[Path]] = []
    ready = sorted([n for n, d in in_deg.items() if d == 0], key=lambda p: p.as_posix())
    processed = 0
    while ready:
        waves.append(ready)
        processed += len(ready)
        next_ready: List[Path] = []
        for n in ready:
            for child in rev_adj[n]:
                in_deg[child] -= 1
                if in_deg[child] == 0:
                    next_ready.append(child)
        ready = sorted(next_ready, key=lambda p: p.as_posix())

    if processed != len(all_nodes):
        cyclic = sorted(
            p.relative_to(root).as_posix() for p, d in in_deg.items() if d > 0
        )
        raise ValueError(f"Cyclic local Lean imports detected among: {', '.join(cyclic)}")

    return waves, deps_map


def parse_env_walker_output(
    stdout: str,
    *,
    module_name: str,
    requested_theorems: Optional[Sequence[str]] = None,
    allow_opaque: bool = False,
    backend: str = "native_walker",
    elapsed_ms: float = 0.0,
) -> EnvironmentAuditReport:
    """Parse structured stdout lines emitted by the Lean ``Environment`` walker."""
    audited_decls: List[str] = []
    audited_thms: List[str] = []
    axioms_map: Dict[str, List[str]] = {}
    findings: List[EnvAuditFinding] = []
    missing: List[str] = []
    constants_visited = 0

    for raw_ln in stdout.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        parts = ln.split("|")
        tag = parts[0]
        if tag == "TARGET" and len(parts) >= 3:
            nm, kind = parts[1], parts[2]
            if nm not in audited_decls:
                audited_decls.append(nm)
            if kind == "thm" or (requested_theorems is not None and nm in requested_theorems):
                if nm not in audited_thms:
                    audited_thms.append(nm)
                axioms_map.setdefault(nm, [])
        elif tag == "MISSING" and len(parts) >= 2:
            nm = parts[1]
            missing.append(nm)
            findings.append(
                EnvAuditFinding(
                    theorem=nm,
                    constant=nm,
                    kind="missing_theorem",
                    detail=f"Target declaration `{nm}` was not found in compiled Environment of `{module_name}`.",
                )
            )
        elif tag == "AXIOM" and len(parts) >= 6:
            root, ax_name = parts[1], parts[2]
            is_std = parts[3] == "true"
            is_sorry = parts[4] == "true"
            is_compiler = parts[5] == "true"
            if root in axioms_map and ax_name not in axioms_map[root]:
                axioms_map[root].append(ax_name)
            if is_sorry or ax_name == "sorryAx" or ax_name.endswith(".sorryAx"):
                findings.append(
                    EnvAuditFinding(
                        theorem=root,
                        constant=ax_name,
                        kind="sorry_axiom",
                        detail=f"Transitive dependency on `{ax_name}` (incomplete/sorry proof).",
                    )
                )
            elif (
                is_compiler
                or ax_name in ("Lean.ofReduceBool", "Lean.trustCompiler")
                or "._native." in ax_name
                or ax_name.endswith((".ofReduceBool", ".trustCompiler"))
            ):
                findings.append(
                    EnvAuditFinding(
                        theorem=root,
                        constant=ax_name,
                        kind="compiler_trust_axiom",
                        detail=f"Transitive dependency on compiler-trust axiom `{ax_name}`.",
                    )
                )
            elif (not is_std) or (ax_name not in STANDARD_LEAN_AXIOMS):
                findings.append(
                    EnvAuditFinding(
                        theorem=root,
                        constant=ax_name,
                        kind="nonstandard_axiom",
                        detail=f"Transitive dependency on non-standard axiom `{ax_name}`.",
                    )
                )
        elif tag == "EXTERN" and len(parts) >= 3:
            root, cname = parts[1], parts[2]
            findings.append(
                EnvAuditFinding(
                    theorem=root,
                    constant=cname,
                    kind="extern_constant",
                    detail=f"Transitive dependency on non-toolchain @[extern] constant `{cname}`.",
                )
            )
        elif tag == "IMPLBY" and len(parts) >= 4:
            root, cname, target = parts[1], parts[2], parts[3]
            findings.append(
                EnvAuditFinding(
                    theorem=root,
                    constant=cname,
                    kind="implemented_by_constant",
                    detail=f"Non-toolchain constant `{cname}` has @[implemented_by {target}].",
                )
            )
        elif tag == "UNSAFE" and len(parts) >= 3:
            root, cname = parts[1], parts[2]
            findings.append(
                EnvAuditFinding(
                    theorem=root,
                    constant=cname,
                    kind="unsafe_constant",
                    detail=f"Transitive dependency on unsafe constant `{cname}`.",
                )
            )
        elif tag == "PARTIAL" and len(parts) >= 3:
            root, cname = parts[1], parts[2]
            findings.append(
                EnvAuditFinding(
                    theorem=root,
                    constant=cname,
                    kind="partial_constant",
                    detail=f"Transitive dependency on non-terminating partial definition `{cname}`.",
                )
            )
        elif tag == "OPAQUE" and len(parts) >= 3:
            root, cname = parts[1], parts[2]
            if not allow_opaque:
                findings.append(
                    EnvAuditFinding(
                        theorem=root,
                        constant=cname,
                        kind="opaque_constant",
                        detail=f"Transitive dependency on non-toolchain opaque constant `{cname}`.",
                    )
                )
        elif tag == "STATS" and len(parts) >= 2:
            try:
                constants_visited = int(parts[1])
            except ValueError:
                pass

    # Deduplicate findings while preserving deterministic order
    dedup_findings = tuple(dict.fromkeys(findings))
    final_axioms = {k: tuple(sorted(v)) for k, v in axioms_map.items()}
    return EnvironmentAuditReport(
        ran=True,
        ok=(len(dedup_findings) == 0 and len(missing) == 0),
        degraded=False,
        module_name=module_name,
        audited_theorems=tuple(audited_thms),
        audited_declarations=tuple(audited_decls),
        axioms_by_theorem=final_axioms,
        findings=dedup_findings,
        missing_theorems=tuple(missing),
        constants_visited=constants_visited,
        backend=backend,
        elapsed_ms=elapsed_ms,
    )


def audit_olean_environment(
    module_name: str,
    lean_paths: Sequence[str | Path],
    *,
    theorem_names: Optional[Sequence[str]] = None,
    lean_bin: str = "lean",
    timeout_s: float = 60.0,
    allow_opaque: bool = False,
    allow_degraded: bool = False,
) -> EnvironmentAuditReport:
    """Audit a compiled ``.olean`` module by walking Lean's ``Environment`` constant graph.

    Fail-closed by default when ``lean`` is unavailable; pass ``allow_degraded=True``
    only when explicitly permitting degraded execution without a Lean toolchain.
    """
    t0 = time.perf_counter()
    resolved_lean = _resolve_tool(lean_bin)
    if not resolved_lean:
        if allow_degraded:
            return EnvironmentAuditReport(
                ran=False,
                ok=True,
                degraded=True,
                module_name=module_name,
                audited_theorems=(),
                audited_declarations=(),
                axioms_by_theorem={},
                findings=(),
                backend="degraded",
                elapsed_ms=(time.perf_counter() - t0) * 1e3,
                error="lean binary unavailable (gracefully degraded via allow_degraded=True)",
            )
        return EnvironmentAuditReport(
            ran=False,
            ok=False,
            degraded=False,
            module_name=module_name,
            audited_theorems=(),
            audited_declarations=(),
            axioms_by_theorem={},
            findings=(),
            backend="unavailable",
            elapsed_ms=(time.perf_counter() - t0) * 1e3,
            error="lean binary not found on PATH or ~/.elan/bin (fail-closed Environment audit)",
        )

    env = dict(os.environ)
    path_parts = [str(Path(p).resolve()) for p in lean_paths]
    if env.get("LEAN_PATH"):
        path_parts.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(path_parts)

    roots = [str(nm) for nm in (theorem_names or ())]
    walker_exe = _ensure_compiled_walker(resolved_lean, timeout_s=max(timeout_s, 90.0))

    try:
        if walker_exe is not None:
            backend = "native_walker"
            proc = subprocess.run(
                [str(walker_exe), module_name, *roots],
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        else:
            backend = "lean_run_walker"
            with tempfile.TemporaryDirectory(prefix="lean_forge_env_run_") as td:
                wp = Path(td) / "EnvWalker.lean"
                wp.write_text(_LEAN_WALKER_SOURCE, encoding="utf-8")
                proc = subprocess.run(
                    [resolved_lean, "--run", str(wp), module_name, *roots],
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                )
    except subprocess.TimeoutExpired:
        return EnvironmentAuditReport(
            ran=False,
            ok=False,
            degraded=False,
            module_name=module_name,
            audited_theorems=(),
            audited_declarations=(),
            axioms_by_theorem={},
            findings=(),
            backend="timeout",
            elapsed_ms=(time.perf_counter() - t0) * 1e3,
            error=f"Lean Environment walker timed out after {timeout_s:g}s",
        )

    elapsed_ms = (time.perf_counter() - t0) * 1e3
    if proc.returncode != 0:
        err_msg = (proc.stderr or proc.stdout or f"walker exited with code {proc.returncode}").strip()
        return EnvironmentAuditReport(
            ran=False,
            ok=False,
            degraded=False,
            module_name=module_name,
            audited_theorems=(),
            audited_declarations=(),
            axioms_by_theorem={},
            findings=(),
            backend=backend,
            elapsed_ms=elapsed_ms,
            error=err_msg[:600],
        )

    return parse_env_walker_output(
        proc.stdout or "",
        module_name=module_name,
        requested_theorems=theorem_names,
        allow_opaque=allow_opaque,
        backend=backend,
        elapsed_ms=elapsed_ms,
    )


def audit_source_environment(
    source: str,
    *,
    theorem_names: Optional[Sequence[str]] = None,
    module_name: str = "LeanForgeEnvTarget",
    extra_lean_path: Optional[Sequence[str | Path]] = None,
    lean_bin: str = "lean",
    timeout_s: float = 60.0,
    allow_opaque: bool = False,
    allow_degraded: bool = False,
) -> EnvironmentAuditReport:
    """Compile a Lean 4 source string to ``.olean`` and walk its kernel ``Environment``."""
    t0 = time.perf_counter()
    resolved_lean = _resolve_tool(lean_bin)
    if not resolved_lean:
        return audit_olean_environment(
            module_name,
            (),
            theorem_names=theorem_names,
            lean_bin=lean_bin,
            timeout_s=timeout_s,
            allow_opaque=allow_opaque,
            allow_degraded=allow_degraded,
        )

    safe_mod = re.sub(r"[^A-Za-z0-9_]", "_", module_name) or "LeanForgeEnvTarget"
    if safe_mod[0].isdigit():
        safe_mod = f"M_{safe_mod}"

    with tempfile.TemporaryDirectory(prefix="lean_forge_env_src_") as td:
        td_p = Path(td)
        lean_file = td_p / f"{safe_mod}.lean"
        olean_file = td_p / f"{safe_mod}.olean"
        lean_file.write_text(source, encoding="utf-8")

        lean_paths = [td_p, *(Path(p) for p in (extra_lean_path or ()))]
        env = dict(os.environ)
        parts = [str(p.resolve()) for p in lean_paths]
        if env.get("LEAN_PATH"):
            parts.append(env["LEAN_PATH"])
        env["LEAN_PATH"] = os.pathsep.join(parts)

        try:
            proc = subprocess.run(
                [resolved_lean, "-R", str(td_p), "-o", str(olean_file), str(lean_file)],
                cwd=str(td_p),
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return EnvironmentAuditReport(
                ran=False,
                ok=False,
                degraded=False,
                module_name=safe_mod,
                audited_theorems=(),
                audited_declarations=(),
                axioms_by_theorem={},
                findings=(),
                backend="compile_timeout",
                elapsed_ms=(time.perf_counter() - t0) * 1e3,
                error=f"lean timed out after {timeout_s:g}s compiling source for Environment audit",
            )

        if proc.returncode != 0 or not olean_file.is_file():
            err_msg = (proc.stderr or proc.stdout or f"lean exited with code {proc.returncode}").strip()
            return EnvironmentAuditReport(
                ran=False,
                ok=False,
                degraded=False,
                module_name=safe_mod,
                audited_theorems=(),
                audited_declarations=(),
                axioms_by_theorem={},
                findings=(),
                backend="compile_failed",
                elapsed_ms=(time.perf_counter() - t0) * 1e3,
                error=err_msg[:600],
            )

        return audit_olean_environment(
            safe_mod,
            lean_paths,
            theorem_names=theorem_names,
            lean_bin=resolved_lean,
            timeout_s=timeout_s,
            allow_opaque=allow_opaque,
            allow_degraded=allow_degraded,
        )


def audit_file_environment(
    path: str | Path,
    *,
    project_root: Optional[str | Path] = None,
    theorem_names: Optional[Sequence[str]] = None,
    extra_lean_path: Optional[Sequence[str | Path]] = None,
    lean_bin: str = "lean",
    timeout_s: float = 60.0,
    allow_opaque: bool = False,
    allow_degraded: bool = False,
) -> EnvironmentAuditReport:
    """Compile a ``.lean`` file (plus any local imports under ``project_root``) and walk its ``Environment``."""
    t0 = time.perf_counter()
    target_path = Path(path).resolve()
    root = Path(project_root).resolve() if project_root is not None else discover_project_root(target_path)
    mod_name = path_to_module_name(target_path, root)
    top_seg = mod_name.split(".", 1)[0]
    if top_seg in ("Init", "Std", "Lean", "Lake"):
        return EnvironmentAuditReport(
            ran=False,
            ok=False,
            degraded=False,
            module_name=mod_name,
            audited_theorems=(),
            audited_declarations=(),
            axioms_by_theorem={},
            findings=(
                EnvAuditFinding(
                    theorem=mod_name,
                    constant=mod_name,
                    kind="toolchain_module_spoof",
                    detail=f"Local module `{mod_name}` collides with reserved Lean toolchain prefix `{top_seg}`.",
                ),
            ),
            backend="spoof_guard",
            elapsed_ms=(time.perf_counter() - t0) * 1e3,
            error=f"Local module `{mod_name}` collides with reserved Lean toolchain prefix `{top_seg}`",
        )

    resolved_lean = _resolve_tool(lean_bin)
    if not resolved_lean:
        return audit_olean_environment(
            mod_name,
            (),
            theorem_names=theorem_names,
            lean_bin=lean_bin,
            timeout_s=timeout_s,
            allow_opaque=allow_opaque,
            allow_degraded=allow_degraded,
        )

    waves, _ = topological_import_waves([target_path], root)
    with tempfile.TemporaryDirectory(prefix="lean_forge_env_file_") as bld_td:
        bld = Path(bld_td)
        lean_paths = [bld, *(Path(p) for p in (extra_lean_path or ()))]
        env = dict(os.environ)
        parts = [str(p.resolve()) for p in lean_paths]
        if env.get("LEAN_PATH"):
            parts.append(env["LEAN_PATH"])
        env["LEAN_PATH"] = os.pathsep.join(parts)

        for wave in waves:
            for dep_file in wave:
                rel_olean = dep_file.relative_to(root).with_suffix(".olean")
                olean_out = bld / rel_olean
                olean_out.parent.mkdir(parents=True, exist_ok=True)
                proc = subprocess.run(
                    [resolved_lean, "-R", str(root), "-o", str(olean_out), str(dep_file)],
                    cwd=str(root),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                )
                if proc.returncode != 0 or not olean_out.is_file():
                    err_msg = (proc.stderr or proc.stdout or f"lean exited with code {proc.returncode}").strip()
                    return EnvironmentAuditReport(
                        ran=False,
                        ok=False,
                        degraded=False,
                        module_name=mod_name,
                        audited_theorems=(),
                        audited_declarations=(),
                        axioms_by_theorem={},
                        findings=(),
                        backend="compile_failed",
                        elapsed_ms=(time.perf_counter() - t0) * 1e3,
                        error=f"Failed compiling {dep_file.name}: {err_msg[:500]}",
                    )

        return audit_olean_environment(
            mod_name,
            lean_paths,
            theorem_names=theorem_names,
            lean_bin=resolved_lean,
            timeout_s=timeout_s,
            allow_opaque=allow_opaque,
            allow_degraded=allow_degraded,
        )


__all__ = [
    "EnvAuditFinding",
    "EnvironmentAuditReport",
    "audit_file_environment",
    "audit_olean_environment",
    "audit_source_environment",
    "discover_project_root",
    "extract_import_modules",
    "extract_local_imports",
    "module_name_to_rel_path",
    "parse_env_walker_output",
    "path_to_module_name",
    "topological_import_waves",
]
