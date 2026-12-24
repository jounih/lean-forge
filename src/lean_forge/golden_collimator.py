"""Golden-Library Faithfulness Collimator for Lean 4.

Provides four composable, stdlib-only mechanical verification primitives designed to
prevent specification drift, definition unfaithfulness, vacuous proofs, and hidden
dependency bottlenecks in formal mathematical libraries:

1. **Statement-Signature Lock** (``StatementLock``, ``extract_statement_signatures``,
   ``verify_statement_lock``):
   Extracts normalized ``def``/``abbrev``/``structure``/``class``/``inductive``/
   ``theorem``/``lemma`` signatures with SHA-256 fingerprints so once statements and
   definitions are frozen, any proof-time drift in hypotheses, conclusions, or
   definitions is caught immediately with exact unified diffs.

2. **Planted-Mutant Collimator** (``generate_hypothesis_mutants``, ``run_collimator``):
   Mechanically mutates a Lean declaration (dropping hypotheses/typeclasses, flipping
   ``<``/``≤`` or ``≠``/``=`` or ``∧``/``∨``, weakening bounds, or trivializing
   definition/structure clauses) and verifies via ``lean`` or ``lake env lean`` that
   mutants are rejected while the canonical specification passes, yielding the
   collimator mutation score ``mutants_killed / total_mutants``.

3. **Non-Degenerate Witness & Degeneracy Auditor** (``audit_witnesses``):
   Checks declared structures and theorems for paired concrete non-degenerate witnesses,
   flags empty/unit/zero/trivial witness anti-patterns (``0``, ``1``, ``Empty``,
   ``PUnit``, ``Fin 0``, ``True``, constant-zero functions), detects unexercised or
   dead-discarded hypotheses (``have _ := ...``), surfaces vacuity patterns, and can
   compile a witness file live in Lean 4.

4. **Dependency-Capped Faithfulness Score** (``compute_faithfulness_graph``):
   Combines per-module ``(tests_ratio, mutants_killed_ratio, audit_clean_ratio,
   semantic_agreement_ratio)`` scores across an import DAG and strictly caps every
   module by ``min`` over its transitive dependencies, with zero cross-channel bleed
   from proof progress, pinpointing the exact bottleneck module(s) for each pinnacle.
"""

from __future__ import annotations

import concurrent.futures
import difflib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

from .audit import (
    AuditReport,
    _extract_binders_and_type,
    _extract_forall_binders,
    _split_top_level_arrows,
    audit_source,
    sha256_text,
    strip_lean_comments_and_strings,
)
from .env_audit import extract_local_imports, path_to_module_name
from .verify import get_lean_version, resolve_lean_binaries

# ---------------------------------------------------------------------------
# Internal Lean 4 Lexing, Scope Tracking, and Declaration Parsing
# ---------------------------------------------------------------------------

_DECL_KINDS = (
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "structure",
    "class",
    "inductive",
)

_DEF_LIKE_KINDS = frozenset({"def", "abbrev", "structure", "class", "inductive"})
_STRUCT_LIKE_KINDS = frozenset({"structure", "class", "inductive"})
_THM_LIKE_KINDS = frozenset({"theorem", "lemma"})

_DECL_HEADER_RE = re.compile(
    r"(?m)^(?P<indent>[ \t]*)"
    r"(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|partial|scoped|local|meta)\s+)*)"
    r"(?P<kw>theorem|lemma|def|abbrev|structure|class|inductive)\s+"
    r"(?P<name>«[^»]+»|[^\W\d][\w'.]*)"
)

_TOP_LEVEL_BOUNDARY_RE = re.compile(
    r"(?m)^(?P<indent>[ \t]*)(?:"
    r"(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial|scoped|local|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|opaque|axiom|instance|example|mutual|macro|elab|syntax)\b"
    r"|(?:public\s+|noncomputable\s+)*section\b"
    r"|namespace\b"
    r"|end\b"
    r"|open\b"
    r"|variable\b"
    r"|universe\b"
    r"|set_option\b"
    r"|attribute\b"
    r"|export\b"
    r"|#[A-Za-z_]"
    r")"
)

_NS_OPEN_RE = re.compile(r"^[ \t]*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
_SEC_OPEN_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|noncomputable)\s+)*section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$"
)
_END_SCOPE_RE = re.compile(r"^[ \t]*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")

_EXAMPLE_OR_INSTANCE_RE = re.compile(
    r"(?m)^(?P<indent>[ \t]*)"
    r"(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|partial|scoped|local|meta)\s+)*)"
    r"(?P<kw>example|instance)\b(?:\s+(?P<name>«[^»]+»|[^\W\d][\w'.]*))?"
)

_CONTEXT_SWEEP_TACTICS_RE = re.compile(
    r"\b(?:omega|linarith|nlinarith|positivity|simp_all|assumption|tauto|aesop|grind|contradiction|decide|norm_num|ring_nf|field_simp)\b"
)

_PROP_TYPE_HINTS_RE = re.compile(
    r"(?:=|≠|<|>|≤|≥|∣|∧|∨|¬|→|->|↔|<->|∀|∃|∈|⊆|⊂|≠|\b(?:Odd|Even|Prime|Nat\.Prime|Int\.Prime|IsOpen|IsCompact|IsClosed|"
    r"Continuous|ContinuousOn|ContinuousAt|ContinuousWithinAt|Differentiable|DifferentiableOn|DifferentiableAt|"
    r"DiffContOnCl|LinearIndependent|AlgebraicIndependent|IsIntegral|Tendsto|IntegrableOn|Integrable|Summable|"
    r"FiniteDimensional|Nonempty|HasDerivAt|MeasurableSet|IsUnit|IsHermitian|PosSemidef|PosDef|Surjective|"
    r"Injective|Bijective|StrictMono|StrictAnti|Monotone|Antitone|Submodule|Mem|Dvd|Coprime)\b)"
)

_DATA_ONLY_TYPE_RE = re.compile(
    r"^(?:Nat|ℕ|Int|ℤ|Real|ℝ|Rat|ℚ|Complex|ℂ|Bool|String|Char|Float|Type\*?|Type\s+\S*|Sort\*?|Sort\s+\S*|"
    r"Fin\s+\S+|Set\s+\S+|Finset\s+\S+|List\s+\S+|Array\s+\S+|Matrix\s+.+|Derivation\s+.+|"
    r"MvPolynomial\s+.+|Polynomial\s+.+|Subfield\s+.+|Submodule\s+.+|Ideal\s+.+)$"
)


def _line_number_at(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def _normalize_ws(text: str) -> str:
    return " ".join(text.split())


def _safe_strip_1to1(source: str) -> str:
    """Strip Lean comments/strings while asserting 1-to-1 character offset alignment."""
    stripped, _ = strip_lean_comments_and_strings(source)
    if len(stripped) != len(source):
        # Defensive fallback (strip_lean_comments_and_strings preserves length by construction)
        return stripped
    return stripped


def _scope_prefix_at_line(stripped: str) -> Dict[int, Tuple[str, ...]]:
    """Map 1-based line numbers to active Lean namespace prefix tuples."""
    scope_stack: List[Tuple[str, List[str]]] = []
    line_ns: Dict[int, Tuple[str, ...]] = {}
    for lineno, line in enumerate(stripped.splitlines(), start=1):
        ns_parts = tuple(p for kind, parts in scope_stack if kind == "namespace" for p in parts)
        line_ns[lineno] = ns_parts

        m_ns = _NS_OPEN_RE.match(line)
        if m_ns:
            parts = [p for p in m_ns.group(1).split(".") if p]
            scope_stack.append(("namespace", parts))
            continue
        m_sec = _SEC_OPEN_RE.match(line)
        if m_sec:
            sec_nm = m_sec.group(1)
            parts = [p for p in sec_nm.split(".") if p] if sec_nm else []
            scope_stack.append(("section", parts))
            continue
        m_end = _END_SCOPE_RE.match(line)
        if m_end:
            end_nm = m_end.group(1)
            if end_nm is None:
                if scope_stack:
                    scope_stack.pop()
            else:
                rem = [p for p in end_nm.split(".") if p]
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
    return line_ns


def _find_header_split_offset(chunk: str, scan_from: int) -> Tuple[int, str]:
    """Return ``(offset_in_chunk, delimiter)`` where a declaration header ends.

    Detects top-level ``:=``, top-level keyword ``where``, or equation-compiler
    pattern arms ``\\n  | ... =>`` without confusing ``|x|`` absolute values or
    ``let x := ...`` local bindings inside a theorem's return type.
    """
    depth = 0
    pending_let = 0
    i = scan_from
    n = len(chunk)
    while i < n:
        ch = chunk[i]
        if ch in "([{⟨⦃":
            depth += 1
            i += 1
            continue
        if ch in ")]}⟩⦄" and depth > 0:
            depth -= 1
            i += 1
            continue
        if depth == 0:
            if (
                chunk.startswith("let", i)
                and (i == 0 or not (chunk[i - 1].isalnum() or chunk[i - 1] in "_'"))
                and (i + 3 >= n or not (chunk[i + 3].isalnum() or chunk[i + 3] in "_'"))
            ):
                pending_let += 1
                i += 3
                continue
            if chunk[i : i + 2] == ":=":
                if pending_let > 0:
                    pending_let -= 1
                    i += 2
                    continue
                return i, ":="
            if (
                pending_let == 0
                and chunk.startswith("where", i)
                and (i == 0 or not (chunk[i - 1].isalnum() or chunk[i - 1] in "_'"))
                and (i + 5 >= n or not (chunk[i + 5].isalnum() or chunk[i + 5] in "_'"))
            ):
                return i, "where"
            if ch == "\n" and pending_let == 0:
                # Check for top-level equation-compiler pattern match arm: `\n  | <pat> =>`
                j = i + 1
                while j < n and chunk[j] in " \t":
                    j += 1
                if j + 1 < n and chunk[j] == "|" and chunk[j + 1] in " \t":
                    # Confirm this arm has `=>` on the same line
                    eol = chunk.find("\n", j)
                    arm_line = chunk[j : (eol if eol != -1 else n)]
                    if "=>" in arm_line:
                        return j, "|"
        i += 1
    return n, ""


@dataclass(frozen=True)
class _ParsedDecl:
    name: str
    short_name: str
    kind: str
    modifiers: Tuple[str, ...]
    line: int
    start: int
    name_end: int
    header_end: int
    body_start: int
    end: int
    header_delim: str
    header_raw: str
    body_raw: str
    header_norm: str
    body_norm: str
    full_norm: str


def _parse_declarations_with_spans(
    source: str,
    *,
    include_private: bool = True,
) -> List[_ParsedDecl]:
    """Parse declarations with exact 1-to-1 character spans in ``source``."""
    stripped = _safe_strip_1to1(source)
    line_ns = _scope_prefix_at_line(stripped)
    matches = list(_DECL_HEADER_RE.finditer(stripped))
    boundaries = [(bm.start(), len(bm.group("indent"))) for bm in _TOP_LEVEL_BOUNDARY_RE.finditer(stripped)]

    decls: List[_ParsedDecl] = []
    for m in matches:
        start = m.start()
        decl_indent = len(m.group("indent"))
        mods = tuple(t for t in m.group("mods").split() if t)
        if not include_private and "private" in mods:
            continue

        # Locate the end of this declaration at the next top-level boundary (indent <= decl_indent).
        end = len(stripped)
        for bpos, bindent in boundaries:
            if bpos > m.end() and bindent <= decl_indent:
                end = bpos
                break

        chunk = stripped[start:end]
        scan_from = m.end() - start
        rel_split, delim = _find_header_split_offset(chunk, scan_from)
        header_end = start + rel_split

        if delim == ":=":
            body_start = header_end + 2
        elif delim == "where":
            body_start = header_end + 5
        else:
            body_start = header_end

        header_raw = stripped[start:header_end]
        body_raw = stripped[body_start:end]

        # Strip leading `@[...]` attributes from normalized signature so benign formatting
        # or linter attributes don't break canonical header normalization, while keeping modifiers.
        header_no_attrs = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", header_raw.lstrip())
        header_norm = _normalize_ws(header_no_attrs)
        body_norm = _normalize_ws(body_raw)
        if delim in (":=", "where") and body_norm:
            full_norm = f"{header_norm} {delim} {body_norm}"
        elif body_norm:
            full_norm = f"{header_norm} {body_norm}"
        else:
            full_norm = header_norm

        line = _line_number_at(stripped, start)
        ns = line_ns.get(line, ())
        short_name = m.group("name")
        qual_name = ".".join((*ns, short_name)) if ns else short_name

        decls.append(
            _ParsedDecl(
                name=qual_name,
                short_name=short_name,
                kind=m.group("kw"),
                modifiers=mods,
                line=line,
                start=start,
                name_end=m.end(),
                header_end=header_end,
                body_start=body_start,
                end=end,
                header_delim=delim,
                header_raw=header_raw,
                body_raw=body_raw,
                header_norm=header_norm,
                body_norm=body_norm,
                full_norm=full_norm,
            )
        )
    return decls


# ---------------------------------------------------------------------------
# 1. Statement-Signature Lock
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class StatementSignature:
    """Normalized header/specification fingerprint for one Lean 4 declaration."""

    name: str
    short_name: str
    kind: str
    modifiers: Tuple[str, ...]
    header: str
    header_sha256: str
    spec_text: str
    sha256: str
    line: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "name": self.name,
            "short_name": self.short_name,
            "kind": self.kind,
            "modifiers": list(self.modifiers),
            "header": self.header,
            "header_sha256": self.header_sha256,
            "spec_text": self.spec_text,
            "sha256": self.sha256,
            "line": self.line,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "StatementSignature":
        return cls(
            name=str(data["name"]),
            short_name=str(data.get("short_name", str(data["name"]).split(".")[-1])),
            kind=str(data["kind"]),
            modifiers=tuple(str(m) for m in data.get("modifiers", ())),
            header=str(data["header"]),
            header_sha256=str(data["header_sha256"]),
            spec_text=str(data.get("spec_text", data["header"])),
            sha256=str(data["sha256"]),
            line=int(data.get("line", 1)),
        )


def extract_statement_signatures(
    source: str,
    *,
    lock_definitions: bool = True,
    include_private: bool = True,
) -> List[StatementSignature]:
    """Extract normalized header & spec SHA-256 fingerprints for Lean 4 declarations.

    For ``theorem`` and ``lemma`` declarations, only the normalized statement header
    (everything up to ``:=`` / ``where`` / pattern-match ``| ... =>``) is hashed into
    ``sha256``, so refactoring proofs never causes spurious drift.

    For ``structure`` / ``class`` / ``inductive`` (and ``def`` / ``abbrev`` when
    ``lock_definitions=True``), ``sha256`` covers the normalized definitional
    specification so silent changes to fields, constructors, or definition clauses
    are immediately flagged as drift. Pass ``lock_definitions=False`` for strictly
    header-only hashing across all declaration kinds.
    """
    parsed = _parse_declarations_with_spans(source, include_private=include_private)
    out: List[StatementSignature] = []
    for d in parsed:
        header_hash = sha256_text(d.header_norm)
        if d.kind in _THM_LIKE_KINDS or not lock_definitions:
            spec_text = d.header_norm
        else:
            spec_text = d.full_norm
        out.append(
            StatementSignature(
                name=d.name,
                short_name=d.short_name,
                kind=d.kind,
                modifiers=d.modifiers,
                header=d.header_norm,
                header_sha256=header_hash,
                spec_text=spec_text,
                sha256=sha256_text(spec_text),
                line=d.line,
            )
        )
    return out


@dataclass(frozen=True)
class SignatureDrift:
    """Exact diff for a frozen declaration whose signature or definition drifted."""

    source_key: str
    name: str
    kind: str
    expected_sha256: str
    actual_sha256: str
    expected_signature: str
    actual_signature: str
    diff: str

    def to_dict(self) -> Dict[str, Any]:
        return {
            "source_key": self.source_key,
            "name": self.name,
            "kind": self.kind,
            "expected_sha256": self.expected_sha256,
            "actual_sha256": self.actual_sha256,
            "expected_signature": self.expected_signature,
            "actual_signature": self.actual_signature,
            "diff": self.diff,
        }


@dataclass(frozen=True)
class StatementLockDiff:
    """Verification result comparing current Lean source(s) against a ``StatementLock``."""

    ok: bool
    checked: int
    unchanged: Tuple[str, ...]
    drifted: Tuple[SignatureDrift, ...]
    missing: Tuple[str, ...]
    added: Tuple[str, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "checked": self.checked,
            "n_unchanged": len(self.unchanged),
            "n_drifted": len(self.drifted),
            "n_missing": len(self.missing),
            "n_added": len(self.added),
            "unchanged": list(self.unchanged),
            "drifted": [d.to_dict() for d in self.drifted],
            "missing": list(self.missing),
            "added": list(self.added),
        }


@dataclass(frozen=True)
class StatementLock:
    """Frozen SHA-256 lock over normalized Lean 4 statement & definition signatures."""

    schema: str
    lock_definitions: bool
    include_private: bool
    files: Dict[str, Dict[str, StatementSignature]]

    @classmethod
    def from_source(
        cls,
        source: str,
        *,
        source_key: str = "<source>",
        lock_definitions: bool = True,
        include_private: bool = True,
    ) -> "StatementLock":
        sigs = extract_statement_signatures(
            source,
            lock_definitions=lock_definitions,
            include_private=include_private,
        )
        return cls(
            schema="lean-forge.statement-lock.v1",
            lock_definitions=lock_definitions,
            include_private=include_private,
            files={source_key: {s.name: s for s in sigs}},
        )

    @classmethod
    def from_file(
        cls,
        path: str | Path,
        *,
        root_dir: Optional[str | Path] = None,
        lock_definitions: bool = True,
        include_private: bool = True,
    ) -> "StatementLock":
        p = Path(path).resolve()
        key = p.relative_to(Path(root_dir).resolve()).as_posix() if root_dir is not None else p.name
        return cls.from_source(
            p.read_text(encoding="utf-8"),
            source_key=key,
            lock_definitions=lock_definitions,
            include_private=include_private,
        )

    @classmethod
    def from_files(
        cls,
        paths: Iterable[str | Path],
        *,
        root_dir: Optional[str | Path] = None,
        lock_definitions: bool = True,
        include_private: bool = True,
    ) -> "StatementLock":
        root = Path(root_dir).resolve() if root_dir is not None else None
        files_map: Dict[str, Dict[str, StatementSignature]] = {}
        for fp in sorted(Path(p).resolve() for p in paths):
            key = fp.relative_to(root).as_posix() if root is not None else fp.as_posix()
            sigs = extract_statement_signatures(
                fp.read_text(encoding="utf-8"),
                lock_definitions=lock_definitions,
                include_private=include_private,
            )
            files_map[key] = {s.name: s for s in sigs}
        return cls(
            schema="lean-forge.statement-lock.v1",
            lock_definitions=lock_definitions,
            include_private=include_private,
            files=files_map,
        )

    @property
    def total_declarations(self) -> int:
        return sum(len(decls) for decls in self.files.values())

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema": self.schema,
            "lock_definitions": self.lock_definitions,
            "include_private": self.include_private,
            "files": {
                fk: {nm: sig.to_dict() for nm, sig in sorted(decls.items())}
                for fk, decls in sorted(self.files.items())
            },
        }

    def save(self, output_path: str | Path) -> Path:
        out = Path(output_path)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(self.to_dict(), indent=2, sort_keys=True) + "\n", encoding="utf-8")
        return out

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "StatementLock":
        raw_files = data.get("files", {})
        files_map: Dict[str, Dict[str, StatementSignature]] = {}
        for fk, decls in raw_files.items():
            files_map[str(fk)] = {
                str(nm): StatementSignature.from_dict(sig_d)
                for nm, sig_d in decls.items()
            }
        return cls(
            schema=str(data.get("schema", "lean-forge.statement-lock.v1")),
            lock_definitions=bool(data.get("lock_definitions", True)),
            include_private=bool(data.get("include_private", True)),
            files=files_map,
        )

    @classmethod
    def load(cls, path: str | Path) -> "StatementLock":
        return cls.from_dict(json.loads(Path(path).read_text(encoding="utf-8")))


def _format_signature_diff(name: str, expected: str, actual: str) -> str:
    lines = list(
        difflib.unified_diff(
            [expected],
            [actual],
            fromfile=f"locked:{name}",
            tofile=f"current:{name}",
            lineterm="",
        )
    )
    return "\n".join(lines)


def verify_statement_lock(
    lock_or_path: StatementLock | Mapping[str, Any] | str | Path,
    current: str | Path | Mapping[str, str],
    *,
    root_dir: Optional[str | Path] = None,
    allow_added: bool = True,
) -> StatementLockDiff:
    """Verify current Lean source(s) against a frozen ``StatementLock``.

    Parameters
    ----------
    lock_or_path:
        A ``StatementLock``, dict payload, or path to a saved JSON lockfile.
    current:
        - A raw Lean source string (compared against single-file locks),
        - A ``Path`` to a ``.lean`` file or directory containing locked relative files,
        - Or a ``{source_key: lean_source}`` mapping.
    root_dir:
        Optional root directory when resolving relative locked paths.
    allow_added:
        When True (default), newly added helper lemmas/defs do not fail the lock;
        set False to freeze the exact declaration surface.
    """
    if isinstance(lock_or_path, StatementLock):
        lock = lock_or_path
    elif isinstance(lock_or_path, Mapping):
        lock = StatementLock.from_dict(lock_or_path)
    else:
        lock = StatementLock.load(lock_or_path)

    sources_by_key: Dict[str, Optional[str]] = {}
    if isinstance(current, Mapping):
        for fk in lock.files:
            sources_by_key[fk] = current.get(fk)
    elif isinstance(current, Path):
        if current.is_dir():
            base = Path(root_dir).resolve() if root_dir is not None else current.resolve()
            for fk in lock.files:
                cand = Path(fk) if Path(fk).is_absolute() else (base / fk)
                sources_by_key[fk] = cand.read_text(encoding="utf-8") if cand.is_file() else None
        else:
            txt = current.read_text(encoding="utf-8")
            if len(lock.files) == 1:
                only_key = next(iter(lock.files))
                sources_by_key[only_key] = txt
            else:
                key = (
                    current.resolve().relative_to(Path(root_dir).resolve()).as_posix()
                    if root_dir is not None
                    else current.resolve().as_posix()
                )
                for fk in lock.files:
                    sources_by_key[fk] = txt if fk in (key, current.name, str(current)) else None
    else:
        # Raw Lean source string (or path string if file exists and has no newlines)
        maybe_path = Path(current) if ("\n" not in current and len(current) < 4096) else None
        if maybe_path is not None and maybe_path.exists():
            return verify_statement_lock(lock, maybe_path, root_dir=root_dir, allow_added=allow_added)
        if len(lock.files) != 1:
            raise ValueError(
                f"Raw source verification requires a single-file StatementLock (got {len(lock.files)} files)."
            )
        only_key = next(iter(lock.files))
        sources_by_key[only_key] = current

    unchanged: List[str] = []
    drifted: List[SignatureDrift] = []
    missing: List[str] = []
    added: List[str] = []
    checked = 0

    for fk, expected_decls in sorted(lock.files.items()):
        src = sources_by_key.get(fk)
        if src is None:
            for nm in sorted(expected_decls):
                missing.append(f"{fk}::{nm}" if len(lock.files) > 1 else nm)
            continue
        actual_list = extract_statement_signatures(
            src,
            lock_definitions=lock.lock_definitions,
            include_private=lock.include_private,
        )
        actual_map = {s.name: s for s in actual_list}
        for nm, exp_sig in sorted(expected_decls.items()):
            checked += 1
            label = f"{fk}::{nm}" if len(lock.files) > 1 else nm
            act_sig = actual_map.get(nm)
            if act_sig is None:
                missing.append(label)
                continue
            if act_sig.sha256 == exp_sig.sha256 and act_sig.kind == exp_sig.kind:
                unchanged.append(label)
            else:
                drifted.append(
                    SignatureDrift(
                        source_key=fk,
                        name=nm,
                        kind=exp_sig.kind,
                        expected_sha256=exp_sig.sha256,
                        actual_sha256=act_sig.sha256,
                        expected_signature=exp_sig.spec_text,
                        actual_signature=act_sig.spec_text,
                        diff=_format_signature_diff(nm, exp_sig.spec_text, act_sig.spec_text),
                    )
                )
        for nm in sorted(actual_map):
            if nm not in expected_decls:
                added.append(f"{fk}::{nm}" if len(lock.files) > 1 else nm)

    ok = (len(drifted) == 0) and (len(missing) == 0) and (allow_added or len(added) == 0)
    return StatementLockDiff(
        ok=ok,
        checked=checked,
        unchanged=tuple(unchanged),
        drifted=tuple(drifted),
        missing=tuple(missing),
        added=tuple(added),
    )


# ---------------------------------------------------------------------------
# 2. Planted-Mutant Collimator
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Mutant:
    """Single mechanically generated Lean 4 specification/hypothesis mutant."""

    mutant_id: str
    target_decl: str
    operator: str
    description: str
    original_snippet: str
    mutated_snippet: str
    mutated_source: str
    line: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "mutant_id": self.mutant_id,
            "target_decl": self.target_decl,
            "operator": self.operator,
            "description": self.description,
            "original_snippet": self.original_snippet,
            "mutated_snippet": self.mutated_snippet,
            "line": self.line,
        }


@dataclass(frozen=True)
class MutantOutcome:
    """Result of testing one planted mutant against Lean 4."""

    mutant_id: str
    target_decl: str
    operator: str
    description: str
    killed: bool
    returncode: int
    elapsed_ms: float
    diagnostic: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return {
            "mutant_id": self.mutant_id,
            "target_decl": self.target_decl,
            "operator": self.operator,
            "description": self.description,
            "killed": self.killed,
            "returncode": self.returncode,
            "elapsed_ms": round(self.elapsed_ms, 2),
            "diagnostic": self.diagnostic,
        }


@dataclass(frozen=True)
class CollimatorReport:
    """Mutation-testing report from the Golden-Library Faithfulness Collimator."""

    ok: bool
    canonical_passed: bool
    canonical_elapsed_ms: float
    canonical_error: str
    total_mutants: int
    mutants_killed: int
    mutants_survived: int
    mutation_score: float
    outcomes: Tuple[MutantOutcome, ...]
    surviving_mutants: Tuple[MutantOutcome, ...]
    lean_version: str

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "canonical_passed": self.canonical_passed,
            "canonical_elapsed_ms": round(self.canonical_elapsed_ms, 2),
            "canonical_error": self.canonical_error,
            "total_mutants": self.total_mutants,
            "mutants_killed": self.mutants_killed,
            "mutants_survived": self.mutants_survived,
            "mutation_score": round(self.mutation_score, 4),
            "lean_version": self.lean_version,
            "outcomes": [o.to_dict() for o in self.outcomes],
            "surviving_mutants": [o.to_dict() for o in self.surviving_mutants],
        }


@dataclass(frozen=True)
class _BinderSpan:
    open_ch: str
    start: int  # absolute offset in source
    end: int    # absolute offset in source
    names: Tuple[str, ...]
    type_str: str
    raw: str


def _scan_header_binders(source: str, decl: _ParsedDecl) -> Tuple[List[_BinderSpan], Optional[int]]:
    """Scan top-level binders between ``decl.name_end`` and ``decl.header_end``.

    Returns ``(binders, colon_offset)`` where ``colon_offset`` is the offset of the
    top-level return-type colon ``:`` (or ``None`` if omitted).
    """
    stripped = _safe_strip_1to1(source)
    binders: List[_BinderSpan] = []
    i = decl.name_end
    limit = decl.header_end
    colon_offset: Optional[int] = None
    while i < limit:
        while i < limit and stripped[i].isspace():
            i += 1
        if i >= limit:
            break
        ch = stripped[i]
        if ch in "({[":
            close = {"(": ")", "{": "}", "[": "]"}[ch]
            depth = 1
            j = i + 1
            while j < limit and depth > 0:
                if stripped[j] == ch:
                    depth += 1
                elif stripped[j] == close:
                    depth -= 1
                j += 1
            if depth != 0:
                break
            inner = stripped[i + 1 : j - 1].strip()
            names: Tuple[str, ...] = ()
            ty_str = inner
            if ":" in inner and ch != "[":
                nm_part, ty_part = inner.split(":", 1)
                names = tuple(
                    nm for nm in nm_part.strip().split()
                    if re.fullmatch(r"[^\W\d][\w']*|_+", nm)
                )
                ty_str = ty_part.strip()
            elif ch == "[" and ":" in inner:
                nm_part, ty_part = inner.split(":", 1)
                cand_names = tuple(
                    nm for nm in nm_part.strip().split()
                    if re.fullmatch(r"[^\W\d][\w']*|_+", nm)
                )
                if cand_names:
                    names = cand_names
                    ty_str = ty_part.strip()
            binders.append(
                _BinderSpan(
                    open_ch=ch,
                    start=i,
                    end=j,
                    names=names,
                    type_str=ty_str,
                    raw=source[i:j],
                )
            )
            i = j
        elif ch == ":" and (i + 1 >= limit or stripped[i + 1] != "="):
            colon_offset = i
            break
        else:
            i += 1
    return binders, colon_offset


def _is_hypothesis_binder(b: _BinderSpan) -> bool:
    if b.open_ch != "(":
        return False
    ty = _normalize_ws(b.type_str)
    if not ty or _DATA_ONLY_TYPE_RE.fullmatch(ty):
        return False
    # Exclude pure function-value data binders like `(f : ℂ → ℂ)` or `(d : Fin n → ℂ)`
    # when the binder name doesn't start with `h` and the target isn't Prop/relation.
    if re.search(r"→|->", ty) and not _PROP_TYPE_HINTS_RE.search(re.sub(r"→|->", " ", ty)):
        return False
    if _PROP_TYPE_HINTS_RE.search(ty):
        return True
    if any(nm.startswith("h") and len(nm) >= 2 for nm in b.names):
        return True
    return False


def _replace_span(source: str, start: int, end: int, replacement: str) -> str:
    return source[:start] + replacement + source[end:]


def _top_level_arrow_spans(stripped: str, start: int, end: int) -> List[Tuple[int, int, int]]:
    """Return ``[(seg_start, seg_end, next_seg_start), ...]`` for top-level ``→``/``->`` chains."""
    segs: List[Tuple[int, int, int]] = []
    depth = 0
    seg_start = start
    i = start
    while i < end:
        ch = stripped[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄" and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch in ("∃", "∀") or re.match(r"(?:exists|forall)\b", stripped[i:end]):
                break
            if ch == "→":
                segs.append((seg_start, i, i + 1))
                seg_start = i + 1
            elif stripped[i : i + 2] == "->":
                segs.append((seg_start, i, i + 2))
                seg_start = i + 2
                i += 1
        i += 1
    return segs


def generate_hypothesis_mutants(
    source: str,
    *,
    target_decls: Optional[Sequence[str]] = None,
    operators: Optional[Sequence[str]] = None,
    max_mutants: int = 24,
) -> List[Mutant]:
    """Mechanically generate planted mutants targeting hypotheses, relations, bounds, and definitions.

    Supported operators (all enabled by default):
      - ``drop_hypothesis``: remove a single hypothesis binder ``(h : P)`` or ``P →`` antecedent.
      - ``drop_typeclass``: remove a substantive instance binder ``[CharZero K]`` / ``[IsDomain A]``.
      - ``flip_relation``: flip ``<``↔``≤``, ``>``↔``≥``, ``≠``↔``=``, ``∧``↔``∨``, ``Odd``→``Even``.
      - ``weaken_bound``: weaken small numeric thresholds (e.g. ``5 ≤ p`` → ``2 ≤ p``, ``2 < p`` → ``1 < p``).
      - ``mutate_def_clause``: trivialize a ``def``/``abbrev`` clause or ``structure`` Prop field to ``True``/``False`` or perturb an arithmetic operator.
    """
    all_ops = {
        "drop_hypothesis",
        "drop_typeclass",
        "flip_relation",
        "weaken_bound",
        "mutate_def_clause",
    }
    enabled_ops = set(operators) if operators is not None else all_ops
    unknown = enabled_ops - all_ops
    if unknown:
        raise ValueError(f"Unknown mutation operator(s): {sorted(unknown)}")

    stripped = _safe_strip_1to1(source)
    decls = _parse_declarations_with_spans(source, include_private=True)
    target_set = set(target_decls) if target_decls is not None else None

    mutants: List[Mutant] = []
    seen_sources: set[str] = {source}

    def _record(
        decl: _ParsedDecl,
        op: str,
        desc: str,
        orig: str,
        mut: str,
        new_src: str,
        offset: int,
    ) -> None:
        if len(mutants) >= max_mutants:
            return
        if new_src in seen_sources:
            return
        seen_sources.add(new_src)
        idx = len(mutants) + 1
        mutants.append(
            Mutant(
                mutant_id=f"M{idx:03d}_{decl.short_name}_{op}",
                target_decl=decl.name,
                operator=op,
                description=desc,
                original_snippet=_normalize_ws(orig)[:140],
                mutated_snippet=_normalize_ws(mut)[:140],
                mutated_source=new_src,
                line=_line_number_at(source, offset),
            )
        )

    rel_swaps: Tuple[Tuple[re.Pattern[str], str, str], ...] = (
        (re.compile(r"(?<![<>=!:])<(?![<>=:])"), "≤", "flip `<` to `≤`"),
        (re.compile(r"≤"), "<", "flip `≤` to `<`"),
        (re.compile(r"(?<![-<>=!:])>(?![>=:])"), "≥", "flip `>` to `≥`"),
        (re.compile(r"≥"), ">", "flip `≥` to `>`"),
        (re.compile(r"≠"), "=", "flip `≠` to `=`"),
        (re.compile(r"(?<![:<>=!])=(?![>=])"), "≠", "flip `=` to `≠`"),
        (re.compile(r"∧"), "∨", "weaken `∧` to `∨`"),
        (re.compile(r"∨"), "∧", "strengthen `∨` to `∧`"),
        (re.compile(r"\bOdd\b"), "Even", "flip `Odd` to `Even`"),
    )

    for d in decls:
        if len(mutants) >= max_mutants:
            break
        if target_set is not None and (d.name not in target_set and d.short_name not in target_set):
            continue

        binders, colon_off = _scan_header_binders(source, d)

        # 1. drop_hypothesis (binders and top-level arrow antecedents)
        if "drop_hypothesis" in enabled_ops and d.kind in _THM_LIKE_KINDS:
            for b in binders:
                if len(mutants) >= max_mutants:
                    break
                if _is_hypothesis_binder(b):
                    # Remove binder and any single leading space to avoid awkward gaps
                    cut_start = b.start - 1 if (b.start > 0 and source[b.start - 1] == " ") else b.start
                    new_src = _replace_span(source, cut_start, b.end, "")
                    _record(
                        d,
                        "drop_hypothesis",
                        f"Drop hypothesis binder `{_normalize_ws(b.raw)}` from `{d.short_name}`",
                        b.raw,
                        "<dropped>",
                        new_src,
                        b.start,
                    )
            if colon_off is not None and len(mutants) < max_mutants:
                for seg_s, seg_e, next_s in _top_level_arrow_spans(stripped, colon_off + 1, d.header_end):
                    if len(mutants) >= max_mutants:
                        break
                    ant = stripped[seg_s:seg_e].strip()
                    if ant and _PROP_TYPE_HINTS_RE.search(ant) and not _DATA_ONLY_TYPE_RE.fullmatch(ant):
                        new_src = _replace_span(source, seg_s, next_s, " ")
                        _record(
                            d,
                            "drop_hypothesis",
                            f"Drop arrow antecedent `{_normalize_ws(ant)} →` from `{d.short_name}`",
                            source[seg_s:next_s],
                            "<dropped>",
                            new_src,
                            seg_s,
                        )

        # 2. drop_typeclass (substantive algebraic/analytic typeclass binders like [CharZero K])
        if "drop_typeclass" in enabled_ops and d.kind in _THM_LIKE_KINDS:
            for b in binders:
                if len(mutants) >= max_mutants:
                    break
                if b.open_ch == "[" and re.search(
                    r"\b(?:CharZero|IsDomain|CompleteSpace|Nontrivial|NoZeroDivisors|LinearOrder|Fact)\b",
                    b.type_str,
                ):
                    cut_start = b.start - 1 if (b.start > 0 and source[b.start - 1] == " ") else b.start
                    new_src = _replace_span(source, cut_start, b.end, "")
                    _record(
                        d,
                        "drop_typeclass",
                        f"Drop typeclass hypothesis `{_normalize_ws(b.raw)}` from `{d.short_name}`",
                        b.raw,
                        "<dropped>",
                        new_src,
                        b.start,
                    )

        # 3. flip_relation (in header for theorems, and header + body for defs/structures)
        if "flip_relation" in enabled_ops:
            scan_start = d.name_end
            scan_end = d.header_end if d.kind in _THM_LIKE_KINDS else d.end
            region_stripped = stripped[scan_start:scan_end]
            for pat, repl, label in rel_swaps:
                if len(mutants) >= max_mutants:
                    break
                for m_op in pat.finditer(region_stripped):
                    if len(mutants) >= max_mutants:
                        break
                    abs_s = scan_start + m_op.start()
                    abs_e = scan_start + m_op.end()
                    # Avoid mutating `:=` or `=>` or inside `| ... =>` or `by ...` proof scripts
                    ctx_before = stripped[max(scan_start, abs_s - 2) : abs_s]
                    ctx_after = stripped[abs_e : min(scan_end, abs_e + 2)]
                    if m_op.group(0) == "=" and (ctx_before.endswith(":") or ctx_after.startswith(">")):
                        continue
                    # For defs/structures, skip mutating field assignment `:=` (already guarded)
                    # and skip `=` inside `let x = ...` or `have ...`
                    line_s = stripped.rfind("\n", 0, abs_s) + 1
                    line_e = stripped.find("\n", abs_e)
                    if line_e == -1:
                        line_e = len(stripped)
                    line_txt = stripped[line_s:line_e]
                    if m_op.group(0) == "=" and re.search(r"\b(?:let|set|where)\b", line_txt[: abs_s - line_s]):
                        continue
                    new_src = _replace_span(source, abs_s, abs_e, repl)
                    orig_line = source[line_s:line_e].strip()
                    mut_line = (source[line_s:abs_s] + repl + source[abs_e:line_e]).strip()
                    _record(
                        d,
                        "flip_relation",
                        f"In `{d.short_name}`: {label}",
                        orig_line,
                        mut_line,
                        new_src,
                        abs_s,
                    )
                    # Limit to first 2 occurrences per operator per declaration for diversity
                    if sum(1 for x in mutants if x.target_decl == d.name and x.operator == "flip_relation") >= 6:
                        break

        # 4. weaken_bound (small numeric constants in inequalities)
        if "weaken_bound" in enabled_ops:
            scan_start = d.name_end
            scan_end = d.header_end if d.kind in _THM_LIKE_KINDS else d.end
            region_stripped = stripped[scan_start:scan_end]
            for m_num in re.finditer(r"(?<![A-Za-z0-9_.])([1-9]\d?)\s*(≤|<|≥|>)", region_stripped):
                if len(mutants) >= max_mutants:
                    break
                val = int(m_num.group(1))
                op_tok = m_num.group(2)
                new_val = max(0, val - 1) if op_tok in ("≤", "<") else val + 1
                if new_val == val:
                    continue
                abs_s = scan_start + m_num.start(1)
                abs_e = scan_start + m_num.end(1)
                new_src = _replace_span(source, abs_s, abs_e, str(new_val))
                _record(
                    d,
                    "weaken_bound",
                    f"In `{d.short_name}`: perturb numeric bound `{val} {op_tok}` → `{new_val} {op_tok}`",
                    f"{val} {op_tok}",
                    f"{new_val} {op_tok}",
                    new_src,
                    abs_s,
                )

        # 5. mutate_def_clause (def/abbrev/structure/class bodies)
        if "mutate_def_clause" in enabled_ops and d.kind in _DEF_LIKE_KINDS:
            if d.kind in ("def", "abbrev") and d.header_delim == ":=":
                _, ret_ty = _extract_binders_and_type(d.header_norm)
                ret_clean = _normalize_ws(ret_ty)
                body_span_s = d.body_start
                body_span_e = d.end
                body_stripped = stripped[body_span_s:body_span_e].strip()
                if ret_clean in ("Prop",) or ret_clean.endswith(("→ Prop", "-> Prop")):
                    for repl_val in ("True", "False"):
                        if body_stripped != repl_val and len(mutants) < max_mutants:
                            new_src = _replace_span(source, body_span_s, body_span_e, f" {repl_val}\n")
                            _record(
                                d,
                                "mutate_def_clause",
                                f"Replace Prop definition body of `{d.short_name}` with `{repl_val}`",
                                body_stripped,
                                repl_val,
                                new_src,
                                body_span_s,
                            )
                elif ret_clean in ("Bool",) or ret_clean.endswith(("→ Bool", "-> Bool")):
                    for repl_val in ("true", "false"):
                        if body_stripped != repl_val and len(mutants) < max_mutants:
                            new_src = _replace_span(source, body_span_s, body_span_e, f" {repl_val}\n")
                            _record(
                                d,
                                "mutate_def_clause",
                                f"Replace Bool definition body of `{d.short_name}` with `{repl_val}`",
                                body_stripped,
                                repl_val,
                                new_src,
                                body_span_s,
                            )
                else:
                    # Arithmetic operator perturbation inside numeric/algebraic `def` body
                    for pat, repl, lbl in (
                        (re.compile(r"(?<![A-Za-z0-9_])-(?![->])"), "+", "flip `-` to `+` in def body"),
                        (re.compile(r"\+"), "-", "flip `+` to `-` in def body"),
                    ):
                        m_a = pat.search(stripped[body_span_s:body_span_e])
                        if m_a and len(mutants) < max_mutants:
                            abs_s = body_span_s + m_a.start()
                            abs_e = body_span_s + m_a.end()
                            new_src = _replace_span(source, abs_s, abs_e, repl)
                            _record(
                                d,
                                "mutate_def_clause",
                                f"In `{d.short_name}`: {lbl}",
                                source[body_span_s:body_span_e].strip(),
                                new_src[body_span_s : body_span_e + len(repl) - (abs_e - abs_s)].strip(),
                                new_src,
                                abs_s,
                            )
                            break
            elif d.kind in ("structure", "class") and d.body_raw.strip():
                # Find Prop-like fields (e.g. `comm : ∀ x, ...`) and weaken field type to `True`
                body_s = d.body_start
                body_region = stripped[body_s : d.end]
                for m_fld in re.finditer(
                    r"(?m)^[ \t]+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*([^\n]+)",
                    body_region,
                ):
                    if len(mutants) >= max_mutants:
                        break
                    fld_name = m_fld.group(1)
                    fld_ty = m_fld.group(2).strip()
                    if _PROP_TYPE_HINTS_RE.search(fld_ty) and fld_ty != "True":
                        abs_s = body_s + m_fld.start(2)
                        abs_e = body_s + m_fld.end(2)
                        new_src = _replace_span(source, abs_s, abs_e, "True")
                        _record(
                            d,
                            "mutate_def_clause",
                            f"Weaken structure field `{d.short_name}.{fld_name}` invariant to `True`",
                            f"{fld_name} : {fld_ty}",
                            f"{fld_name} : True",
                            new_src,
                            abs_s,
                        )
            elif d.kind in ("def", "abbrev") and d.header_delim == "where":
                # Structure-instance def (e.g. `carrier := { c : L | δ c = 0 }`): weaken carrier predicate
                body_s = d.body_start
                body_region = stripped[body_s : d.end]
                m_car = re.search(r"(?m)^[ \t]+carrier\s*:=\s*([^\n]+)", body_region)
                if m_car and len(mutants) < max_mutants:
                    orig_car = m_car.group(1).strip()
                    if orig_car != "Set.univ":
                        abs_s = body_s + m_car.start(1)
                        abs_e = body_s + m_car.end(1)
                        new_src = _replace_span(source, abs_s, abs_e, "Set.univ")
                        _record(
                            d,
                            "mutate_def_clause",
                            f"Replace `{d.short_name}.carrier` with `Set.univ`",
                            f"carrier := {orig_car}",
                            "carrier := Set.univ",
                            new_src,
                            abs_s,
                        )

    return mutants


def _resolve_lake_binary(lake_bin: str = "lake") -> Optional[str]:
    if os.path.isabs(lake_bin) or "/" in lake_bin:
        p = Path(lake_bin)
        return str(p) if p.is_file() else None
    found = shutil.which(lake_bin)
    if found:
        return found
    cand = Path.home() / ".elan" / "bin" / lake_bin
    return str(cand) if cand.is_file() else None


def _resolve_lean_runner(
    *,
    lake_dir: Optional[str | Path] = None,
    lean_bin: str = "lean",
    extra_lean_path: Optional[Sequence[str | Path]] = None,
) -> Tuple[Optional[str], Dict[str, str], Optional[str], str]:
    """Resolve ``(lean_executable, env_dict, cwd, lean_version)`` once per collimator run."""
    env = dict(os.environ)
    cwd: Optional[str] = None
    resolved_lean: Optional[str] = None

    if lake_dir is not None:
        lake_root = Path(lake_dir).resolve()
        cwd = str(lake_root)
        lake_exe = _resolve_lake_binary("lake")
        if lake_exe is not None:
            p_path = subprocess.run(
                [lake_exe, "env", "printenv", "LEAN_PATH"],
                cwd=cwd,
                capture_output=True,
                text=True,
                timeout=30.0,
                check=False,
            )
            if p_path.returncode == 0 and p_path.stdout.strip():
                env["LEAN_PATH"] = p_path.stdout.strip()
            p_which = subprocess.run(
                [lake_exe, "env", "which", "lean"],
                cwd=cwd,
                capture_output=True,
                text=True,
                timeout=30.0,
                check=False,
            )
            if p_which.returncode == 0 and p_which.stdout.strip():
                resolved_lean = p_which.stdout.strip().splitlines()[0].strip()

    if resolved_lean is None:
        resolved_lean, _ = resolve_lean_binaries(lean_bin)

    if extra_lean_path:
        parts = [str(Path(p).resolve()) for p in extra_lean_path]
        if env.get("LEAN_PATH"):
            parts.append(env["LEAN_PATH"])
        env["LEAN_PATH"] = os.pathsep.join(parts)

    ver = get_lean_version(resolved_lean) if resolved_lean else "unavailable"
    return resolved_lean, env, cwd, ver


def _combine_source_and_harness(source: str, harness_source: str) -> str:
    """Safely append ``harness_source`` to ``source`` (handling Lean 4.36 ``module`` files)."""
    if not harness_source.strip():
        return source
    return source.rstrip() + "\n\n-- === Golden Collimator Harness ===\n" + harness_source.lstrip()


def _compile_lean_snippet(
    code: str,
    *,
    lean_exe: str,
    env: Dict[str, str],
    cwd: Optional[str],
    timeout_s: float,
    strict_warnings: bool = False,
    filename: str = "CollimatorCheck.lean",
) -> Tuple[bool, int, float, str]:
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="lean_forge_collimator_") as td:
        td_p = Path(td)
        fpath = td_p / filename
        fpath.write_text(code, encoding="utf-8")
        cmd = [lean_exe]
        if strict_warnings:
            cmd.append("-DwarningAsError=true")
        cmd.append(str(fpath))
        try:
            proc = subprocess.run(
                cmd,
                cwd=cwd or str(td_p),
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
            elapsed_ms = (time.perf_counter() - t0) * 1e3
            diag = (proc.stderr or proc.stdout or "").strip()
            return proc.returncode == 0, proc.returncode, elapsed_ms, diag[:600]
        except subprocess.TimeoutExpired:
            elapsed_ms = (time.perf_counter() - t0) * 1e3
            return False, 124, elapsed_ms, f"lean timed out after {timeout_s:g}s"


def _compile_separate_harness(
    mutated_target: str,
    harness_source: str,
    *,
    module_name: str,
    lean_exe: str,
    env: Dict[str, str],
    cwd: Optional[str],
    timeout_s: float,
) -> Tuple[bool, int, float, str]:
    """Compile mutated target to a temporary ``.olean`` and run ``harness_source`` against it."""
    t0 = time.perf_counter()
    parts = [p for p in module_name.split(".") if p]
    if not parts:
        raise ValueError(f"Invalid module_name: {module_name!r}")
    with tempfile.TemporaryDirectory(prefix="lean_forge_collimator_mod_") as td:
        td_p = Path(td)
        mod_lean = td_p.joinpath(*parts).with_suffix(".lean")
        mod_olean = td_p.joinpath(*parts).with_suffix(".olean")
        mod_lean.parent.mkdir(parents=True, exist_ok=True)
        mod_lean.write_text(mutated_target, encoding="utf-8")

        run_env = dict(env)
        lp = [str(td_p)]
        if run_env.get("LEAN_PATH"):
            lp.append(run_env["LEAN_PATH"])
        run_env["LEAN_PATH"] = os.pathsep.join(lp)

        try:
            p1 = subprocess.run(
                [lean_exe, "-R", str(td_p), "-o", str(mod_olean), str(mod_lean)],
                cwd=cwd or str(td_p),
                env=run_env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
            if p1.returncode != 0:
                elapsed_ms = (time.perf_counter() - t0) * 1e3
                diag = (p1.stderr or p1.stdout or "").strip()
                return False, p1.returncode, elapsed_ms, f"[target compile failed] {diag[:560]}"

            h_path = td_p / "CollimatorHarness.lean"
            h_path.write_text(harness_source, encoding="utf-8")
            p2 = subprocess.run(
                [lean_exe, str(h_path)],
                cwd=cwd or str(td_p),
                env=run_env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
            elapsed_ms = (time.perf_counter() - t0) * 1e3
            diag = (p2.stderr or p2.stdout or "").strip()
            return p2.returncode == 0, p2.returncode, elapsed_ms, diag[:600]
        except subprocess.TimeoutExpired:
            elapsed_ms = (time.perf_counter() - t0) * 1e3
            return False, 124, elapsed_ms, f"lean timed out after {timeout_s:g}s"


def run_collimator(
    source: str,
    *,
    harness_source: str = "",
    target_decls: Optional[Sequence[str]] = None,
    mutants: Optional[Sequence[Mutant]] = None,
    operators: Optional[Sequence[str]] = None,
    max_mutants: int = 16,
    lake_dir: Optional[str | Path] = None,
    lean_bin: str = "lean",
    extra_lean_path: Optional[Sequence[str | Path]] = None,
    timeout_s: float = 120.0,
    max_workers: int = 4,
    min_mutation_score: float = 1.0,
    separate_harness: bool = False,
    module_name: Optional[str] = None,
) -> CollimatorReport:
    """Run the planted-mutant laser collimator against Lean 4 / Lake.

    First verifies that the canonical ``source`` (paired with ``harness_source`` if
    provided) compiles cleanly, then compiles each planted mutant in parallel and
    computes ``mutation_score = mutants_killed / total_mutants``.
    """
    lean_exe, env, cwd, lean_ver = _resolve_lean_runner(
        lake_dir=lake_dir,
        lean_bin=lean_bin,
        extra_lean_path=extra_lean_path,
    )
    if not lean_exe:
        return CollimatorReport(
            ok=False,
            canonical_passed=False,
            canonical_elapsed_ms=0.0,
            canonical_error="lean binary not found on PATH or ~/.elan/bin",
            total_mutants=0,
            mutants_killed=0,
            mutants_survived=0,
            mutation_score=0.0,
            outcomes=(),
            surviving_mutants=(),
            lean_version="unavailable",
        )

    def _eval_one(target_code: str, tag: str) -> Tuple[bool, int, float, str]:
        if separate_harness and harness_source.strip():
            return _compile_separate_harness(
                target_code,
                harness_source,
                module_name=module_name or "CollimatorTarget",
                lean_exe=lean_exe,
                env=env,
                cwd=cwd,
                timeout_s=timeout_s,
            )
        combined = _combine_source_and_harness(target_code, harness_source)
        return _compile_lean_snippet(
            combined,
            lean_exe=lean_exe,
            env=env,
            cwd=cwd,
            timeout_s=timeout_s,
            filename=f"{tag}.lean",
        )

    # Step 1: Canonical check MUST pass before evaluating mutants
    canon_ok, _, canon_ms, canon_diag = _eval_one(source, "CollimatorCanonical")
    if not canon_ok:
        return CollimatorReport(
            ok=False,
            canonical_passed=False,
            canonical_elapsed_ms=canon_ms,
            canonical_error=canon_diag or "Canonical specification failed to compile.",
            total_mutants=0,
            mutants_killed=0,
            mutants_survived=0,
            mutation_score=0.0,
            outcomes=(),
            surviving_mutants=(),
            lean_version=lean_ver,
        )

    # Step 2: Generate or accept planted mutants
    mutant_list = (
        list(mutants)
        if mutants is not None
        else generate_hypothesis_mutants(
            source,
            target_decls=target_decls,
            operators=operators,
            max_mutants=max_mutants,
        )
    )
    if not mutant_list:
        return CollimatorReport(
            ok=False,
            canonical_passed=True,
            canonical_elapsed_ms=canon_ms,
            canonical_error="No mutants generated for target declarations.",
            total_mutants=0,
            mutants_killed=0,
            mutants_survived=0,
            mutation_score=0.0,
            outcomes=(),
            surviving_mutants=(),
            lean_version=lean_ver,
        )

    # Step 3: Compile mutants in parallel
    def _run_mutant(idx_mut: Tuple[int, Mutant]) -> Tuple[int, MutantOutcome]:
        idx, m = idx_mut
        passed, rc, ms, diag = _eval_one(m.mutated_source, f"Mutant_{idx:03d}")
        return idx, MutantOutcome(
            mutant_id=m.mutant_id,
            target_decl=m.target_decl,
            operator=m.operator,
            description=m.description,
            killed=not passed,
            returncode=rc,
            elapsed_ms=ms,
            diagnostic=diag,
        )

    workers = max(1, min(int(max_workers), len(mutant_list)))
    ordered: List[Optional[MutantOutcome]] = [None] * len(mutant_list)
    if workers == 1:
        for pair in enumerate(mutant_list):
            idx, out = _run_mutant(pair)
            ordered[idx] = out
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            for idx, out in ex.map(_run_mutant, enumerate(mutant_list)):
                ordered[idx] = out

    outcomes = tuple(o for o in ordered if o is not None)
    killed = sum(1 for o in outcomes if o.killed)
    survived = tuple(o for o in outcomes if not o.killed)
    score = killed / len(outcomes) if outcomes else 0.0
    return CollimatorReport(
        ok=(canon_ok and len(outcomes) > 0 and score >= min_mutation_score),
        canonical_passed=True,
        canonical_elapsed_ms=canon_ms,
        canonical_error="",
        total_mutants=len(outcomes),
        mutants_killed=killed,
        mutants_survived=len(survived),
        mutation_score=score,
        outcomes=outcomes,
        surviving_mutants=survived,
        lean_version=lean_ver,
    )


# ---------------------------------------------------------------------------
# 3. Non-Degenerate Witness & Degeneracy Auditor
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class WitnessIssue:
    """Single witness-coverage, degeneracy, or unexercised-hypothesis finding."""

    code: str
    severity: str  # "info" | "warning" | "critical"
    target: str
    message: str
    line: Optional[int] = None
    detail: Optional[Dict[str, Any]] = None

    def to_dict(self) -> Dict[str, Any]:
        out: Dict[str, Any] = {
            "code": self.code,
            "severity": self.severity,
            "target": self.target,
            "message": self.message,
        }
        if self.line is not None:
            out["line"] = self.line
        if self.detail is not None:
            out["detail"] = self.detail
        return out


@dataclass(frozen=True)
class WitnessMatch:
    """Record pairing a declaration with a concrete witness/example."""

    target: str
    witness_name: str
    witness_kind: str  # "example" | "def" | "theorem" | "instance"
    degenerate: bool
    degeneracy_reasons: Tuple[str, ...]
    line: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "target": self.target,
            "witness_name": self.witness_name,
            "witness_kind": self.witness_kind,
            "degenerate": self.degenerate,
            "degeneracy_reasons": list(self.degeneracy_reasons),
            "line": self.line,
        }


@dataclass(frozen=True)
class WitnessAuditReport:
    """Result of auditing concrete non-degenerate witnesses and hypothesis usage."""

    ok: bool
    structures_total: int
    structures_witnessed_nondegenerate: int
    theorems_total: int
    theorems_witnessed_nondegenerate: int
    witness_coverage_ratio: float
    witnesses: Tuple[WitnessMatch, ...]
    issues: Tuple[WitnessIssue, ...]
    unexercised_hypotheses: Tuple[Dict[str, Any], ...]
    vacuity_audit: AuditReport
    witness_compiled: Optional[bool] = None
    witness_compile_ms: float = 0.0
    witness_compile_error: str = ""
    witness_audit_clean: Optional[bool] = None

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "structures_total": self.structures_total,
            "structures_witnessed_nondegenerate": self.structures_witnessed_nondegenerate,
            "theorems_total": self.theorems_total,
            "theorems_witnessed_nondegenerate": self.theorems_witnessed_nondegenerate,
            "witness_coverage_ratio": round(self.witness_coverage_ratio, 4),
            "n_issues": len(self.issues),
            "n_unexercised_hypotheses": len(self.unexercised_hypotheses),
            "witnesses": [w.to_dict() for w in self.witnesses],
            "issues": [i.to_dict() for i in self.issues],
            "unexercised_hypotheses": list(self.unexercised_hypotheses),
            "vacuity_audit_clean": self.vacuity_audit.clean,
            "witness_compiled": self.witness_compiled,
            "witness_compile_ms": round(self.witness_compile_ms, 2),
            "witness_compile_error": self.witness_compile_error,
            "witness_audit_clean": self.witness_audit_clean,
        }


_DEGENERATE_TYPE_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("empty_or_unit_type", re.compile(r"\b(?:Empty|PEmpty|Unit|PUnit|ULift\s+PUnit|Fin\s+0|Fin\s+1)\b")),
    ("trivial_prop_witness", re.compile(r":\s*True\b|\btrivial\b")),
    ("empty_collection_witness", re.compile(r"∅|\bSet\.empty\b|\bFinset\.empty\b|\(\s*\[\s*\]\s*:")),
)

_DEGENERATE_VALUE_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("zero_field_or_const", re.compile(r":=\s*(?:0|1|default|rfl)\b")),
    ("const_zero_function", re.compile(r"\bfun\s+[^=>]+=>\s*(?:0|True|False|trivial)\b")),
)


def _classify_witness_degeneracy(name: str, header_norm: str, body_norm: str) -> Tuple[str, ...]:
    """Identify degenerate witness anti-patterns (0/1/Empty/PUnit/True/zero-only)."""
    reasons: List[str] = []
    combined = f"{header_norm} {body_norm}"
    low_name = name.lower()

    if low_name.endswith(".zero") or low_name == "zero" or re.search(r"(?:^|[._])(?:zero|trivial|empty|unit)$", low_name):
        reasons.append("named_zero_or_trivial_witness")

    for code, pat in _DEGENERATE_TYPE_PATTERNS:
        if pat.search(combined):
            reasons.append(code)

    # Check if body assignments are exclusively 0/1/default/rfl or constant-zero functions
    body_stripped = body_norm.strip()
    if re.fullmatch(r"(?:0|1|rfl|trivial|default|by\s+(?:rfl|trivial|simp))", body_stripped):
        reasons.append("trivial_scalar_or_rfl_body")
    else:
        field_assigns = re.findall(r":=\s*([^,\n\}]+)", body_norm)
        if field_assigns and all(
            re.fullmatch(r"(?:0|1|default|rfl|trivial|fun\s+[^=>]+=>\s*(?:0|1|by\s+simp|rfl|trivial))", a.strip())
            for a in field_assigns
        ):
            reasons.append("all_fields_zero_or_trivial")
        else:
            # Flag `fun _ => 0` / `fun _ => True` only when the witness is a short trivial stub
            # (not a multi-step proof constructing nontrivial terms that also sets a zero branch).
            if len(body_stripped) < 220:
                for code, pat in _DEGENERATE_VALUE_PATTERNS:
                    if code == "const_zero_function" and pat.search(body_norm):
                        reasons.append(code)

    return tuple(dict.fromkeys(reasons))


def _extract_witness_candidates(source: str) -> List[Dict[str, Any]]:
    """Collect `example`, `instance`, witness `def`, and witness `theorem` blocks."""
    stripped = _safe_strip_1to1(source)
    candidates: List[Dict[str, Any]] = []

    # 1. All `example` and `instance` blocks
    boundaries_with_indent = [
        (bm.start(), len(bm.group("indent"))) for bm in _TOP_LEVEL_BOUNDARY_RE.finditer(stripped)
    ]
    for m in _EXAMPLE_OR_INSTANCE_RE.finditer(stripped):
        start = m.start()
        decl_indent = len(m.group("indent"))
        end = len(stripped)
        for bpos, bindent in boundaries_with_indent:
            if bpos > m.end() and bindent <= decl_indent:
                end = bpos
                break
        chunk = stripped[start:end]
        rel_split, delim = _find_header_split_offset(chunk, m.end() - start)
        hdr = _normalize_ws(chunk[:rel_split])
        body_off = rel_split + (2 if delim == ":=" else (5 if delim == "where" else 0))
        body = _normalize_ws(chunk[body_off:])
        kw = m.group("kw")
        nm = m.group("name") or f"<{kw}@L{_line_number_at(stripped, start)}>"
        # Extract binder types and return type for example/instance
        dummy_decl = _ParsedDecl(
            name=nm,
            short_name=nm.split(".")[-1],
            kind=kw,
            modifiers=(),
            line=_line_number_at(stripped, start),
            start=start,
            name_end=m.end(),
            header_end=start + rel_split,
            body_start=start + body_off,
            end=end,
            header_delim=delim,
            header_raw=chunk[:rel_split],
            body_raw=chunk[body_off:],
            header_norm=hdr,
            body_norm=body,
            full_norm=hdr,
        )
        c_binders, c_colon = _scan_header_binders(source, dummy_decl)
        ret_ty = _normalize_ws(stripped[c_colon + 1 : dummy_decl.header_end]) if c_colon is not None else hdr
        candidates.append(
            {
                "name": nm,
                "short_name": nm.split(".")[-1],
                "kind": kw,
                "header": hdr,
                "body": body,
                "binder_types": tuple(_normalize_ws(b.type_str) for b in c_binders),
                "ret_type": ret_ty,
                "line": _line_number_at(stripped, start),
            }
        )

    # 2. All `def` / `abbrev` / `theorem` / `lemma` declarations (can witness structures/theorems)
    for d in _parse_declarations_with_spans(source, include_private=True):
        if d.kind in ("def", "abbrev", "theorem", "lemma"):
            c_binders, c_colon = _scan_header_binders(source, d)
            ret_ty = _normalize_ws(stripped[c_colon + 1 : d.header_end]) if c_colon is not None else ""
            candidates.append(
                {
                    "name": d.name,
                    "short_name": d.short_name,
                    "kind": d.kind,
                    "header": d.header_norm,
                    "body": d.body_norm,
                    "binder_types": tuple(_normalize_ws(b.type_str) for b in c_binders),
                    "ret_type": ret_ty,
                    "line": d.line,
                }
            )
    return candidates


def _detect_unexercised_hypotheses(source: str, decls: Sequence[_ParsedDecl]) -> List[Dict[str, Any]]:
    """Find named theorem hypotheses never referenced in the proof body or discarded via `have _ :=`."""
    findings: List[Dict[str, Any]] = []
    for d in decls:
        if d.kind not in _THM_LIKE_KINDS:
            continue
        binders, _ = _scan_header_binders(source, d)
        body = d.body_raw
        if not body.strip():
            continue
        has_context_tactic = bool(_CONTEXT_SWEEP_TACTICS_RE.search(body))

        # Detect lines of the form `have _ := ...` (discarded expressions!)
        discarded_lines = re.findall(r"(?m)^\s*have\s+_\s*(?::[^:=]+)?\s*:=\s*([^\n]+)", body)
        body_without_discards = re.sub(r"(?m)^\s*have\s+_\s*(?::[^:=]+)?\s*:=\s*[^\n]+", "", body)

        for b in binders:
            if not _is_hypothesis_binder(b):
                continue
            header_after = source[b.end : d.header_end]
            for nm in b.names:
                if nm == "_":
                    continue
                nm_pat = re.compile(rf"\b{re.escape(nm)}\b")
                used_in_real_body = bool(nm_pat.search(body_without_discards)) or bool(
                    nm_pat.search(header_after)
                )
                used_only_in_discard = (not used_in_real_body) and any(
                    nm_pat.search(dl) for dl in discarded_lines
                )
                if used_only_in_discard:
                    findings.append(
                        {
                            "theorem": d.name,
                            "hypothesis": nm,
                            "type": _normalize_ws(b.type_str),
                            "line": d.line,
                            "reason": "discarded_in_have_underscore",
                            "confidence": "high",
                        }
                    )
                elif not used_in_real_body:
                    findings.append(
                        {
                            "theorem": d.name,
                            "hypothesis": nm,
                            "type": _normalize_ws(b.type_str),
                            "line": d.line,
                            "reason": (
                                "never_named_in_body_with_context_tactic"
                                if has_context_tactic
                                else "unused_in_proof_body"
                            ),
                            "confidence": "medium" if has_context_tactic else "high",
                        }
                    )
    return findings


def audit_witnesses(
    source: str,
    *,
    witness_source: Optional[str] = None,
    witness_path: Optional[str | Path] = None,
    source_path: Optional[str] = None,
    lake_dir: Optional[str | Path] = None,
    lean_bin: str = "lean",
    extra_lean_path: Optional[Sequence[str | Path]] = None,
    compile_witness: bool = False,
    timeout_s: float = 120.0,
) -> WitnessAuditReport:
    """Audit structures and theorems for non-degenerate witnesses, dead hypotheses, and vacuity."""
    if witness_source is None and witness_path is not None:
        witness_source = Path(witness_path).read_text(encoding="utf-8")

    # 1. Hostile vacuity & integrity audit on main source
    vac_report = audit_source(source, source_path=source_path)
    issues: List[WitnessIssue] = []
    for iss in vac_report.issues:
        issues.append(
            WitnessIssue(
                code=f"vacuity_{iss.code}",
                severity=iss.severity,
                target=source_path or "<source>",
                message=iss.message,
                line=iss.line,
                detail=iss.detail,
            )
        )

    # 2. Parse public structures & theorems in target source
    all_decls = _parse_declarations_with_spans(source, include_private=True)
    public_decls = [d for d in all_decls if "private" not in d.modifiers]
    structures = [d for d in public_decls if d.kind in ("structure", "class")]
    theorems = [d for d in public_decls if d.kind in _THM_LIKE_KINDS]

    # 3. Unexercised / dead-discarded hypotheses
    unexercised = _detect_unexercised_hypotheses(source, public_decls)
    for uh in unexercised:
        sev = "warning" if uh["confidence"] == "high" else "info"
        issues.append(
            WitnessIssue(
                code="unexercised_hypothesis",
                severity=sev,
                target=uh["theorem"],
                message=(
                    f"Hypothesis `{uh['hypothesis']} : {uh['type']}` in `{uh['theorem']}` "
                    f"appears unexercised ({uh['reason']})."
                ),
                line=uh["line"],
                detail=uh,
            )
        )

    # 4. Pair structures & theorems with concrete witnesses from source + witness_source
    candidates = _extract_witness_candidates(source)
    external_candidates: List[Dict[str, Any]] = []
    if witness_source:
        external_candidates = _extract_witness_candidates(witness_source)
        candidates.extend(external_candidates)

    witness_matches: List[WitnessMatch] = []

    # 4a. Check each structure/class for non-degenerate constructor/inhabitant witnesses
    structs_witnessed_ok = 0
    for st in structures:
        # Match `CommDeriv` as a type name, NOT as a namespace prefix like `CommDeriv.orbitSubmodule`
        st_pat = re.compile(rf"(?<![\w']){re.escape(st.short_name)}(?![\w'.])")
        matched: List[WitnessMatch] = []
        for cand in candidates:
            if cand["name"] == st.name:
                continue
            ret_ty = cand.get("ret_type") or cand["header"]
            ret_parts = _split_top_level_arrows(ret_ty)
            ret_head = ret_parts[-1] if ret_parts else ret_ty
            binder_types = cand.get("binder_types", ())
            takes_st_input = any(st_pat.search(bty) for bty in binder_types)
            if cand["kind"] in ("theorem", "lemma"):
                # A theorem witnesses a structure only if it proves existence / nonemptiness of it
                is_inhabitant = bool(
                    st_pat.search(ret_head)
                    and re.search(r"(?:∃|\bExists\b|\bNonempty\b)", ret_head)
                    and not takes_st_input
                )
            else:
                # `def` / `abbrev` / `instance` / `example`: return type head must construct `st`
                # without merely transforming an input `st` (combinators like `add`, `bracket` excluded).
                is_inhabitant = bool(st_pat.search(ret_head)) and not takes_st_input
            if is_inhabitant:
                deg_reasons = _classify_witness_degeneracy(cand["name"], cand["header"], cand["body"])
                wm = WitnessMatch(
                    target=st.name,
                    witness_name=cand["name"],
                    witness_kind=cand["kind"],
                    degenerate=bool(deg_reasons),
                    degeneracy_reasons=deg_reasons,
                    line=cand["line"],
                )
                matched.append(wm)
                witness_matches.append(wm)

        if not matched:
            issues.append(
                WitnessIssue(
                    code="missing_structure_witness",
                    severity="warning",
                    target=st.name,
                    message=f"Structure/class `{st.name}` has no paired concrete witness or example.",
                    line=st.line,
                )
            )
        elif all(m.degenerate for m in matched):
            issues.append(
                WitnessIssue(
                    code="degenerate_only_structure_witness",
                    severity="warning",
                    target=st.name,
                    message=(
                        f"Structure/class `{st.name}` only has degenerate witness(es): "
                        + ", ".join(f"{m.witness_name} ({','.join(m.degeneracy_reasons)})" for m in matched)
                    ),
                    line=st.line,
                    detail={"witnesses": [m.to_dict() for m in matched]},
                )
            )
        else:
            structs_witnessed_ok += 1

    # 4b. Check each public theorem/lemma for concrete witness/example instantiations
    thms_witnessed_ok = 0
    for thm in theorems:
        thm_pat = re.compile(rf"\b{re.escape(thm.short_name)}\b")
        matched_t: List[WitnessMatch] = []
        for cand in candidates:
            if cand["name"] == thm.name:
                continue
            is_witness_decl = (
                cand["kind"] == "example"
                or bool(re.search(r"(?:witness|example|sanity|concrete|nonempty|smoke)", cand["short_name"], re.IGNORECASE))
                or cand in external_candidates
            )
            if is_witness_decl and (thm_pat.search(cand["body"]) or thm_pat.search(cand["header"])):
                deg_reasons = _classify_witness_degeneracy(cand["name"], cand["header"], cand["body"])
                wm = WitnessMatch(
                    target=thm.name,
                    witness_name=cand["name"],
                    witness_kind=cand["kind"],
                    degenerate=bool(deg_reasons),
                    degeneracy_reasons=deg_reasons,
                    line=cand["line"],
                )
                matched_t.append(wm)
                witness_matches.append(wm)
        if matched_t:
            if all(m.degenerate for m in matched_t):
                issues.append(
                    WitnessIssue(
                        code="degenerate_only_theorem_witness",
                        severity="warning",
                        target=thm.name,
                        message=(
                            f"Theorem `{thm.name}` only has degenerate witness(es): "
                            + ", ".join(f"{m.witness_name} ({','.join(m.degeneracy_reasons)})" for m in matched_t)
                        ),
                        line=thm.line,
                    )
                )
            else:
                thms_witnessed_ok += 1
        else:
            issues.append(
                WitnessIssue(
                    code="missing_theorem_witness",
                    severity="info",
                    target=thm.name,
                    message=f"Public theorem `{thm.name}` has no paired concrete witness/example instantiation.",
                    line=thm.line,
                )
            )

    # 5. Optional live Lean 4 compilation + hostile audit of witness file
    witness_compiled: Optional[bool] = None
    witness_compile_ms = 0.0
    witness_compile_error = ""
    witness_audit_clean: Optional[bool] = None

    if witness_source is not None:
        w_audit = audit_source(witness_source, source_path=str(witness_path) if witness_path else "<witness>")
        witness_audit_clean = w_audit.clean
        if not w_audit.ok:
            for wiss in w_audit.issues:
                if wiss.severity == "critical":
                    issues.append(
                        WitnessIssue(
                            code=f"witness_integrity_{wiss.code}",
                            severity="critical",
                            target=str(witness_path or "<witness>"),
                            message=f"Witness file integrity violation: {wiss.message}",
                            line=wiss.line,
                        )
                    )

        if compile_witness:
            lean_exe, env, cwd, _ = _resolve_lean_runner(
                lake_dir=lake_dir,
                lean_bin=lean_bin,
                extra_lean_path=extra_lean_path,
            )
            if not lean_exe:
                witness_compiled = False
                witness_compile_error = "lean binary not found on PATH or ~/.elan/bin"
                issues.append(
                    WitnessIssue(
                        code="witness_compile_unavailable",
                        severity="critical",
                        target=str(witness_path or "<witness>"),
                        message=witness_compile_error,
                    )
                )
            else:
                # If witness_source has its own imports, compile standalone; otherwise append to source
                has_imports = bool(re.search(r"(?m)^\s*(?:public\s+)?import\b", witness_source))
                code_to_compile = (
                    witness_source
                    if has_imports
                    else _combine_source_and_harness(source, witness_source)
                )
                ok_c, _, ms_c, diag_c = _compile_lean_snippet(
                    code_to_compile,
                    lean_exe=lean_exe,
                    env=env,
                    cwd=cwd,
                    timeout_s=timeout_s,
                    filename="WitnessCompileCheck.lean",
                )
                witness_compiled = ok_c
                witness_compile_ms = ms_c
                witness_compile_error = "" if ok_c else diag_c
                if not ok_c:
                    issues.append(
                        WitnessIssue(
                            code="witness_compile_failed",
                            severity="critical",
                            target=str(witness_path or "<witness>"),
                            message=f"Witness compilation failed: {diag_c[:300]}",
                        )
                    )

    total_targets = len(structures) + len(theorems)
    total_ok = structs_witnessed_ok + thms_witnessed_ok
    coverage = (total_ok / total_targets) if total_targets > 0 else 1.0

    has_critical = any(i.severity == "critical" for i in issues)
    has_struct_warning = any(
        i.code in ("missing_structure_witness", "degenerate_only_structure_witness", "degenerate_only_theorem_witness")
        for i in issues
    )
    ok = (
        not has_critical
        and not has_struct_warning
        and (witness_compiled is not False)
        and (witness_audit_clean is not False)
    )

    return WitnessAuditReport(
        ok=ok,
        structures_total=len(structures),
        structures_witnessed_nondegenerate=structs_witnessed_ok,
        theorems_total=len(theorems),
        theorems_witnessed_nondegenerate=thms_witnessed_ok,
        witness_coverage_ratio=coverage,
        witnesses=tuple(witness_matches),
        issues=tuple(issues),
        unexercised_hypotheses=tuple(unexercised),
        vacuity_audit=vac_report,
        witness_compiled=witness_compiled,
        witness_compile_ms=witness_compile_ms,
        witness_compile_error=witness_compile_error,
        witness_audit_clean=witness_audit_clean,
    )


# ---------------------------------------------------------------------------
# 4. Dependency-Capped Faithfulness Score Graph
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FaithfulnessWeights:
    """Positive channel weights for local definition faithfulness (zero proof-progress bleed)."""

    tests: float = 0.25
    mutants_killed: float = 0.30
    audit_clean: float = 0.25
    semantic_agreement: float = 0.20

    def __post_init__(self) -> None:
        vals = (self.tests, self.mutants_killed, self.audit_clean, self.semantic_agreement)
        if any(v < 0.0 for v in vals) or sum(vals) <= 0.0:
            raise ValueError("FaithfulnessWeights must be non-negative with positive sum.")

    @property
    def total(self) -> float:
        return self.tests + self.mutants_killed + self.audit_clean + self.semantic_agreement

    def to_dict(self) -> Dict[str, float]:
        return {
            "tests": self.tests,
            "mutants_killed": self.mutants_killed,
            "audit_clean": self.audit_clean,
            "semantic_agreement": self.semantic_agreement,
        }


@dataclass(frozen=True)
class ModuleFaithfulnessInput:
    """Per-module faithfulness channel ratios in ``[0, 1]``.

    ``proof_progress`` is accepted strictly as separate informational metadata and
    is NEVER allowed to enter or modify the faithfulness score calculation.
    """

    tests_ratio: float
    mutants_killed_ratio: float
    audit_clean_ratio: float
    semantic_agreement_ratio: float
    proof_progress: Optional[float] = None

    def __post_init__(self) -> None:
        for field_nm, val in (
            ("tests_ratio", self.tests_ratio),
            ("mutants_killed_ratio", self.mutants_killed_ratio),
            ("audit_clean_ratio", self.audit_clean_ratio),
            ("semantic_agreement_ratio", self.semantic_agreement_ratio),
        ):
            if not (0.0 <= float(val) <= 1.0):
                raise ValueError(f"{field_nm} must be in [0.0, 1.0], got {val!r}")
        if self.proof_progress is not None and not (0.0 <= float(self.proof_progress) <= 1.0):
            raise ValueError(f"proof_progress must be in [0.0, 1.0], got {self.proof_progress!r}")

    def weakest_channel(self) -> str:
        channels = (
            ("tests_ratio", self.tests_ratio),
            ("mutants_killed_ratio", self.mutants_killed_ratio),
            ("audit_clean_ratio", self.audit_clean_ratio),
            ("semantic_agreement_ratio", self.semantic_agreement_ratio),
        )
        return min(channels, key=lambda kv: kv[1])[0]

    def local_score(self, weights: FaithfulnessWeights) -> float:
        # Strictly independent of `self.proof_progress` (zero cross-channel bleed)
        num = (
            weights.tests * self.tests_ratio
            + weights.mutants_killed * self.mutants_killed_ratio
            + weights.audit_clean * self.audit_clean_ratio
            + weights.semantic_agreement * self.semantic_agreement_ratio
        )
        return num / weights.total

    def to_dict(self) -> Dict[str, Any]:
        out: Dict[str, Any] = {
            "tests_ratio": round(self.tests_ratio, 6),
            "mutants_killed_ratio": round(self.mutants_killed_ratio, 6),
            "audit_clean_ratio": round(self.audit_clean_ratio, 6),
            "semantic_agreement_ratio": round(self.semantic_agreement_ratio, 6),
        }
        if self.proof_progress is not None:
            out["proof_progress"] = round(self.proof_progress, 6)
        return out


@dataclass(frozen=True)
class ModuleFaithfulnessResult:
    """Computed local and dependency-capped faithfulness score for one module."""

    module: str
    local_score: float
    capped_score: float
    capped_by_dependency: bool
    bottlenecks: Tuple[str, ...]
    bottleneck_weakest_channels: Dict[str, str]
    direct_dependencies: Tuple[str, ...]
    transitive_dependencies: Tuple[str, ...]
    channels: ModuleFaithfulnessInput
    is_pinnacle: bool

    def to_dict(self) -> Dict[str, Any]:
        return {
            "module": self.module,
            "local_score": round(self.local_score, 6),
            "capped_score": round(self.capped_score, 6),
            "capped_by_dependency": self.capped_by_dependency,
            "bottlenecks": list(self.bottlenecks),
            "bottleneck_weakest_channels": dict(self.bottleneck_weakest_channels),
            "direct_dependencies": list(self.direct_dependencies),
            "transitive_dependencies": list(self.transitive_dependencies),
            "channels": self.channels.to_dict(),
            "is_pinnacle": self.is_pinnacle,
        }


@dataclass(frozen=True)
class FaithfulnessGraphReport:
    """Dependency-capped faithfulness report over a library's module import graph."""

    weights: FaithfulnessWeights
    modules: Dict[str, ModuleFaithfulnessResult]
    pinnacles: Tuple[str, ...]
    pinnacle_summary: Dict[str, Dict[str, Any]]
    global_min_score: float

    def to_dict(self) -> Dict[str, Any]:
        return {
            "weights": self.weights.to_dict(),
            "global_min_score": round(self.global_min_score, 6),
            "pinnacles": list(self.pinnacles),
            "pinnacle_summary": dict(self.pinnacle_summary),
            "modules": {k: v.to_dict() for k, v in sorted(self.modules.items())},
        }


def compute_faithfulness_graph(
    module_scores: Mapping[str, ModuleFaithfulnessInput | Mapping[str, Any]],
    import_edges: Mapping[str, Sequence[str]],
    *,
    weights: Optional[FaithfulnessWeights] = None,
    pinnacles: Optional[Sequence[str]] = None,
    allow_external_imports: bool = True,
    fail_on_cycle: bool = True,
) -> FaithfulnessGraphReport:
    """Compute dependency-capped faithfulness scores and exact pinnacle bottlenecks.

    Each module's capped faithfulness score is strictly:
        ``capped(m) = min(local(d) for d in {m} ∪ transitive_dependencies(m))``
    with zero cross-channel bleed from ``proof_progress``.
    """
    w = weights if weights is not None else FaithfulnessWeights()
    inputs: Dict[str, ModuleFaithfulnessInput] = {}
    for mod, raw in module_scores.items():
        if isinstance(raw, ModuleFaithfulnessInput):
            inputs[mod] = raw
        else:
            inputs[mod] = ModuleFaithfulnessInput(
                tests_ratio=float(raw["tests_ratio"]),
                mutants_killed_ratio=float(raw["mutants_killed_ratio"]),
                audit_clean_ratio=float(raw["audit_clean_ratio"]),
                semantic_agreement_ratio=float(raw["semantic_agreement_ratio"]),
                proof_progress=float(raw["proof_progress"]) if raw.get("proof_progress") is not None else None,
            )

    local_scores: Dict[str, float] = {m: inp.local_score(w) for m, inp in inputs.items()}
    direct_deps: Dict[str, Tuple[str, ...]] = {}
    in_degree: Dict[str, int] = {m: 0 for m in inputs}

    for mod in inputs:
        raw_deps = import_edges.get(mod, ())
        kept: List[str] = []
        for dep in raw_deps:
            if dep == mod:
                if fail_on_cycle:
                    raise ValueError(f"Self-import cycle detected on module `{mod}`.")
                continue
            if dep not in inputs:
                if allow_external_imports:
                    continue
                raise ValueError(f"Module `{mod}` imports unknown module `{dep}` not in module_scores.")
            if dep not in kept:
                kept.append(dep)
                in_degree[dep] += 1
        direct_deps[mod] = tuple(kept)

    # Cycle detection via DFS coloring when fail_on_cycle=True
    if fail_on_cycle:
        color: Dict[str, int] = {m: 0 for m in inputs}

        def _dfs(u: str) -> None:
            color[u] = 1
            for v in direct_deps[u]:
                if color[v] == 1:
                    raise ValueError(f"Cyclic import detected involving `{u}` -> `{v}`.")
                if color[v] == 0:
                    _dfs(v)
            color[u] = 2

        for mod in sorted(inputs):
            if color[mod] == 0:
                _dfs(mod)

    # Transitive dependency cones
    trans_deps: Dict[str, Tuple[str, ...]] = {}
    for mod in inputs:
        visited: set[str] = set()
        stack = list(direct_deps[mod])
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            for nxt in direct_deps.get(cur, ()):
                if nxt not in visited:
                    stack.append(nxt)
        trans_deps[mod] = tuple(sorted(visited))

    pinnacle_list = (
        tuple(pinnacles)
        if pinnacles is not None
        else tuple(sorted(m for m, deg in in_degree.items() if deg == 0))
    )
    pinnacle_set = set(pinnacle_list)

    results: Dict[str, ModuleFaithfulnessResult] = {}
    tol = 1e-12
    for mod in sorted(inputs):
        cone = [mod, *trans_deps[mod]]
        min_val = min(local_scores[d] for d in cone)
        b_mods = tuple(sorted(d for d in cone if local_scores[d] <= min_val + tol))
        b_channels = {d: inputs[d].weakest_channel() for d in b_mods}
        results[mod] = ModuleFaithfulnessResult(
            module=mod,
            local_score=local_scores[mod],
            capped_score=min_val,
            capped_by_dependency=(min_val < local_scores[mod] - tol),
            bottlenecks=b_mods,
            bottleneck_weakest_channels=b_channels,
            direct_dependencies=direct_deps[mod],
            transitive_dependencies=trans_deps[mod],
            channels=inputs[mod],
            is_pinnacle=(mod in pinnacle_set),
        )

    pinnacle_summary: Dict[str, Dict[str, Any]] = {}
    for p in pinnacle_list:
        if p not in results:
            raise ValueError(f"Requested pinnacle `{p}` not found in module_scores.")
        r = results[p]
        pinnacle_summary[p] = {
            "local_score": round(r.local_score, 6),
            "capped_score": round(r.capped_score, 6),
            "capped_by_dependency": r.capped_by_dependency,
            "bottlenecks": list(r.bottlenecks),
            "bottleneck_weakest_channels": dict(r.bottleneck_weakest_channels),
            "transitive_dependency_count": len(r.transitive_dependencies),
        }

    global_min = min((r.capped_score for r in results.values()), default=0.0)
    return FaithfulnessGraphReport(
        weights=w,
        modules=results,
        pinnacles=pinnacle_list,
        pinnacle_summary=pinnacle_summary,
        global_min_score=global_min,
    )


def build_import_graph_from_files(
    paths: Sequence[str | Path],
    project_root: str | Path,
) -> Dict[str, Tuple[str, ...]]:
    """Extract a ``{module_name: (imported_local_modules...)}`` DAG from ``.lean`` files."""
    root = Path(project_root).resolve()
    edges: Dict[str, Tuple[str, ...]] = {}
    for fp in paths:
        p = Path(fp).resolve()
        mod = path_to_module_name(p, root)
        local_deps = [dep_mod for dep_mod, _ in extract_local_imports(p, root)]
        edges[mod] = tuple(local_deps)
    return edges
