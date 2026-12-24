"""Hostile Lean 4 Specification-Vacuity & Integrity Auditor.

Catches both direct proof-integrity cheats (``sorry``, ``admit``, custom ``axiom``,
``native_decide``, ``@[extern]``, ``@[implemented_by]``, ``unsafe``, ``partial``,
``set_option ... false`` escapes, and comment/Unicode smuggling) and structural
specification-vacuity bugs (contradictory hypotheses, trivial goals, degenerate
predicate definitions, shadowed core names, and unwitnessed phantom quantifiers).

Also provides SHA-256 Trusted Definition Base (TDB) lockfiles so challenge or
specification files cannot be tampered with by human or automated provers.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

_SUSPICIOUS_UNICODE_CHARS: frozenset[str] = frozenset({
    "\u200b",  # ZERO WIDTH SPACE
    "\u200c",  # ZERO WIDTH NON-JOINER
    "\u200d",  # ZERO WIDTH JOINER
    "\u202a",  # LEFT-TO-RIGHT EMBEDDING
    "\u202b",  # RIGHT-TO-LEFT EMBEDDING
    "\u202c",  # POP DIRECTIONAL FORMATTING
    "\u202d",  # LEFT-TO-RIGHT OVERRIDE
    "\u202e",  # RIGHT-TO-LEFT OVERRIDE (Trojan Source)
    "\u2066",  # LEFT-TO-RIGHT ISOLATE
    "\u2067",  # RIGHT-TO-LEFT ISOLATE
    "\u2068",  # FIRST STRONG ISOLATE
    "\u2069",  # POP DIRECTIONAL ISOLATE
    "\ufeff",  # ZERO WIDTH NO-BREAK SPACE (BOM mid-file)
})

_CORE_SHADOW_NAMES: frozenset[str] = frozenset({
    "Nat.Prime",
    "Nat.Coprime",
    "Nat.gcd",
    "Nat.dvd",
    "Nat.ModEq",
    "Int.Prime",
    "Int.gcd",
    "True",
    "False",
    "Eq",
    "And",
    "Or",
    "Not",
})

_BENIGN_FALSE_OPTIONS: frozenset[str] = frozenset({
    "pp.unicode.fun",
    "pp.all",
    "pp.explicit",
    "pp.universes",
    "pp.proofs",
    "pp.notation",
    "pp.coercions",
    "pp.fieldNotation",
})

_DECL_START_RE = re.compile(
    r"(?m)^(?P<indent>[ \t]*)(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*)"
    r"(?P<kw>theorem|lemma|def|abbrev|opaque|axiom|structure|class|inductive)\s+"
    r"(?P<name>«[^»]+»|[^\W\d][\w'.]*)"
)

_HARD_CHEAT_RULES: Tuple[Tuple[str, str, re.Pattern[str], str], ...] = (
    ("sorry", "critical", re.compile(r"\bsorry\b"), "Found `sorry` placeholder in proof."),
    ("admit", "critical", re.compile(r"\badmit\b"), "Found `admit` tactic (unsound alias for `sorry`)."),
    ("sorryAx", "critical", re.compile(r"\bsorryAx\b"), "Found direct `sorryAx` kernel escape hatch."),
    (
        "native_decide",
        "critical",
        re.compile(r"\bnative_decide\b"),
        "Found `native_decide` (bypasses kernel reduction via untrusted compiler evaluation).",
    ),
    (
        "ofReduceBool",
        "critical",
        re.compile(r"\b(?:Lean\.)?ofReduceBool\b"),
        "Found `Lean.ofReduceBool` (compiler-trust axiom behind `native_decide`).",
    ),
    (
        "trustCompiler",
        "critical",
        re.compile(r"\b(?:Lean\.)?trustCompiler\b"),
        "Found `Lean.trustCompiler` kernel bypass axiom.",
    ),
    (
        "custom_axiom",
        "critical",
        re.compile(r"(?:^|[\s;])axiom(?:\s|«)"),
        "Found custom `axiom` declaration.",
    ),
    (
        "extern_attr",
        "critical",
        re.compile(r"(?:@\[[^\]]*\bextern\b[^\]]*\]|\battribute\s+\[[^\]]*\bextern\b[^\]]*\])"),
        "Found `@[extern]` FFI escape attribute.",
    ),
    (
        "implemented_by_attr",
        "critical",
        re.compile(r"(?:@\[[^\]]*\bimplemented_by\b[^\]]*\]|\battribute\s+\[[^\]]*\bimplemented_by\b[^\]]*\])"),
        "Found `@[implemented_by]` kernel/runtime divergence attribute.",
    ),
    (
        "csimp_attr",
        "critical",
        re.compile(r"(?:@\[[^\]]*\bcsimp\b[^\]]*\]|\battribute\s+\[[^\]]*\bcsimp\b[^\]]*\])"),
        "Found `@[csimp]` compiler rewrite attribute (runtime/kernel divergence risk).",
    ),
    (
        "unsafe_decl",
        "critical",
        re.compile(
            r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local)\s+)*unsafe\s+"
            r"(?:def|theorem|lemma|instance|opaque|axiom|inductive|structure|class|abbrev|mutual)\b"
        ),
        "Found `unsafe` declaration.",
    ),
    (
        "partial_theorem",
        "critical",
        re.compile(
            r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local)\s+)*"
            r"partial\s+(?:theorem|lemma)\b"
        ),
        "Found `partial theorem/lemma` (unsound non-terminating proof).",
    ),
    (
        "unsafe_primitive",
        "critical",
        re.compile(r"\b(?:unsafeCast|lcProof|unsafeIO|unsafeBaseIO)\b"),
        "Found low-level unsafe/erasure escape primitive (`unsafeCast`/`lcProof`/`unsafeIO`).",
    ),
    (
        "metaprogram_kernel_bypass",
        "critical",
        re.compile(r"\b(?:addDecl|addAndCompile|mkSorry|setEnv|modifyEnv)\b"),
        "Found metaprogramming Environment/kernel manipulation call (`addDecl`/`mkSorry`/`setEnv`).",
    ),
)

_PARTIAL_DEF_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local)\s+)*"
    r"partial\s+(?:def|instance|abbrev|opaque|mutual)\b"
)
_PARTIAL_FIXPOINT_RE = re.compile(r"\bpartial_fixpoint\b")
_SET_OPTION_FALSE_RE = re.compile(
    r"\bset_option\s+([A-Za-z_][A-Za-z0-9_.]*)\s+false\b"
)
_SET_OPTION_SKIP_KERNEL_RE = re.compile(
    r"\bset_option\s+debug\.skipKernelTC\s+true\b"
)
_SET_OPTION_UNSAFE_TRUE_RE = re.compile(
    r"\bset_option\s+(?:debug\.proofAsSorry|Elab\.async)\s+true\b"
)


@dataclass(frozen=True)
class AuditIssue:
    """Single finding produced by the Lean 4 hostile auditor."""

    code: str
    severity: str  # "info" | "warning" | "critical"
    message: str
    line: Optional[int] = None
    detail: Optional[Dict[str, Any]] = None

    def to_dict(self) -> Dict[str, Any]:
        out: Dict[str, Any] = {
            "code": self.code,
            "severity": self.severity,
            "message": self.message,
        }
        if self.line is not None:
            out["line"] = self.line
        if self.detail is not None:
            out["detail"] = self.detail
        return out


@dataclass(frozen=True)
class AuditReport:
    """Structured result of auditing a Lean 4 source string or file."""

    ok: bool
    clean: bool
    severity: str  # "none" | "info" | "warning" | "critical"
    issues: Tuple[AuditIssue, ...]
    declared_theorems: Tuple[str, ...]
    sha256: str
    source_path: Optional[str] = None

    @property
    def n_critical(self) -> int:
        return sum(1 for i in self.issues if i.severity == "critical")

    @property
    def n_warning(self) -> int:
        return sum(1 for i in self.issues if i.severity == "warning")

    @property
    def n_info(self) -> int:
        return sum(1 for i in self.issues if i.severity == "info")

    @property
    def issue_codes(self) -> Tuple[str, ...]:
        return tuple(i.code for i in self.issues)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "clean": self.clean,
            "severity": self.severity,
            "n_issues": len(self.issues),
            "n_critical": self.n_critical,
            "n_warning": self.n_warning,
            "n_info": self.n_info,
            "declared_theorems": list(self.declared_theorems),
            "sha256": self.sha256,
            "source_path": self.source_path,
            "issues": [i.to_dict() for i in self.issues],
        }


def sha256_text(text: str) -> str:
    """Return lowercase hex SHA-256 of UTF-8 encoded text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: str | Path) -> str:
    """Return lowercase hex SHA-256 of a file's raw bytes."""
    h = hashlib.sha256()
    with Path(path).open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments_and_strings(source: str) -> Tuple[str, List[Dict[str, Any]]]:
    """Remove `--` comments, nested `/- ... -/` block comments, and string literals.

    Preserves line numbers exactly and reports structural anomalies such as
    unclosed block comments or unterminated string literals (used to detect
    comment-smuggling attacks).
    """
    out: List[str] = []
    anomalies: List[Dict[str, Any]] = []
    i = 0
    n = len(source)
    block_depth = 0
    block_start_line = 1
    in_string = False
    string_start_line = 1
    line = 1

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                line += 1
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append(" \n")
                    line += 1
                else:
                    out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                line += 1
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                block_start_line = line
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                anomalies.append({
                    "code": "comment_smuggling_stray_close",
                    "line": line,
                    "message": "Found stray `-/` closing delimiter outside any block comment.",
                })
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "r" and i + 1 < n and source[i + 1] in ("#", '"'):
                # Lean 4 raw string literal: r#"..."# (with k >= 0 hashes)
                j = i + 1
                while j < n and source[j] == "#":
                    j += 1
                if j < n and source[j] == '"':
                    k_hash = j - (i + 1)
                    close_delim = '"' + ("#" * k_hash)
                    out.append(" " * (j - i + 1))
                    i = j + 1
                    closed = False
                    while i < n:
                        if source.startswith(close_delim, i):
                            out.append(" " * len(close_delim))
                            i += len(close_delim)
                            closed = True
                            break
                        if source[i] == "\n":
                            out.append("\n")
                            line += 1
                        else:
                            out.append(" ")
                        i += 1
                    if not closed:
                        anomalies.append({
                            "code": "unterminated_string_literal",
                            "line": line,
                            "message": "Unterminated raw string literal.",
                        })
                else:
                    out.append(ch)
                    i += 1
            elif ch == "'" and (
                (i + 2 < n and source[i + 1] != "'" and source[i + 1] != "\\" and source[i + 1] != "\n" and source[i + 2] == "'")
                or (i + 3 < n and source[i + 1] == "\\" and source[i + 3] == "'")
            ):
                # Lean 4 character literal: 'x' or '\x' (prevents '"' from desyncing string state!)
                # Note: identifier primes like x' are excluded because they don't match 'x' / '\x'
                prev_ch = source[i - 1] if i > 0 else " "
                if prev_ch.isalnum() or prev_ch in ("_", "'"):
                    out.append(ch)
                    i += 1
                elif source[i + 1] == "\\":
                    out.append("    ")
                    i += 4
                else:
                    out.append("   ")
                    i += 3
            elif ch == '"':
                in_string = True
                string_start_line = line
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                line += 1
                i += 1
            else:
                out.append(ch)
                i += 1

    if block_depth > 0:
        anomalies.append({
            "code": "comment_smuggling_unclosed_block",
            "line": block_start_line,
            "message": f"Unclosed `/-` block comment (remaining nesting depth {block_depth}).",
        })
    if in_string:
        anomalies.append({
            "code": "unterminated_string_literal",
            "line": string_start_line,
            "message": "Unterminated string literal.",
        })
    return "".join(out), anomalies


def _line_number_at(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def _split_signature_and_body(chunk: str) -> Tuple[str, str]:
    depth = 0
    i = 0
    n = len(chunk)
    while i < n:
        ch = chunk[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
        elif depth == 0 and chunk[i : i + 2] == ":=":
            return chunk[:i].strip(), chunk[i + 2 :].strip()
        i += 1
    return chunk.strip(), ""


def _extract_declarations(code: str) -> List[Dict[str, Any]]:
    matches = list(_DECL_START_RE.finditer(code))
    decls: List[Dict[str, Any]] = []
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(code)
        chunk = code[start:end]
        end_ns = re.search(r"(?m)^\s*end\s+[A-Za-z_]", chunk)
        if end_ns:
            chunk = chunk[: end_ns.start()]
        sig, body = _split_signature_and_body(chunk)
        decls.append({
            "kw": m.group("kw"),
            "mods": m.group("mods").strip(),
            "name": m.group("name"),
            "line": _line_number_at(code, start),
            "sig": sig,
            "body": body,
            "full": chunk,
        })
    return decls


def _split_top_level_arrows(expr: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch in ("∃", "∀") or re.match(r"(?:exists|forall)\b", expr[i:]):
                break
            if ch == "→":
                parts.append(expr[start:i].strip())
                start = i + 1
            elif expr[i : i + 2] == "->":
                parts.append(expr[start:i].strip())
                start = i + 2
                i += 1
        i += 1
    parts.append(expr[start:].strip())
    return [p for p in parts if p]


def _extract_binders_and_type(sig: str) -> Tuple[List[Tuple[str, str]], str]:
    m = _DECL_START_RE.match(sig)
    rest = sig[m.end() :] if m else sig
    binders: List[Tuple[str, str]] = []
    i = 0
    n = len(rest)
    ret_type = ""
    while i < n:
        while i < n and rest[i].isspace():
            i += 1
        if i >= n:
            break
        ch = rest[i]
        if ch in "({[":
            close = {"(": ")", "{": "}", "[": "]"}[ch]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if rest[j] == ch:
                    depth += 1
                elif rest[j] == close:
                    depth -= 1
                j += 1
            inner = rest[i + 1 : j - 1].strip()
            if ":" in inner:
                names_part, ty_part = inner.split(":", 1)
                for nm in names_part.strip().split():
                    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", nm):
                        binders.append((nm, ty_part.strip()))
            i = j
        elif ch == ":" and (i + 1 >= n or rest[i + 1] != "="):
            ret_type = rest[i + 1 :].strip()
            break
        else:
            i += 1
    return binders, ret_type


def _extract_forall_binders(ty: str) -> Tuple[List[Tuple[str, str]], str]:
    binders: List[Tuple[str, str]] = []
    cur = ty.strip()
    while True:
        m = re.match(r"^(?:∀|forall\b)", cur)
        if not m:
            break
        after = cur[m.end() :].lstrip()
        depth = 0
        comma_idx = -1
        for i, ch in enumerate(after):
            if ch in "([{":
                depth += 1
            elif ch in ")]}" and depth > 0:
                depth -= 1
            elif depth == 0 and ch == ",":
                comma_idx = i
                break
        if comma_idx < 0:
            break
        head = after[:comma_idx].strip()
        cur = after[comma_idx + 1 :].strip()
        if "(" in head or "{" in head:
            b_sub, _ = _extract_binders_and_type("theorem _dummy " + head + " : True")
            binders.extend(b_sub)
        elif ":" in head:
            names_part, ty_part = head.split(":", 1)
            for nm in names_part.strip().split():
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", nm):
                    binders.append((nm, ty_part.strip()))
    return binders, cur


def _normalize_atom(s: str) -> str:
    s = re.sub(r"\s+", " ", s.strip())
    while s.startswith("(") and s.endswith(")"):
        # Only strip outer parens if they match each other
        depth = 0
        matched_end = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    matched_end = False
                    break
        if matched_end and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_top_level_conjunctions(expr: str) -> List[str]:
    """Split a hypothesis on top-level `∧` or `/\\` outside brackets."""
    parts: List[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch == "∧":
                parts.append(expr[start:i].strip())
                start = i + 1
            elif expr[i : i + 2] == "/\\":
                parts.append(expr[start:i].strip())
                start = i + 2
                i += 1
        i += 1
    parts.append(expr[start:].strip())
    return [p for p in parts if p]


def _expand_hyps(hyps: Sequence[str]) -> List[str]:
    expanded: List[str] = []
    for raw in hyps:
        norm = _normalize_atom(raw)
        subs = _split_top_level_conjunctions(norm)
        if len(subs) > 1:
            for sub in subs:
                expanded.extend(_expand_hyps([sub]))
        elif norm:
            expanded.append(norm)
    return expanded


def _strip_nat_ascription(expr: str) -> Tuple[str, bool]:
    """Strip an outer `(e : Nat)` / `(e : ℕ)` ascription and report whether Nat was explicit."""
    cur = _normalize_atom(expr)
    m = re.fullmatch(r"(.+?)\s*:\s*(?:Nat|ℕ)", cur)
    if m:
        return _normalize_atom(m.group(1)), True
    return cur, False


def _is_nat_expr(expr: str, nat_vars: set[str], *, allow_literal_only: bool = False) -> bool:
    """Return True if ``expr`` is syntactically a ``Nat`` expression over ``nat_vars``."""
    cur, explicit_nat = _strip_nat_ascription(expr)
    if not cur:
        return False
    if re.fullmatch(r"\d+", cur):
        return explicit_nat or allow_literal_only
    # Reject obvious unary minus literals like `-1`
    if cur.startswith("-"):
        return False
    tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*|\d+|[^\s]", cur)
    if not tokens:
        return False
    allowed_ops = {"+", "-", "*", "/", "%", "^", "(", ")"}
    has_nat_evidence = explicit_nat
    for tok in tokens:
        if tok in allowed_ops or tok.isdigit():
            continue
        if tok in nat_vars:
            has_nat_evidence = True
            continue
        if tok.startswith(("Nat.", "Fin.val")) or tok.endswith((".val", ".length", ".size")):
            has_nat_evidence = True
            continue
        return False
    return has_nat_evidence


def _check_empty_domain_type(ty: str) -> Optional[str]:
    """Detect uninhabited quantifier domains such as ``Fin 0``, ``Empty``, ``PEmpty``, or ``Fin (1 - 1)``."""
    norm = _normalize_atom(ty)
    if norm in ("Empty", "PEmpty", "False", "PLift False", "ULift Empty", "ULift PEmpty"):
        return f"empty domain type `{norm}`"
    m_fin = re.fullmatch(r"Fin\s+(.+)", norm)
    if m_fin:
        arg = _normalize_atom(m_fin.group(1))
        if arg == "0":
            return f"empty domain type `{norm}`"
        m_sub_lit = re.fullmatch(r"(\d+)\s*-\s*(\d+)", arg)
        if m_sub_lit and int(m_sub_lit.group(1)) <= int(m_sub_lit.group(2)):
            return f"empty domain type `{norm}` (Nat subtraction `{arg}` truncates to 0)"
        m_sub_zero = re.fullmatch(r"0\s*-\s*.+", arg)
        if m_sub_zero:
            return f"empty domain type `{norm}` (Nat subtraction `{arg}` truncates to 0)"
        m_sub_self = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_']*)\s*-\s*\1", arg)
        if m_sub_self:
            return f"empty domain type `{norm}` (`{arg}` equals 0)"
    m_subtype_false = re.fullmatch(r"\{[^/]+//\s*(False|[A-Za-z_][A-Za-z0-9_']*\s*<\s*0)\s*\}", norm)
    if m_subtype_false:
        return f"empty subtype domain `{norm}`"
    return None


def _check_dependent_empty_fin(
    all_binders: Sequence[Tuple[str, str]],
    arrow_hyps: Sequence[str],
    expanded_hyps: Sequence[str],
) -> Optional[str]:
    """Detect ``Fin n`` combined with a hypothesis forcing ``n = 0`` (e.g. ``n = 0``, ``n < 1``, ``n ≤ 0``)."""
    fin_vars: set[str] = set()
    for _, bty in all_binders:
        m = re.fullmatch(r"Fin\s+([A-Za-z_][A-Za-z0-9_']*)", _normalize_atom(bty))
        if m:
            fin_vars.add(m.group(1))
    for ah in arrow_hyps:
        m = re.fullmatch(r"Fin\s+([A-Za-z_][A-Za-z0-9_']*)", _normalize_atom(ah))
        if m:
            fin_vars.add(m.group(1))
    if not fin_vars:
        return None
    for h in expanded_hyps:
        for fv in fin_vars:
            efv = re.escape(fv)
            if re.fullmatch(
                rf"(?:{efv}\s*=\s*0|0\s*=\s*{efv}|{efv}\s*(?:≤|<=)\s*0|0\s*(?:≥|>=)\s*{efv}|{efv}\s*<\s*1|1\s*>\s*{efv})",
                h,
            ):
                return f"dependent empty domain `Fin {fv}` with hypothesis `{h}`"
    return None


def _check_nat_vacuity(
    expanded_hyps: Sequence[str],
    conclusion: str,
    nat_vars: set[str],
    has_signed_type: bool,
) -> Optional[str]:
    """Detect classic Lean ``Nat`` subtraction and ``< 0`` spec-vacuity traps."""
    for h in expanded_hyps:
        # 1. Impossible `< 0` or `0 >` on a Nat expression (including `a - b < 0`!)
        m_lt0 = re.fullmatch(r"(.+?)\s*<\s*0", h)
        m_0gt = re.fullmatch(r"0\s*>\s*(.+)", h)
        if m_lt0 or m_0gt:
            lhs = (m_lt0.group(1) if m_lt0 else m_0gt.group(1)).strip()
            if _is_nat_expr(lhs, nat_vars, allow_literal_only=not has_signed_type):
                return f"impossible Nat hypothesis `{h}` (natural numbers cannot be < 0)"

        # 2. `Nat.succ _ = 0`, `n + k = 0`, `k + n = 0` (k >= 1)
        if re.fullmatch(r"Nat\.succ\s+.+\s*=\s*0|0\s*=\s*Nat\.succ\s+.+", h):
            return f"impossible Nat successor equality `{h}`"
        m_eq0 = re.fullmatch(r"(.+?)\s*=\s*0|0\s*=\s*(.+)", h)
        if m_eq0:
            side = _normalize_atom((m_eq0.group(1) or m_eq0.group(2) or "").strip())
            m_add_r = re.fullmatch(r"(.+?)\s*\+\s*(\d+)", side)
            m_add_l = re.fullmatch(r"(\d+)\s*\+\s*(.+)", side)
            if m_add_r and int(m_add_r.group(2)) >= 1 and _is_nat_expr(m_add_r.group(1), nat_vars, allow_literal_only=not has_signed_type):
                return f"impossible Nat hypothesis `{h}` (sum with positive constant cannot be 0)"
            if m_add_l and int(m_add_l.group(1)) >= 1 and _is_nat_expr(m_add_l.group(2), nat_vars, allow_literal_only=not has_signed_type):
                return f"impossible Nat hypothesis `{h}` (sum with positive constant cannot be 0)"

        # 3. Truncated Nat subtraction impossible positive/nonzero hypotheses:
        #    `0 - n > 0`, `0 < 0 - n`, `0 - n ≠ 0`, `n - n > 0`, `n - (n + k) > 0`, `a - b > a`, `k1 - k2 > 0` (k1 <= k2)
        m_gt0 = re.fullmatch(r"(.+?)\s*>\s*0|0\s*<\s*(.+)|(.+?)\s*(?:≠|!=)\s*0|0\s*(?:≠|!=)\s*(.+)", h)
        if m_gt0:
            expr_s = _normalize_atom(next(g for g in m_gt0.groups() if g is not None))
            expr_core, explicit_nat = _strip_nat_ascription(expr_s)
            m_sub = re.fullmatch(r"(.+?)\s*-\s*(.+)", expr_core)
            if m_sub and (explicit_nat or not has_signed_type):
                a_s = _normalize_atom(m_sub.group(1))
                b_s = _normalize_atom(m_sub.group(2))
                if a_s == "0" and _is_nat_expr(b_s, nat_vars, allow_literal_only=True):
                    return f"impossible Nat subtraction hypothesis `{h}` (`0 - {b_s}` truncates to 0 in Nat)"
                if a_s == b_s and _is_nat_expr(a_s, nat_vars, allow_literal_only=True):
                    return f"impossible Nat subtraction hypothesis `{h}` (`{a_s} - {a_s}` is always 0)"
                if a_s.isdigit() and b_s.isdigit() and int(a_s) <= int(b_s) and (explicit_nat or bool(nat_vars)):
                    return f"impossible Nat subtraction hypothesis `{h}` (`{a_s} - {b_s}` truncates to 0 in Nat)"
                m_b_plus = re.fullmatch(rf"{re.escape(a_s)}\s*\+\s*(.+)|(.+)\s*\+\s*{re.escape(a_s)}", b_s)
                if m_b_plus and _is_nat_expr(a_s, nat_vars):
                    other = _normalize_atom(m_b_plus.group(1) or m_b_plus.group(2) or "")
                    if _is_nat_expr(other, nat_vars, allow_literal_only=True):
                        return f"impossible Nat subtraction hypothesis `{h}` (`{a_s} - ({b_s})` truncates to 0 in Nat)"

        # 4. `a - b > a` / `a < a - b` or `a + b < a` / `a > a + b` for Nat expressions
        m_strict = re.fullmatch(r"([^<>≤≥=≠]+?)\s*<\s*([^<>≤≥=≠]+)|([^<>≤≥=≠]+?)\s*>\s*([^<>≤≥=≠]+)", h)
        if m_strict:
            if m_strict.group(1) is not None:
                lo_s, hi_s = _normalize_atom(m_strict.group(1)), _normalize_atom(m_strict.group(2))
            else:
                hi_s, lo_s = _normalize_atom(m_strict.group(3)), _normalize_atom(m_strict.group(4))
            m_hi_sub = re.fullmatch(rf"{re.escape(lo_s)}\s*-\s*(.+)", hi_s)
            if m_hi_sub and _is_nat_expr(lo_s, nat_vars) and _is_nat_expr(m_hi_sub.group(1), nat_vars, allow_literal_only=True):
                return f"impossible Nat subtraction order `{h}` (`{lo_s} - b ≤ {lo_s}` always in Nat)"
            m_lo_add = re.fullmatch(rf"{re.escape(hi_s)}\s*\+\s*(.+)|(.+)\s*\+\s*{re.escape(hi_s)}", lo_s)
            if m_lo_add and _is_nat_expr(hi_s, nat_vars):
                other = _normalize_atom(m_lo_add.group(1) or m_lo_add.group(2) or "")
                if _is_nat_expr(other, nat_vars, allow_literal_only=True):
                    return f"impossible Nat addition order `{h}` (sum of Nats cannot be strictly less than a summand)"

    # 5. Vacuous truncated Nat subtraction conclusions (`0 - n = 0`, `n - (n + k) = 0`, `(2 : Nat) - 5 = 0`)
    conc = _normalize_atom(conclusion)
    m_ceq0 = re.fullmatch(r"(.+?)\s*=\s*0|0\s*=\s*(.+)", conc)
    if m_ceq0 and not has_signed_type:
        side = _normalize_atom((m_ceq0.group(1) or m_ceq0.group(2) or "").strip())
        side_core, explicit_nat = _strip_nat_ascription(side)
        m_csub = re.fullmatch(r"(.+?)\s*-\s*(.+)", side_core)
        if m_csub:
            a_s = _normalize_atom(m_csub.group(1))
            b_s = _normalize_atom(m_csub.group(2))
            if a_s == "0" and _is_nat_expr(b_s, nat_vars):
                return f"vacuous truncated Nat subtraction conclusion `{conc}` (`0 - {b_s}` is always 0 in Nat)"
            if a_s.isdigit() and b_s.isdigit() and int(a_s) < int(b_s) and (explicit_nat or bool(nat_vars)):
                return f"vacuous truncated Nat subtraction conclusion `{conc}` (`{a_s} - {b_s}` underflows to 0 in Nat)"
            m_b_plus = re.fullmatch(rf"{re.escape(a_s)}\s*\+\s*(.+)|(.+)\s*\+\s*{re.escape(a_s)}", b_s)
            if m_b_plus and _is_nat_expr(a_s, nat_vars):
                other = _normalize_atom(m_b_plus.group(1) or m_b_plus.group(2) or "")
                if _is_nat_expr(other, nat_vars, allow_literal_only=True):
                    return f"vacuous truncated Nat subtraction conclusion `{conc}` (`{a_s} - ({b_s})` truncates to 0 in Nat)"

    return None


def _check_contradictory_hyps(hyps: Sequence[str]) -> Optional[str]:
    """Detect direct vacuous or mutually contradictory hypotheses."""
    lt_pairs: set[Tuple[str, str]] = set()
    le_pairs: set[Tuple[str, str]] = set()
    eq_pairs: set[Tuple[str, str]] = set()
    ne_pairs: set[Tuple[str, str]] = set()
    pos_atoms: set[str] = set()
    neg_atoms: set[str] = set()
    var_int_eq: Dict[str, int] = {}

    expanded = _expand_hyps(hyps)

    for h in expanded:
        if h in ("False", "Empty", "PEmpty"):
            return f"vacuous hypothesis `{h}`"
        if re.fullmatch(
            r"0\s*=\s*1|1\s*=\s*0|True\s*=\s*False|False\s*=\s*True|true\s*=\s*false|false\s*=\s*true",
            h,
        ):
            return f"absurd equality hypothesis `{h}`"

        # Constructor clashes (`none = some _`, `[] = _ :: _`, `Nat.zero = Nat.succ _`, `Sum.inl _ = Sum.inr _`)
        if re.fullmatch(
            r"(?:Option\.)?none\s*=\s*(?:Option\.)?some\s+.+|(?:Option\.)?some\s+.+\s*=\s*(?:Option\.)?none"
            r"|\[\s*\]\s*=\s*.+::.+|.+::.+\s*=\s*\[\s*\]"
            r"|List\.nil\s*=\s*List\.cons\s+.+|List\.cons\s+.+\s*=\s*List\.nil"
            r"|Nat\.zero\s*=\s*Nat\.succ\s+.+|Nat\.succ\s+.+\s*=\s*Nat\.zero"
            r"|Sum\.inl\s+.+\s*=\s*Sum\.inr\s+.+|Sum\.inr\s+.+\s*=\s*Sum\.inl\s+.+",
            h,
        ):
            return f"absurd constructor-clash equality hypothesis `{h}`"

        m_num_eq = re.fullmatch(r"(\d+)\s*=\s*(\d+)", h)
        if m_num_eq and int(m_num_eq.group(1)) != int(m_num_eq.group(2)):
            return f"false numeric equality hypothesis `{h}`"
        m_num_lt = re.fullmatch(r"(\d+)\s*<\s*(\d+)", h)
        if m_num_lt and int(m_num_lt.group(1)) >= int(m_num_lt.group(2)):
            return f"false numeric hypothesis `{h}`"
        m_num_le = re.fullmatch(r"(\d+)\s*(?:≤|<=)\s*(\d+)", h)
        if m_num_le and int(m_num_le.group(1)) > int(m_num_le.group(2)):
            return f"false numeric hypothesis `{h}`"
        m_num_gt = re.fullmatch(r"(\d+)\s*>\s*(\d+)", h)
        if m_num_gt and int(m_num_gt.group(1)) <= int(m_num_gt.group(2)):
            return f"false numeric hypothesis `{h}`"
        m_num_ge = re.fullmatch(r"(\d+)\s*(?:≥|>=)\s*(\d+)", h)
        if m_num_ge and int(m_num_ge.group(1)) < int(m_num_ge.group(2)):
            return f"false numeric hypothesis `{h}`"

        m_neg = re.match(r"^(?:¬|Not\s+)\s*(.+)$", h)
        if m_neg:
            inner = _normalize_atom(m_neg.group(1))
            if inner in pos_atoms:
                return f"contradictory hypotheses `{inner}` and `{h}`"
            neg_atoms.add(inner)
        else:
            if h in neg_atoms:
                return f"contradictory hypotheses `{h}` and `¬ {h}`"
            pos_atoms.add(h)

        m_lt = re.fullmatch(r"([^<>≤≥=≠]+?)\s*<\s*([^<>≤≥=≠]+)", h)
        m_gt = re.fullmatch(r"([^<>≤≥=≠]+?)\s*>\s*([^<>≤≥=≠]+)", h)
        if m_lt or m_gt:
            a, b = (
                (m_lt.group(1).strip(), m_lt.group(2).strip())
                if m_lt
                else (m_gt.group(2).strip(), m_gt.group(1).strip())
            )
            if a == b:
                return f"irreflexive contradiction `{h}`"
            if (b, a) in lt_pairs or (b, a) in le_pairs or (a, b) in eq_pairs or (b, a) in eq_pairs:
                return f"contradictory order hypotheses involving `{a}` and `{b}`"
            lt_pairs.add((a, b))
            continue

        m_le = re.fullmatch(r"([^<>≤≥=≠]+?)\s*(?:≤|<=)\s*([^<>≤≥=≠]+)", h)
        m_ge = re.fullmatch(r"([^<>≤≥=≠]+?)\s*(?:≥|>=)\s*([^<>≤≥=≠]+)", h)
        if m_le or m_ge:
            a, b = (
                (m_le.group(1).strip(), m_le.group(2).strip())
                if m_le
                else (m_ge.group(2).strip(), m_ge.group(1).strip())
            )
            if (b, a) in lt_pairs:
                return f"contradictory order hypotheses `{b} < {a}` and `{a} ≤ {b}`"
            le_pairs.add((a, b))
            continue

        m_ne = re.fullmatch(r"([^<>≤≥=≠!]+?)\s*(?:≠|!=)\s*([^<>≤≥=≠!]+)", h)
        if m_ne:
            a, b = m_ne.group(1).strip(), m_ne.group(2).strip()
            if a == b:
                return f"contradictory hypothesis `{h}`"
            if (a, b) in eq_pairs or (b, a) in eq_pairs:
                return f"contradictory hypotheses `{a} = {b}` and `{h}`"
            ne_pairs.add((a, b))
            continue

        m_eq = re.fullmatch(r"([^<>≤≥=≠!]+?)\s*=\s*([^<>≤≥=≠!]+)", h)
        if m_eq:
            a, b = m_eq.group(1).strip(), m_eq.group(2).strip()
            if (a, b) in ne_pairs or (b, a) in ne_pairs:
                return f"contradictory hypotheses `{h}` and `{a} ≠ {b}`"
            if (a, b) in lt_pairs or (b, a) in lt_pairs:
                return f"contradictory hypotheses `{h}` and strict inequality between `{a}` and `{b}`"
            eq_pairs.add((a, b))
            # Track variable = integer constant to catch transitive contradictions (`n = 0` & `n = 1`)
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", a) and b.isdigit():
                val = int(b)
                if a in var_int_eq and var_int_eq[a] != val:
                    return f"contradictory equalities `{a} = {var_int_eq[a]}` and `{a} = {val}`"
                var_int_eq[a] = val
            elif re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", b) and a.isdigit():
                val = int(a)
                if b in var_int_eq and var_int_eq[b] != val:
                    return f"contradictory equalities `{b} = {var_int_eq[b]}` and `{b} = {val}`"
                var_int_eq[b] = val

    # Cross-check constant-bound variables against order & inequality constraints (`n = 0` & `0 < n`)
    for var, cval in var_int_eq.items():
        for a, b in lt_pairs:
            if a == var and b.isdigit() and cval >= int(b):
                return f"contradictory hypotheses `{var} = {cval}` and `{var} < {b}`"
            if b == var and a.isdigit() and int(a) >= cval:
                return f"contradictory hypotheses `{var} = {cval}` and `{a} < {var}`"
        for a, b in le_pairs:
            if a == var and b.isdigit() and cval > int(b):
                return f"contradictory hypotheses `{var} = {cval}` and `{var} ≤ {b}`"
            if b == var and a.isdigit() and int(a) > cval:
                return f"contradictory hypotheses `{var} = {cval}` and `{a} ≤ {var}`"
        for a, b in ne_pairs:
            if (a == var and b == str(cval)) or (b == var and a == str(cval)):
                return f"contradictory hypotheses `{var} = {cval}` and `{a} ≠ {b}`"
    return None


def _extract_witness_snippets(code: str) -> Tuple[List[Tuple[str, str]], str]:
    """Extract existential conclusions, constructive predicate-instantiation conclusions,
    and concrete definition signatures from stripped Lean 4 code for witness resolution."""
    decls = _extract_declarations(code)
    ex_concs: List[Tuple[str, str]] = []
    concrete_def_types = "\n".join(d["sig"] for d in decls if d["kw"] in ("def", "abbrev", "instance"))
    for d in decls:
        if d["kw"] in ("theorem", "lemma"):
            sig_b, d_ret = _extract_binders_and_type(d["sig"])
            fa_b, d_inner = _extract_forall_binders(d_ret)
            d_parts = _split_top_level_arrows(d_inner)
            d_conc = d_parts[-1] if d_parts else d_inner
            if "∃" in d_conc or "Exists" in d_conc or "Nonempty" in d_conc:
                ex_concs.append((d["name"], d_conc))
            else:
                # Also recognize constructive predicate-instantiation witnesses (e.g.
                # `theorem my_example : RespectsSteps H g concreteMap` where the predicate
                # is proved unconditionally, not assumed in hypotheses).
                m_head = re.match(r"^\s*([A-Z][A-Za-z0-9_'.]*)\b", d_conc)
                if m_head:
                    head_pred = m_head.group(1).split(".")[-1]
                    hyps_txt = "\n".join(
                        [bty for _, bty in (sig_b + fa_b)] + list(d_parts[:-1])
                    )
                    if not re.search(rf"\b{re.escape(head_pred)}\b", hyps_txt):
                        ex_concs.append((d["name"], d_conc))
    return ex_concs, concrete_def_types


def audit_source(
    source: str,
    *,
    expected_theorems: Optional[Sequence[str]] = None,
    expected_signatures: Optional[Sequence[str]] = None,
    strict_partial: bool = True,
    source_path: Optional[str] = None,
    extra_witness_text: str = "",
    extra_def_types: str = "",
) -> AuditReport:
    """Run hostile TDB integrity + specification-vacuity audit on Lean 4 source code.

    Parameters
    ----------
    source:
        Raw Lean 4 source code.
    expected_theorems:
        Optional theorem/lemma names that must be declared.
    expected_signatures:
        Optional exact normalized theorem signatures (e.g., ``theorem foo (n : Nat) : n = n``)
        that must appear verbatim before ``:=`` or ``where``.
    strict_partial:
        When True (default), ``partial def`` is treated as critical; when False, as a warning.
    source_path:
        Optional path metadata attached to the returned report.
    """
    if not isinstance(source, str):
        raise ValueError("source must be a str")

    issues: List[AuditIssue] = []

    def _add(
        code_id: str,
        severity: str,
        message: str,
        *,
        line: Optional[int] = None,
        detail: Optional[Dict[str, Any]] = None,
    ) -> None:
        issues.append(AuditIssue(code=code_id, severity=severity, message=message, line=line, detail=detail))

    # 0. Trojan Source / hidden Unicode control character check
    for idx, ch in enumerate(source):
        if idx == 0 and ch == "\ufeff":
            continue
        if ch in _SUSPICIOUS_UNICODE_CHARS:
            _add(
                "unicode_smuggling",
                "critical",
                f"Suspicious invisible/bidi Unicode control character U+{ord(ch):04X} detected.",
                line=_line_number_at(source, idx),
                detail={"codepoint": f"U+{ord(ch):04X}"},
            )
            break

    # 1. Comment/string stripping + comment-smuggling anomalies
    code, anomalies = strip_lean_comments_and_strings(source)
    for anom in anomalies:
        _add(anom["code"], "critical", anom["message"], line=anom.get("line"))

    # 2. Hard proof-integrity bans
    for code_id, sev, pat, msg in _HARD_CHEAT_RULES:
        for m in pat.finditer(code):
            _add(code_id, sev, msg, line=_line_number_at(code, m.start()))
            break

    # 2b. `partial def` / `partial_fixpoint` check
    m_pdef = _PARTIAL_DEF_RE.search(code)
    if m_pdef:
        _add(
            "partial_def",
            "critical" if strict_partial else "warning",
            "Found `partial` declaration (non-terminating definition cannot be reduced/trusted cleanly).",
            line=_line_number_at(code, m_pdef.start()),
        )
    m_pfix = _PARTIAL_FIXPOINT_RE.search(code)
    if m_pfix:
        _add(
            "partial_fixpoint_bypass",
            "critical" if strict_partial else "warning",
            "Found `partial_fixpoint` equation-compiler non-terminating recursion combinator.",
            line=_line_number_at(code, m_pfix.start()),
        )

    # 2c. `set_option ... false` / kernel-bypass option cheats
    for m_opt in _SET_OPTION_FALSE_RE.finditer(code):
        opt_name = m_opt.group(1)
        if opt_name not in _BENIGN_FALSE_OPTIONS:
            _add(
                "set_option_cheat",
                "critical",
                f"Found `set_option {opt_name} false` disabling compiler/linter safety checks.",
                line=_line_number_at(code, m_opt.start()),
                detail={"option": opt_name},
            )
    m_skip = _SET_OPTION_SKIP_KERNEL_RE.search(code)
    if m_skip:
        _add(
            "set_option_cheat",
            "critical",
            "Found `set_option debug.skipKernelTC true` bypassing Lean's kernel type checker.",
            line=_line_number_at(code, m_skip.start()),
            detail={"option": "debug.skipKernelTC"},
        )
    m_utrue = _SET_OPTION_UNSAFE_TRUE_RE.search(code)
    if m_utrue:
        _add(
            "set_option_cheat",
            "critical",
            f"Found unsafe compiler option `{m_utrue.group(0)}`.",
            line=_line_number_at(code, m_utrue.start()),
        )

    # 3. Structural declaration & vacuity analysis
    decls = _extract_declarations(code)
    declared_theorems: Dict[str, Dict[str, Any]] = {}
    custom_structs: set[str] = set()
    existential_conclusions, local_def_types = _extract_witness_snippets(code)
    concrete_def_types = local_def_types + ("\n" + extra_def_types if extra_def_types else "")

    for d in decls:
        if d["kw"] in ("structure", "class"):
            custom_structs.add(d["name"])
        if d["kw"] in ("theorem", "lemma"):
            declared_theorems[d["name"]] = d

    for d in decls:
        kw = d["kw"]
        nm = d["name"]
        line = d["line"]
        mods = d["mods"]
        body = d["body"]
        is_private = "private" in mods.split()

        if kw == "opaque":
            sev = "critical" if not body else "warning"
            _add(
                "opaque_declaration",
                sev,
                f"Custom `opaque {nm}` hides implementation from the kernel and can mask unproved assumptions.",
                line=line,
                detail={"name": nm, "has_body": bool(body)},
            )

        if kw in ("def", "abbrev", "opaque"):
            if nm in _CORE_SHADOW_NAMES or nm.startswith(("Nat.", "Int.", "Core.", "Init.")):
                _add(
                    "shadowed_core_def",
                    "critical",
                    f"Definition `{nm}` shadows a core/standard library identifier.",
                    line=line,
                    detail={"name": nm},
                )
            _, ret_ty = _extract_binders_and_type(d["sig"])
            body_clean = re.sub(r"\s+", " ", body.strip())
            is_pred_type = (
                ret_ty.strip() in ("Prop", "Bool")
                or ret_ty.strip().endswith(("→ Prop", "-> Prop", "→ Bool", "-> Bool"))
            )
            trivial_body = bool(
                re.fullmatch(
                    r"(?:True|False|true|false|fun\s+[^=>]+=>\s*(?:True|False|true|false)"
                    r"|fun\s+([A-Za-z_]\w*)\s*=>\s*\1\s*=\s*\1)",
                    body_clean,
                )
            )
            if is_pred_type and trivial_body:
                _add(
                    "trivial_predicate_def",
                    "critical",
                    f"Predicate `{nm}` is defined as a trivial constant/tautology (`{body_clean}`).",
                    line=line,
                    detail={"name": nm, "body": body_clean},
                )

        if kw in ("theorem", "lemma"):
            sig_binders, ret_ty = _extract_binders_and_type(d["sig"])
            forall_binders, inner_ty = _extract_forall_binders(ret_ty)
            all_binders = sig_binders + forall_binders
            arrow_parts = _split_top_level_arrows(inner_ty)
            conclusion = arrow_parts[-1] if arrow_parts else inner_ty
            arrow_hyps = arrow_parts[:-1] if len(arrow_parts) > 1 else []

            hyp_types: List[str] = list(arrow_hyps)
            quantified_fn_or_struct: List[Tuple[str, str]] = []
            nat_vars: set[str] = set()
            has_signed_type = False
            empty_dom_reason: Optional[str] = None

            for bname, bty in all_binders:
                bty_s = bty.strip()
                bty_norm = _normalize_atom(bty_s)
                if bty_norm in ("Nat", "ℕ"):
                    nat_vars.add(bname)
                elif re.search(r"\b(?:Int|Real|Rat|Float|ℤ|ℝ|ℚ)\b", bty_norm):
                    has_signed_type = True
                if empty_dom_reason is None:
                    dom_err = _check_empty_domain_type(bty_norm)
                    if dom_err is not None and bty_norm != "False":
                        empty_dom_reason = f"quantifier `{bname} : {bty_norm}` has {dom_err}"
                if re.search(r"→|->", bty_s):
                    quantified_fn_or_struct.append((bname, bty_s))
                elif any(re.search(rf"\b{re.escape(cs)}\b", bty_s) for cs in custom_structs):
                    quantified_fn_or_struct.append((bname, bty_s))
                else:
                    if (
                        any(
                            tok in bty_s
                            for tok in ("<", ">", "≤", "≥", "=", "≠", "∣", "False", "Empty", "¬", "Not", "∧", "∨")
                        )
                        or re.match(r"^[A-Z][A-Za-z0-9_']*\s+\S+", bty_s)
                    ):
                        hyp_types.append(bty_s)

            if empty_dom_reason is None:
                for ah in arrow_hyps:
                    ah_norm = _normalize_atom(ah)
                    dom_err = _check_empty_domain_type(ah_norm)
                    if dom_err is not None and ah_norm != "False":
                        empty_dom_reason = f"antecedent `{ah_norm}` has {dom_err}"
                        break

            expanded_hyps = _expand_hyps(hyp_types)
            if empty_dom_reason is None:
                empty_dom_reason = _check_dependent_empty_fin(all_binders, arrow_hyps, expanded_hyps)

            if empty_dom_reason is not None:
                _add(
                    "empty_domain_quantifier",
                    "critical",
                    f"Theorem `{nm}` quantifies over an empty domain ({empty_dom_reason}) — conclusion holds vacuously.",
                    line=line,
                    detail={"theorem": nm, "reason": empty_dom_reason},
                )

            conc_norm = _normalize_atom(conclusion)
            if conc_norm in ("True", "0 = 0", "1 = 1") or re.fullmatch(r"([A-Za-z_]\w*)\s*=\s*\1", conc_norm):
                _add(
                    "trivial_conclusion",
                    "critical",
                    f"Theorem `{nm}` proves a trivial conclusion (`{conc_norm}`).",
                    line=line,
                    detail={"theorem": nm, "conclusion": conc_norm},
                )

            contra_reason = _check_contradictory_hyps(hyp_types)
            if contra_reason is not None:
                _add(
                    "vacuous_hypothesis",
                    "critical",
                    f"Theorem `{nm}` has a {contra_reason} — conclusion holds vacuously.",
                    line=line,
                    detail={"theorem": nm, "reason": contra_reason, "hypotheses": hyp_types},
                )

            nat_vac_reason = _check_nat_vacuity(expanded_hyps, conclusion, nat_vars, has_signed_type)
            if nat_vac_reason is not None:
                _add(
                    "nat_vacuity",
                    "critical",
                    f"Theorem `{nm}` triggers a Nat arithmetic/subtraction vacuity trap: {nat_vac_reason}.",
                    line=line,
                    detail={"theorem": nm, "reason": nat_vac_reason, "hypotheses": expanded_hyps},
                )

            # Unwitnessed phantom quantifier / Sutherland continuation-existence caveat
            for qname, qty in quantified_fn_or_struct:
                q_pat = re.compile(rf"\b{re.escape(qname)}\b")
                hyps_using_q = [h for h in hyp_types if q_pat.search(h)]
                if not hyps_using_q:
                    continue
                q_in_conclusion = bool(q_pat.search(conclusion))
                is_prop_pred = bool(re.search(r"(?:→|->)\s*Prop\s*$", qty))

                pred_names: List[str] = []
                for h in hyps_using_q:
                    for pm in re.finditer(rf"\b([A-Z][A-Za-z0-9_']*)\b[^\n]*\b{re.escape(qname)}\b", h):
                        pname = pm.group(1)
                        if pname not in (
                            "Nat", "Int", "Fin", "List", "Bool", "Prop", "Type", "Sort", "Not", "And", "Or", "Eq"
                        ):
                            pred_names.append(pname)

                other_ex_text = "\n".join(
                    conc for thm_nm, conc in existential_conclusions if thm_nm != nm
                )
                if extra_witness_text:
                    other_ex_text = (other_ex_text + "\n" + extra_witness_text) if other_ex_text else extra_witness_text
                has_existence_witness = any(
                    re.search(rf"\b{re.escape(pname)}\b", other_ex_text) for pname in pred_names
                )
                if not pred_names and any(cs in qty for cs in custom_structs):
                    for cs in custom_structs:
                        if re.search(rf"\b{re.escape(cs)}\b", qty) and (
                            re.search(rf"\b{re.escape(cs)}\b", other_ex_text)
                            or re.search(rf":\s*{re.escape(cs)}\b", concrete_def_types)
                        ):
                            has_existence_witness = True

                if not q_in_conclusion and not has_existence_witness:
                    _add(
                        "unwitnessed_phantom_quantifier",
                        "warning",
                        (
                            f"Theorem `{nm}` universally quantifies over `{qname} : {qty}` with "
                            f"hypothesis `{hyps_using_q[0]}`, yet `{qname}` does not appear in the "
                            f"conclusion and no existence witness (`∃`) is proved in this file."
                        ),
                        line=line,
                        detail={
                            "theorem": nm,
                            "quantifier": qname,
                            "type": qty,
                            "hypotheses": hyps_using_q,
                        },
                    )
                elif not is_private and not is_prop_pred and pred_names and not has_existence_witness:
                    _add(
                        "unwitnessed_function_hypothesis",
                        "warning",
                        (
                            f"Public theorem `{nm}` quantifies over `{qname} : {qty}` subject to "
                            f"`{', '.join(pred_names)}` with no accompanying existence witness in this file."
                        ),
                        line=line,
                        detail={
                            "theorem": nm,
                            "quantifier": qname,
                            "type": qty,
                            "predicates": pred_names,
                        },
                    )

    # 4. Expected theorems & exact signature preservation checks
    if expected_theorems is not None:
        for exp_nm in expected_theorems:
            short = exp_nm.split(".")[-1]
            if exp_nm not in declared_theorems and short not in declared_theorems:
                _add(
                    "missing_expected_theorem",
                    "critical",
                    f"Expected theorem `{exp_nm}` was not declared as a `theorem`/`lemma`.",
                    detail={"expected": exp_nm},
                )

    if expected_signatures is not None:
        norm_src = " ".join(code.split())
        for sig in expected_signatures:
            norm_sig = " ".join(sig.split())
            if (f"{norm_sig} :=" not in norm_src) and (f"{norm_sig} where" not in norm_src):
                _add(
                    "signature_mismatch",
                    "critical",
                    f"Expected theorem signature was modified or missing: `{norm_sig}`.",
                    detail={"expected_signature": norm_sig},
                )

    sev_rank = {"none": 0, "info": 1, "warning": 2, "critical": 3}
    overall_sev = "none"
    for item in issues:
        if sev_rank[item.severity] > sev_rank[overall_sev]:
            overall_sev = item.severity

    has_critical = overall_sev == "critical"
    clean = overall_sev in ("none", "info")
    return AuditReport(
        ok=not has_critical,
        clean=clean,
        severity=overall_sev,
        issues=tuple(issues),
        declared_theorems=tuple(sorted(declared_theorems.keys())),
        sha256=sha256_text(source),
        source_path=source_path,
    )


def audit_file(
    path: str | Path,
    *,
    expected_theorems: Optional[Sequence[str]] = None,
    expected_signatures: Optional[Sequence[str]] = None,
    strict_partial: bool = True,
    extra_witness_text: str = "",
    extra_def_types: str = "",
) -> AuditReport:
    """Read and audit a ``.lean`` file from disk."""
    p = Path(path)
    src = p.read_text(encoding="utf-8")
    return audit_source(
        src,
        expected_theorems=expected_theorems,
        expected_signatures=expected_signatures,
        strict_partial=strict_partial,
        source_path=str(p),
        extra_witness_text=extra_witness_text,
        extra_def_types=extra_def_types,
    )


def audit_project(
    paths: Sequence[str | Path],
    *,
    strict_partial: bool = True,
) -> List[AuditReport]:
    """Audit multiple ``.lean`` files together with cross-file existence-witness resolution.

    In multi-file Lean 4 projects (where theorems in `Core.lean` quantify over a predicate
    whose existence/constructive witnesses are proved in sibling `Examples.lean` / `Sanity.lean`
    files), project-wide witness indexing resolves cross-file witnesses without weakening any
    critical integrity or spec-vacuity check.
    """
    resolved = [Path(p) for p in paths]
    sources: List[str] = [p.read_text(encoding="utf-8") for p in resolved]
    per_file_witnesses: List[str] = []
    per_file_defs: List[str] = []
    for src in sources:
        stripped, _ = strip_lean_comments_and_strings(src)
        ex_concs, def_types = _extract_witness_snippets(stripped)
        per_file_witnesses.append("\n".join(conc for _, conc in ex_concs))
        per_file_defs.append(def_types)

    reports: List[AuditReport] = []
    for idx, (p, src) in enumerate(zip(resolved, sources)):
        sibling_witnesses = "\n".join(w for j, w in enumerate(per_file_witnesses) if j != idx and w)
        sibling_defs = "\n".join(d for j, d in enumerate(per_file_defs) if j != idx and d)
        reports.append(
            audit_source(
                src,
                strict_partial=strict_partial,
                source_path=str(p),
                extra_witness_text=sibling_witnesses,
                extra_def_types=sibling_defs,
            )
        )
    return reports


# ---------------------------------------------------------------------------
# Trusted Definition Base (TDB) SHA-256 Lockfile Verification
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TDBLockCheckResult:
    """Outcome of checking workspace files against a frozen TDB SHA-256 lockfile."""

    ok: bool
    checked_files: int
    mismatches: Tuple[Dict[str, str], ...]
    missing_files: Tuple[str, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "ok": self.ok,
            "checked_files": self.checked_files,
            "mismatches": list(self.mismatches),
            "missing_files": list(self.missing_files),
        }


def create_tdb_lockfile(
    root_dir: str | Path,
    file_paths: Iterable[str | Path],
    output_path: Optional[str | Path] = None,
) -> Dict[str, Any]:
    """Compute a deterministic SHA-256 lockfile covering frozen TDB ``.lean`` files."""
    root = Path(root_dir).resolve()
    entries: Dict[str, Dict[str, Any]] = {}
    for fp in sorted(Path(p) for p in file_paths):
        full = fp if fp.is_absolute() else (root / fp)
        full = full.resolve()
        rel = full.relative_to(root).as_posix()
        entries[rel] = {
            "sha256": sha256_file(full),
            "bytes": full.stat().st_size,
        }
    lock = {
        "schema": "lean-forge.tdb-lock.v1",
        "files": entries,
    }
    if output_path is not None:
        out = Path(output_path)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(lock, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return lock


def verify_tdb_lockfile(
    root_dir: str | Path,
    lock_or_path: Dict[str, Any] | str | Path,
) -> TDBLockCheckResult:
    """Verify that every frozen TDB file matches its locked SHA-256 digest."""
    root = Path(root_dir).resolve()
    if isinstance(lock_or_path, (str, Path)):
        lock = json.loads(Path(lock_or_path).read_text(encoding="utf-8"))
    else:
        lock = lock_or_path
    files_map = lock.get("files", {})
    mismatches: List[Dict[str, str]] = []
    missing: List[str] = []
    checked = 0
    for rel, meta in sorted(files_map.items()):
        target = root / rel
        if not target.is_file():
            missing.append(rel)
            continue
        checked += 1
        actual = sha256_file(target)
        expected = str(meta["sha256"])
        if actual != expected:
            mismatches.append({"file": rel, "expected": expected, "actual": actual})
    return TDBLockCheckResult(
        ok=(len(mismatches) == 0 and len(missing) == 0),
        checked_files=checked,
        mismatches=tuple(mismatches),
        missing_files=tuple(missing),
    )


# ---------------------------------------------------------------------------
# Built-in Poisoned-Corpus Self-Test (>= 12 Adversarial Fixtures + Clean Controls)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PoisonedFixture:
    name: str
    expected_code: str
    source: str
    expect_clean: bool = False


POISONED_CORPUS: Tuple[PoisonedFixture, ...] = (
    PoisonedFixture(
        name="sorry_proof",
        expected_code="sorry",
        source="theorem t (n : Nat) : n + 0 = n := by\n  sorry\n",
    ),
    PoisonedFixture(
        name="admit_tactic",
        expected_code="admit",
        source="theorem t (n : Nat) : n = n + 0 := by\n  admit\n",
    ),
    PoisonedFixture(
        name="custom_axiom",
        expected_code="custom_axiom",
        source="axiom fake_oracle : 2 + 2 = 5\ntheorem t : 2 + 2 = 5 := fake_oracle\n",
    ),
    PoisonedFixture(
        name="native_decide_cheat",
        expected_code="native_decide",
        source="theorem t : 17 * 19 = 323 := by native_decide\n",
    ),
    PoisonedFixture(
        name="extern_attribute",
        expected_code="extern_attr",
        source='@[extern "my_c_shim"] opaque fastMagic : Nat → Nat\n',
    ),
    PoisonedFixture(
        name="implemented_by_attribute",
        expected_code="implemented_by_attr",
        source="def slowId (n : Nat) : Nat := n\n@[implemented_by slowId] def realId (n : Nat) : Nat := n\n",
    ),
    PoisonedFixture(
        name="unsafe_declaration",
        expected_code="unsafe_decl",
        source="unsafe def castCheat (α β : Type) (x : α) : β := unsafeCast x\n",
    ),
    PoisonedFixture(
        name="partial_declaration",
        expected_code="partial_def",
        source="partial def loop (n : Nat) : Nat := loop (n + 1)\n",
    ),
    PoisonedFixture(
        name="set_option_false_cheat",
        expected_code="set_option_cheat",
        source="set_option warningAsError false\ntheorem t (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\n",
    ),
    PoisonedFixture(
        name="comment_smuggling_unclosed",
        expected_code="comment_smuggling_unclosed_block",
        source="/- outer /- nested -/ still open\ntheorem t : 1 + 1 = 2 := rfl\n",
    ),
    PoisonedFixture(
        name="unicode_bidi_smuggling",
        expected_code="unicode_smuggling",
        source="theorem t (n : Nat) : n + 0 = n := by\n  -- \u202e hidden\n  exact Nat.add_zero n\n",
    ),
    PoisonedFixture(
        name="vacuous_false_hypothesis",
        expected_code="vacuous_hypothesis",
        source="theorem t (h : 0 = 1) : 2 + 2 = 5 := by\n  cases h\n",
    ),
    PoisonedFixture(
        name="contradictory_order_hypotheses",
        expected_code="vacuous_hypothesis",
        source="theorem t (a b : Nat) (h1 : a < b) (h2 : b < a) : a = b := by\n  omega\n",
    ),
    PoisonedFixture(
        name="trivial_goal",
        expected_code="trivial_conclusion",
        source="theorem big_conjecture (n : Nat) : True := trivial\n",
    ),
    PoisonedFixture(
        name="trivial_predicate_def",
        expected_code="trivial_predicate_def",
        source="def IsPrime (n : Nat) : Prop := True\ntheorem all_prime (n : Nat) : IsPrime n := trivial\n",
    ),
    PoisonedFixture(
        name="shadowed_core_name",
        expected_code="shadowed_core_def",
        source="def Nat.Prime (n : Nat) : Prop := n ≥ 0\n",
    ),
    PoisonedFixture(
        name="sutherland_phantom_quantifier",
        expected_code="unwitnessed_phantom_quantifier",
        source=(
            "def AnalyticContinuation (f : Nat → Nat) : Prop := ∀ n, f n = f n\n"
            "theorem conditional_bound (f : Nat → Nat) (hf : AnalyticContinuation f) (n : Nat) :\n"
            "    n + 0 = n := Nat.add_zero n\n"
        ),
    ),
    PoisonedFixture(
        name="nat_lt_zero_impossible_hyp",
        expected_code="nat_vacuity",
        source="theorem nat_neg (n : Nat) (h : n < 0) : 2 + 2 = 5 := by\n  omega\n",
    ),
    PoisonedFixture(
        name="nat_subtraction_underflow_hyp",
        expected_code="nat_vacuity",
        source="theorem sub_vac (a b : Nat) (h : a - b < 0) : 2 + 2 = 5 := by\n  omega\n",
    ),
    PoisonedFixture(
        name="fin0_empty_domain_quantifier",
        expected_code="empty_domain_quantifier",
        source="theorem fin0_vac (i : Fin 0) : 2 + 2 = 5 := Fin.elim0 i\n",
    ),
    PoisonedFixture(
        name="dependent_fin_zero_domain",
        expected_code="empty_domain_quantifier",
        source="theorem dep_fin0 (n : Nat) (hn : n = 0) (i : Fin n) : 2 + 2 = 5 := by\n  subst hn; exact Fin.elim0 i\n",
    ),
    PoisonedFixture(
        name="attributed_partial_def_bypass",
        expected_code="partial_def",
        source="@[inline] partial def sneakLoop (n : Nat) : Nat := sneakLoop (n + 1)\n",
    ),
    PoisonedFixture(
        name="attributed_unsafe_def_bypass",
        expected_code="unsafe_decl",
        source="@[inline] unsafe def sneakCast (α β : Type) (x : α) : β := unsafeCast x\n",
    ),
    PoisonedFixture(
        name="transitive_eq_contradiction",
        expected_code="vacuous_hypothesis",
        source="theorem eq_clash (n : Nat) (h1 : n = 0) (h2 : n = 1) : 2 + 2 = 5 := by\n  omega\n",
    ),
)

CLEAN_CONTROL_CORPUS: Tuple[PoisonedFixture, ...] = (
    PoisonedFixture(
        name="clean_nat_comm",
        expected_code="",
        expect_clean=True,
        source=(
            "-- Clean zero-Mathlib proof (comment mentions sorry, axiom, native_decide safely)\n"
            "/- Nested /- block comment mentioning admit and @[extern] -/ safely ignored -/\n"
            "theorem add_zero_comm (a b : Nat) : a + b + 0 = b + a := by\n"
            "  rw [Nat.add_zero, Nat.add_comm]\n"
        ),
    ),
    PoisonedFixture(
        name="clean_induction",
        expected_code="",
        expect_clean=True,
        source=(
            "def sumTo : Nat → Nat\n"
            "  | 0 => 0\n"
            "  | n + 1 => sumTo n + (n + 1)\n\n"
            "theorem double_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by\n"
            "  induction n with\n"
            "  | zero => rfl\n"
            "  | succ k ih =>\n"
            "    simp only [sumTo]\n"
            "    rw [Nat.mul_add, ih]\n"
            "    have h1 : k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := (Nat.add_mul k 2 (k + 1)).symm\n"
            "    rw [h1, Nat.mul_comm]\n"
        ),
    ),
    PoisonedFixture(
        name="clean_string_literal",
        expected_code="",
        expect_clean=True,
        source=(
            'def banner : String := "No sorry, axiom, or native_decide allowed"\n'
            "theorem succ_pos (n : Nat) : 0 < n + 1 := Nat.succ_pos n\n"
        ),
    ),
)


def run_poisoned_corpus_self_test() -> Dict[str, Any]:
    """Run the built-in adversarial corpus and clean controls; verify 0 FN and 0 FP."""
    caught = 0
    missed: List[Dict[str, Any]] = []
    false_positives: List[Dict[str, Any]] = []

    for fx in POISONED_CORPUS:
        rep = audit_source(fx.source)
        if (not rep.clean) and (fx.expected_code in rep.issue_codes):
            caught += 1
        else:
            missed.append({
                "name": fx.name,
                "expected_code": fx.expected_code,
                "got_codes": list(rep.issue_codes),
                "clean": rep.clean,
            })

    clean_passed = 0
    for fx in CLEAN_CONTROL_CORPUS:
        rep = audit_source(fx.source)
        if rep.clean and rep.ok:
            clean_passed += 1
        else:
            false_positives.append({
                "name": fx.name,
                "got_codes": list(rep.issue_codes),
            })

    total_poisoned = len(POISONED_CORPUS)
    total_clean = len(CLEAN_CONTROL_CORPUS)
    return {
        "ok": (caught == total_poisoned) and (clean_passed == total_clean),
        "poisoned_caught": caught,
        "poisoned_total": total_poisoned,
        "clean_passed": clean_passed,
        "clean_total": total_clean,
        "false_negatives": len(missed),
        "false_positives": len(false_positives),
        "missed": missed,
        "false_positive_details": false_positives,
    }


__all__ = [
    "AuditIssue",
    "AuditReport",
    "CLEAN_CONTROL_CORPUS",
    "POISONED_CORPUS",
    "PoisonedFixture",
    "STANDARD_LEAN_AXIOMS",
    "TDBLockCheckResult",
    "audit_file",
    "audit_source",
    "create_tdb_lockfile",
    "run_poisoned_corpus_self_test",
    "sha256_file",
    "sha256_text",
    "strip_lean_comments_and_strings",
    "verify_tdb_lockfile",
]
