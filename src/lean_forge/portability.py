"""Independent-checker portability auditor for Lean 4 proofs.

Detects five structural proof patterns that pass Lean's default kernel yet cause
independent checkers (such as ``con-leche``, ``con-ron``, ``nanoda``, and
``lean4lean``) to decline a declaration, exhaust per-declaration ``whnfCore``
fuel, overflow a thread stack, or break under identifier renaming:

1. ``reflexive_inductive_decl``: an ``inductive`` declaration with a constructor
   taking a function into the inductive type itself (declined by checkers that
   do not model reflexive inductives; repair via an impredicative least-closed
   predicate encoding).
2. ``name_fragile_ordered_simp``: ``simp``/``simp only`` lists combining
   ``mul_comm`` with ``mul_left_comm`` (or ``add_comm`` with ``add_left_comm``),
   whose normal form depends on declaration-name ordering and breaks on
   renaming (repair via ``ac_rfl``).
3. ``concrete_large_zmod_sum_lambda``: ``Finset.sum`` / ``∑`` over a large
   concrete residue space such as ``Fin k → ZMod n`` (where ``n^k >= 64``) or
   ``ZMod n`` (``n >= 32``), which can trigger beta-unfolding fuel exhaustion
   (repair via a ``_gen`` lemma over an abstract ``[Fintype Z]``).
4. ``tower_unfold_simpa_or_repeat``: ``simpa`` applied to ``^[1]`` /
   ``Function.iterate`` or bare ``repeat' ... apply`` without
   ``with_reducible``, which can unfold inflationary tower definitions or
   ``Nat.mul``/``Nat.pow`` until stack overflow or timeout.
5. ``monolithic_decl_whnf_risk``: very long single theorem/lemma proof blocks
   that risk exhausting per-declaration ``whnfCore`` step budgets (repair by
   extracting intermediate helper lemmas).
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from .audit import sha256_text, strip_lean_comments_and_strings


@dataclass(frozen=True)
class PortabilityIssue:
    """Single independent-checker portability hazard."""

    code: str
    severity: str  # "warning" | "info"
    affected_checkers: Tuple[str, ...]
    message: str
    suggested_fix: str
    line: Optional[int] = None
    detail: Optional[str] = None

    def to_dict(self) -> Dict[str, Any]:
        out: Dict[str, Any] = {
            "code": self.code,
            "severity": self.severity,
            "affected_checkers": list(self.affected_checkers),
            "message": self.message,
            "suggested_fix": self.suggested_fix,
        }
        if self.line is not None:
            out["line"] = self.line
        if self.detail is not None:
            out["detail"] = self.detail
        return out


@dataclass(frozen=True)
class PortabilityReport:
    """Result of auditing a Lean 4 source or file for checker portability."""

    portable: bool
    issues: Tuple[PortabilityIssue, ...]
    sha256: str
    source_path: Optional[str] = None

    @property
    def issue_codes(self) -> Tuple[str, ...]:
        return tuple(i.code for i in self.issues)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "portable": self.portable,
            "n_issues": len(self.issues),
            "sha256": self.sha256,
            "source_path": self.source_path,
            "issues": [i.to_dict() for i in self.issues],
        }


@dataclass(frozen=True)
class PortabilityFixture:
    """Self-test fixture for the independent-checker portability linter."""

    name: str
    source: str
    expected_code: str
    expect_portable: bool = False


_DECL_HEADER_RE = re.compile(
    r"(?m)^(?P<indent>[ \t]*)(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(?P<kw>theorem|lemma|def|abbrev|opaque|axiom|structure|class|inductive|end)\b(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_'.]*))?"
)

_ORDERED_SIMP_RE = re.compile(r"\bsimp(?:\s+only)?\s*\[(?P<args>[^\]]+)\]")
_FIN_ZMOD_RE = re.compile(r"\bFin\s+(?P<k>\d+)\s*(?:→|->)\s*ZMod\s+(?P<n>\d+)\b")
_ZMOD_ONLY_RE = re.compile(r"\bZMod\s+(?P<n>\d+)\b")
_SUM_RE = re.compile(r"(?:\bFinset\.sum\b|∑)")
_SIMPA_ITER_RE = re.compile(r"\bsimpa\b[^\n]*(?:\^\[|Function\.iterate\b)")
_REPEAT_APPLY_RE = re.compile(r"\brepeat'(?=\s|$)[^\n]*\bapply\b")


def _extract_top_level_paren_groups(line: str) -> List[str]:
    """Return all balanced top-level `(...)` substrings in a single line."""
    groups: List[str] = []
    depth = 0
    start = -1
    for idx, ch in enumerate(line):
        if ch == "(":
            if depth == 0:
                start = idx
            depth += 1
        elif ch == ")" and depth > 0:
            depth -= 1
            if depth == 0 and start >= 0:
                groups.append(line[start : idx + 1])
                start = -1
    return groups


def _line_number_at(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def _detect_reflexive_inductives(stripped: str) -> List[PortabilityIssue]:
    issues: List[PortabilityIssue] = []
    matches = list(_DECL_HEADER_RE.finditer(stripped))
    for idx, m in enumerate(matches):
        if m.group("kw") != "inductive":
            continue
        name = m.group("name") or ""
        if not name:
            continue
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(stripped)
        block = stripped[start:end]
        short_name = name.split(".")[-1]
        name_re = re.compile(r"\b" + re.escape(short_name) + r"\b")
        arrow_re = re.compile(r"(?:→|->|∀|\bforall\b)")
        # Inspect each constructor line `| ctor ...` for a binder group whose type
        # contains a function/pi arrow into `short_name` (a reflexive inductive).
        offset = 0
        for raw_line in block.splitlines(keepends=True):
            if raw_line.lstrip().startswith("|"):
                hit_group: Optional[str] = None
                for grp in _extract_top_level_paren_groups(raw_line):
                    # Drop outer parens and optional `name : ` binder prefix
                    inner = grp[1:-1]
                    if ":" in inner:
                        inner_ty = inner.split(":", 1)[1]
                    else:
                        inner_ty = inner
                    if arrow_re.search(inner_ty) and name_re.search(inner_ty):
                        # Confirm `short_name` appears AFTER an arrow (codomain position)
                        first_arrow = arrow_re.search(inner_ty)
                        if first_arrow and name_re.search(inner_ty[first_arrow.end() :]):
                            hit_group = grp
                            break
                if hit_group is not None:
                    issues.append(
                        PortabilityIssue(
                            code="reflexive_inductive_decl",
                            severity="warning",
                            affected_checkers=("con-leche", "con-ron"),
                            message=(
                                f"Inductive declaration `{name}` has a constructor taking a function "
                                "into itself (a reflexive inductive type)."
                            ),
                            suggested_fix=(
                                "Replace the reflexive `inductive` predicate with an impredicative "
                                "least-closed-predicate encoding and prove the constructors and recursor "
                                "as theorems with the original names."
                            ),
                            line=_line_number_at(stripped, start + offset),
                            detail=raw_line.strip()[:160],
                        )
                    )
                    break
            offset += len(raw_line)
    return issues


def _detect_name_fragile_ordered_simp(stripped: str) -> List[PortabilityIssue]:
    issues: List[PortabilityIssue] = []
    for m in _ORDERED_SIMP_RE.finditer(stripped):
        args = m.group("args")
        has_mul_pair = ("mul_comm" in args) and ("mul_left_comm" in args)
        has_add_pair = ("add_comm" in args) and ("add_left_comm" in args)
        if has_mul_pair or has_add_pair:
            issues.append(
                PortabilityIssue(
                    code="name_fragile_ordered_simp",
                    severity="warning",
                    affected_checkers=("lean-rename", "lean4lean", "con-leche"),
                    message=(
                        "Ordered rewriting via `simp` with `*_comm` + `*_left_comm` depends on "
                        "identifier names and can break under renaming or re-export."
                    ),
                    suggested_fix="Expand powers first if needed, then close the AC identity with `ac_rfl`.",
                    line=_line_number_at(stripped, m.start()),
                    detail=m.group(0).strip()[:160],
                )
            )
    return issues


def _detect_concrete_large_zmod_sums(stripped: str) -> List[PortabilityIssue]:
    issues: List[PortabilityIssue] = []
    lines = stripped.splitlines()
    for idx, line in enumerate(lines):
        if not _SUM_RE.search(line):
            continue
        window = "\n".join(lines[max(0, idx - 1) : min(len(lines), idx + 3)])
        hit_fz = _FIN_ZMOD_RE.search(window)
        if hit_fz:
            k = int(hit_fz.group("k"))
            n = int(hit_fz.group("n"))
            if n ** k >= 64:
                issues.append(
                    PortabilityIssue(
                        code="concrete_large_zmod_sum_lambda",
                        severity="warning",
                        affected_checkers=("con-leche", "con-ron"),
                        message=(
                            f"Finite sum over concrete `Fin {k} → ZMod {n}` ({n ** k} elements) "
                            "can force beta-unfolding fuel exhaustion in independent checkers."
                        ),
                        suggested_fix=(
                            "Prove a `_gen` lemma over an abstract `[Fintype Z]` with summand "
                            "functions as parameters, then instantiate at the concrete `ZMod` type."
                        ),
                        line=idx + 1,
                        detail=hit_fz.group(0),
                    )
                )
                continue
        hit_z = _ZMOD_ONLY_RE.search(window)
        if hit_z and int(hit_z.group("n")) >= 32:
            n = int(hit_z.group("n"))
            issues.append(
                PortabilityIssue(
                    code="concrete_large_zmod_sum_lambda",
                    severity="warning",
                    affected_checkers=("con-leche", "con-ron"),
                    message=(
                        f"Finite sum over concrete `ZMod {n}` can trigger beta-unfolding "
                        "fuel exhaustion when compared up to lambda reduction."
                    ),
                    suggested_fix=(
                        "Generalize the sum identity into a `_gen` lemma over an abstract "
                        "`[Fintype Z]` and instantiate by plain substitution."
                    ),
                    line=idx + 1,
                    detail=hit_z.group(0),
                )
            )
    return issues


def _detect_tower_unfold_hazards(stripped: str) -> List[PortabilityIssue]:
    issues: List[PortabilityIssue] = []
    for m in _SIMPA_ITER_RE.finditer(stripped):
        issues.append(
            PortabilityIssue(
                code="tower_unfold_simpa_or_repeat",
                severity="warning",
                affected_checkers=("nanoda", "lean4lean", "con-leche"),
                message=(
                    "`simpa` on `^[...]` / `Function.iterate` can unfold huge recursive tower "
                    "definitions during kernel definitional comparison."
                ),
                suggested_fix=(
                    "Rewrite explicitly with `rw [Function.iterate_one]` or prove the lemma for "
                    "an abstract inflationary function `f` before instantiating."
                ),
                line=_line_number_at(stripped, m.start()),
                detail=m.group(0).strip()[:160],
            )
        )
    for m in _REPEAT_APPLY_RE.finditer(stripped):
        if "with_reducible" in m.group(0):
            continue
        issues.append(
            PortabilityIssue(
                code="tower_unfold_simpa_or_repeat",
                severity="warning",
                affected_checkers=("nanoda", "lean4lean", "con-leche"),
                message=(
                    "`repeat' ... apply` without `with_reducible` can unfold `Nat.mul` / `Nat.pow` "
                    "deeply and overflow independent-checker stacks."
                ),
                suggested_fix=(
                    "Normalize the target syntactically (e.g. via `ring`) and guard `apply` "
                    "steps with `with_reducible`."
                ),
                line=_line_number_at(stripped, m.start()),
                detail=m.group(0).strip()[:160],
            )
        )
    return issues


def _detect_monolithic_decls(stripped: str, max_decl_lines: int = 200) -> List[PortabilityIssue]:
    issues: List[PortabilityIssue] = []
    matches = list(_DECL_HEADER_RE.finditer(stripped))
    for idx, m in enumerate(matches):
        if m.group("kw") not in ("theorem", "lemma"):
            continue
        name = m.group("name") or "<unnamed>"
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(stripped)
        n_lines = stripped[start:end].count("\n") + 1
        if n_lines > max_decl_lines:
            issues.append(
                PortabilityIssue(
                    code="monolithic_decl_whnf_risk",
                    severity="info",
                    affected_checkers=("con-leche", "con-ron"),
                    message=(
                        f"Declaration `{name}` spans {n_lines} lines (> {max_decl_lines}), "
                        "risking per-declaration `whnfCore` fuel exhaustion."
                    ),
                    suggested_fix="Factor intermediate claims into standalone helper lemmas.",
                    line=_line_number_at(stripped, start),
                    detail=f"{name}: {n_lines} lines",
                )
            )
    return issues


def audit_checker_portability_source(
    source: str,
    *,
    source_path: Optional[str] = None,
    max_decl_lines: int = 200,
) -> PortabilityReport:
    """Audit a Lean 4 source string for independent-checker portability hazards."""
    stripped, _ = strip_lean_comments_and_strings(source)
    issues: List[PortabilityIssue] = []
    issues.extend(_detect_reflexive_inductives(stripped))
    issues.extend(_detect_name_fragile_ordered_simp(stripped))
    issues.extend(_detect_concrete_large_zmod_sums(stripped))
    issues.extend(_detect_tower_unfold_hazards(stripped))
    issues.extend(_detect_monolithic_decls(stripped, max_decl_lines=max_decl_lines))
    issues.sort(key=lambda x: (x.line or 0, x.code))
    return PortabilityReport(
        portable=(len(issues) == 0),
        issues=tuple(issues),
        sha256=sha256_text(source),
        source_path=source_path,
    )


def audit_checker_portability_file(
    path: str | Path,
    *,
    max_decl_lines: int = 200,
) -> PortabilityReport:
    """Read and audit a Lean 4 file for independent-checker portability hazards."""
    p = Path(path)
    return audit_checker_portability_source(
        p.read_text(encoding="utf-8", errors="replace"),
        source_path=str(p),
        max_decl_lines=max_decl_lines,
    )


PORTABILITY_CORPUS: Tuple[PortabilityFixture, ...] = (
    PortabilityFixture(
        name="reflexive_inductive_certificate",
        expected_code="reflexive_inductive_decl",
        source=(
            "inductive Cert : Nat → Prop\n"
            "  | base : Cert 0\n"
            "  | localize (f : Fin 4 → Nat) (h : (i : Fin 4) → Cert (f i)) : Cert 1\n"
        ),
    ),
    PortabilityFixture(
        name="name_fragile_ordered_simp_mul",
        expected_code="name_fragile_ordered_simp",
        source=(
            "theorem prod_eq (a b c : Nat) : a * b * c = c * a * b := by\n"
            "  simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]\n"
        ),
    ),
    PortabilityFixture(
        name="concrete_fin3_zmod48_sum",
        expected_code="concrete_large_zmod_sum_lambda",
        source=(
            "theorem theta_sum (w : (Fin 3 → ZMod 48) → Nat) :\n"
            "    Finset.sum Finset.univ (fun c : Fin 3 → ZMod 48 => w c) = 0 := by rfl\n"
        ),
    ),
    PortabilityFixture(
        name="tower_unfold_simpa_iterate",
        expected_code="tower_unfold_simpa_or_repeat",
        source=(
            "theorem step_bound (f : Nat → Nat) (x : Nat) (h : f^[1] x ≤ x + 1) : f x ≤ x + 1 := by\n"
            "  simpa using h (f^[1] x)\n"
        ),
    ),
    PortabilityFixture(
        name="monolithic_huge_theorem",
        expected_code="monolithic_decl_whnf_risk",
        source=(
            "theorem huge_proof (n : Nat) : n = n := by\n"
            + ("  have _h : n = n := rfl\n" * 205)
            + "  rfl\n"
        ),
    ),
)

PORTABILITY_CLEAN_CONTROLS: Tuple[PortabilityFixture, ...] = (
    PortabilityFixture(
        name="impredicative_certificate_clean",
        expected_code="",
        expect_portable=True,
        source=(
            "def CertClosed (P : Nat → Prop) : Prop :=\n"
            "  P 0 ∧ ∀ (f : Fin 4 → Nat), (∀ i, P (f i)) → P 1\n"
            "def Cert (n : Nat) : Prop := ∀ P, CertClosed P → P n\n"
        ),
    ),
    PortabilityFixture(
        name="ac_rfl_clean",
        expected_code="",
        expect_portable=True,
        source=(
            "theorem prod_eq (a b c : Nat) : a * b * c = c * a * b := by\n"
            "  ac_rfl\n"
        ),
    ),
    PortabilityFixture(
        name="abstract_fintype_gen_sum_clean",
        expected_code="",
        expect_portable=True,
        source=(
            "theorem theta_sum_gen {Z : Type} [Fintype Z] (w : Z → Nat) :\n"
            "    Finset.sum Finset.univ (fun c : Z => w c) = Finset.sum Finset.univ w := by\n"
            "  rfl\n"
        ),
    ),
)


def run_checker_portability_self_test() -> Dict[str, Any]:
    """Verify 100% catch on all 5 portability hazards and 0 false positives on clean controls."""
    caught = 0
    missed: List[Dict[str, Any]] = []
    false_positives: List[Dict[str, Any]] = []

    for fx in PORTABILITY_CORPUS:
        rep = audit_checker_portability_source(fx.source)
        if (not rep.portable) and (fx.expected_code in rep.issue_codes):
            caught += 1
        else:
            missed.append({
                "name": fx.name,
                "expected_code": fx.expected_code,
                "got_codes": list(rep.issue_codes),
            })

    clean_passed = 0
    for fx in PORTABILITY_CLEAN_CONTROLS:
        rep = audit_checker_portability_source(fx.source)
        if rep.portable:
            clean_passed += 1
        else:
            false_positives.append({
                "name": fx.name,
                "got_codes": list(rep.issue_codes),
            })

    return {
        "ok": (caught == len(PORTABILITY_CORPUS)) and (clean_passed == len(PORTABILITY_CLEAN_CONTROLS)),
        "hazards_caught": caught,
        "hazards_total": len(PORTABILITY_CORPUS),
        "clean_passed": clean_passed,
        "clean_total": len(PORTABILITY_CLEAN_CONTROLS),
        "false_negatives": len(missed),
        "false_positives": len(false_positives),
        "missed": missed,
        "false_positive_details": false_positives,
    }


__all__ = [
    "PORTABILITY_CLEAN_CONTROLS",
    "PORTABILITY_CORPUS",
    "PortabilityFixture",
    "PortabilityIssue",
    "PortabilityReport",
    "audit_checker_portability_file",
    "audit_checker_portability_source",
    "run_checker_portability_self_test",
]
