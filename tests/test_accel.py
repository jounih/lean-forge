"""Tests for lean_forge.accel: MacroPrefixTrie and RewriteEGraph (including live Lean calc check)."""

from __future__ import annotations

import pytest

from lean_forge.accel import (
    App,
    Const,
    Lam,
    MacroPrefixTrie,
    RewriteEGraph,
    Var,
    anonymize_theorem_signature,
    beta_nf,
    binop,
    normalize_goal_signature,
    standard_nat_algebra_rules,
)
from lean_forge.verify import LeanVerifier, resolve_lean_binaries


def test_macro_prefix_trie_goal_caching_and_ranking() -> None:
    trie = MacroPrefixTrie(active_identifiers=["macro_add_comm", "macro_add_assoc", "macro_mul_one"])
    assert trie.is_valid_identifier_prefix("macro_add_") is True
    assert trie.is_valid_identifier_prefix("macro_bogus") is False
    assert trie.complete_identifier("macro_add_") == ["macro_add_assoc", "macro_add_comm"]

    # Binder alpha-invariance: (x y) vs (a b) share identical normalized skeleton
    assert normalize_goal_signature("forall (x y : Nat), x + y = y + x") == normalize_goal_signature(
        "forall (a b : Nat), a + b = b + a"
    )
    assert anonymize_theorem_signature("theorem secret_lemma_42 (n : Nat) : n = n") == (
        "theorem goal (n : Nat) : n = n"
    )

    trie.record("forall (x y : Nat), x + y = y + x", "rw [Nat.add_comm]", elapsed_ms=5.0, theorem_name="t1")
    trie.record("forall (x y : Nat), x + y = y + x", "rw [Nat.add_comm]", elapsed_ms=4.0, theorem_name="t2")
    trie.record("forall (x y : Nat), x + y = y + x", "simp [Nat.add_comm]\nomega", elapsed_ms=15.0, theorem_name="t3")

    hits = trie.lookup("forall (a b : Nat), a + b = b + a", top_k=2)
    assert len(hits) == 2
    assert hits[0][0].tactic_prefix == "rw [Nat.add_comm]"
    assert hits[0][0].success_count == 2

    # Round-trip JSON serialization
    restored = MacroPrefixTrie.from_dict(trie.to_dict())
    assert restored.n_cached_entries == trie.n_cached_entries
    assert restored.complete_identifier("macro_mul") == ["macro_mul_one"]
    hits2 = restored.lookup("forall (p q : Nat), p + q = q + p", top_k=1)
    assert hits2[0][0].tactic_prefix == "rw [Nat.add_comm]"


def test_rewrite_egraph_beta_nf_and_algebraic_saturation() -> None:
    # Beta normalization: (fun x => x + 0) a -> a + 0
    x, a, b = Var("x"), Var("a"), Var("b")
    redex = App("@", (Lam("x", binop("+", x, Const("0"))), a))
    assert beta_nf(redex) == binop("+", a, Const("0"))

    eg = RewriteEGraph(standard_nat_algebra_rules())
    lhs = binop("+", redex, b)
    rhs = binop("+", b, a)
    eg.add(lhs)
    eg.add(rhs)
    stats = eg.saturate(max_iters=3, max_nodes=400)
    assert stats["merges"] > 0
    assert eg.are_equivalent(lhs, rhs) is True

    # Minimum-size extraction simplifies (a + 0) * 1 -> a
    bloated = binop("*", binop("+", a, Const("0")), Const("1"))
    eg.add(bloated)
    eg.saturate(max_iters=3, max_nodes=600)
    assert eg.extract_best(bloated) == a

    # Emit clean Lean 4 rw & calc hints
    lhs_clean = binop("+", binop("+", a, Const("0")), b)
    rw_hint = eg.emit_lean_rw_hint(lhs_clean, rhs)
    calc_hint = eg.emit_lean_calc(lhs_clean, rhs)
    assert rw_hint is not None and "Nat.add_zero" in rw_hint and "Nat.add_comm" in rw_hint
    assert calc_hint is not None and calc_hint.startswith("calc\n")

    # If Lean 4 is available, verify BOTH the generated rw_hint AND calc_hint directly in Lean!
    lean_bin, _ = resolve_lean_binaries()
    if lean_bin is not None:
        calc_indented = "\n".join(f"  {ln}" for ln in calc_hint.splitlines())
        src = (
            "prelude\n"
            "import Init.Data.Nat.Basic\n"
            "import Init.Data.Nat.Lemmas\n"
            f"theorem eg_rw_verified (a b : Nat) : (a + 0) + b = b + a := by\n  {rw_hint}\n\n"
            f"theorem eg_calc_verified (a b : Nat) : (a + 0) + b = b + a := by\n{calc_indented}\n"
        )
        res = LeanVerifier(strict_warnings=True, run_leanchecker=True, check_axioms=True).verify_source(src)
        assert res.ok is True, f"E-graph hint failed Lean verification: {res.errors}\n{src}"
