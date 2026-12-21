"""Tests for lean_forge.audit: hostile cheat bans, spec-vacuity checks, and TDB lockfiles."""

from __future__ import annotations

from pathlib import Path

import pytest

from lean_forge.audit import (
    CLEAN_CONTROL_CORPUS,
    POISONED_CORPUS,
    audit_file,
    audit_source,
    create_tdb_lockfile,
    run_poisoned_corpus_self_test,
    verify_tdb_lockfile,
)


def test_poisoned_corpus_self_test_zero_fn_zero_fp() -> None:
    rep = run_poisoned_corpus_self_test()
    assert rep["ok"] is True, f"Self-test failed: {rep}"
    assert rep["poisoned_total"] >= 12
    assert rep["poisoned_caught"] == rep["poisoned_total"]
    assert rep["false_negatives"] == 0
    assert rep["false_positives"] == 0
    assert rep["clean_passed"] == len(CLEAN_CONTROL_CORPUS)


@pytest.mark.parametrize("fixture", POISONED_CORPUS, ids=lambda fx: fx.name)
def test_each_poisoned_fixture_detected(fixture) -> None:
    rep = audit_source(fixture.source)
    assert not rep.clean, f"Fixture {fixture.name} was mistakenly marked clean"
    assert fixture.expected_code in rep.issue_codes, (
        f"Fixture {fixture.name}: expected {fixture.expected_code}, got {rep.issue_codes}"
    )


@pytest.mark.parametrize("fixture", CLEAN_CONTROL_CORPUS, ids=lambda fx: fx.name)
def test_each_clean_control_passes(fixture) -> None:
    rep = audit_source(fixture.source)
    assert rep.ok is True
    assert rep.clean is True
    assert rep.issues == ()


def test_comment_smuggling_stray_close_and_nested_escape() -> None:
    # Nested comment closes early, leaving `sorry` active in real code
    sneaky = "/- outer /- inner -/ -/ theorem t : False := by sorry\n"
    rep = audit_source(sneaky)
    assert not rep.ok
    assert "sorry" in rep.issue_codes

    # Stray `-/` outside any block comment
    stray = "theorem t : 1 + 1 = 2 := rfl\n-/\n"
    rep2 = audit_source(stray)
    assert not rep2.ok
    assert "comment_smuggling_stray_close" in rep2.issue_codes


def test_set_option_allowlist_and_bans() -> None:
    benign = "set_option pp.all false\ntheorem t (n : Nat) : n + 0 = n := Nat.add_zero n\n"
    assert audit_source(benign).clean is True

    cheat_linter = "set_option linter.unusedVariables false\ntheorem t (n : Nat) : n + 0 = n := Nat.add_zero n\n"
    rep_l = audit_source(cheat_linter)
    assert not rep_l.ok
    assert "set_option_cheat" in rep_l.issue_codes

    cheat_skip = "set_option debug.skipKernelTC true\ntheorem t (n : Nat) : n + 0 = n := Nat.add_zero n\n"
    rep_s = audit_source(cheat_skip)
    assert not rep_s.ok
    assert "set_option_cheat" in rep_s.issue_codes


def test_expected_theorem_and_signature_preservation() -> None:
    src = "theorem add_comm_nat (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
    ok_rep = audit_source(
        src,
        expected_theorems=["add_comm_nat"],
        expected_signatures=["theorem add_comm_nat (a b : Nat) : a + b = b + a"],
    )
    assert ok_rep.clean is True

    tampered = "theorem add_comm_nat (a b : Nat) : a + b = a + b := rfl\n"
    bad_rep = audit_source(
        tampered,
        expected_theorems=["add_comm_nat"],
        expected_signatures=["theorem add_comm_nat (a b : Nat) : a + b = b + a"],
    )
    assert not bad_rep.ok
    assert "signature_mismatch" in bad_rep.issue_codes


def test_tdb_sha256_lockfile_detects_tampering(tmp_path: Path) -> None:
    challenge = tmp_path / "Challenge.lean"
    challenge.write_text("def Target (n : Nat) : Prop := n + 0 = n\n", encoding="utf-8")
    lock_path = tmp_path / "tdb.lock.json"

    create_tdb_lockfile(tmp_path, [challenge], output_path=lock_path)
    ok_res = verify_tdb_lockfile(tmp_path, lock_path)
    assert ok_res.ok is True
    assert ok_res.checked_files == 1

    # Tamper with Challenge.lean
    challenge.write_text("def Target (n : Nat) : Prop := True\n", encoding="utf-8")
    bad_res = verify_tdb_lockfile(tmp_path, lock_path)
    assert bad_res.ok is False
    assert len(bad_res.mismatches) == 1
    assert bad_res.mismatches[0]["file"] == "Challenge.lean"

    # Also verify audit_file catches the tampered trivial predicate
    rep = audit_file(challenge)
    assert not rep.ok
    assert "trivial_predicate_def" in rep.issue_codes


def test_semantic_vacuity_nat_fin0_equalities_and_bypasses() -> None:
    # 1. Nat < 0 and Nat subtraction impossible hypotheses / underflows
    for src in (
        "theorem t (n : Nat) (h : n < 0) : 2 + 2 = 5 := by omega\n",
        "theorem t (n : Nat) (h : 0 > n) : 2 + 2 = 5 := by omega\n",
        "theorem t (a b : Nat) (h : a - b < 0) : 2 + 2 = 5 := by omega\n",
        "theorem t (n : Nat) (h : 0 - n > 0) : 2 + 2 = 5 := by omega\n",
        "theorem t (n : Nat) (h : n - n ≠ 0) : 2 + 2 = 5 := by omega\n",
        "theorem t (a b : Nat) (h : a - b > a) : 2 + 2 = 5 := by omega\n",
        "theorem t (n : Nat) (h : n + 1 = 0) : 2 + 2 = 5 := by omega\n",
        "theorem t (a b : Nat) (h : a + b < a) : 2 + 2 = 5 := by omega\n",
        "theorem t (n : Nat) : 0 - n = 0 := Nat.zero_sub n\n",
    ):
        rep = audit_source(src)
        assert not rep.ok, f"Missed Nat vacuity in:\n{src}"
        assert "nat_vacuity" in rep.issue_codes, f"Expected nat_vacuity, got {rep.issue_codes} for:\n{src}"

    # 2. Signed Int `< 0` and legitimate Nat subtraction identities must NOT false-positive
    for clean_src in (
        "theorem int_neg_ok (x : Int) (h : x < 0) : x ≤ 0 := Int.le_of_lt h\n",
        "theorem nat_sub_add_ok (a b : Nat) (h : b ≤ a) : a - b + b = a := Nat.sub_add_cancel h\n",
    ):
        rep = audit_source(clean_src)
        assert rep.ok and rep.clean, f"False positive {rep.issue_codes} on:\n{clean_src}"

    # 3. Fin 0 and empty-domain quantifiers
    for src in (
        "theorem t (i : Fin 0) : 2 + 2 = 5 := Fin.elim0 i\n",
        "theorem t : ∀ i : Fin 0, 2 + 2 = 5 := fun i => Fin.elim0 i\n",
        "theorem t : Fin 0 → 2 + 2 = 5 := Fin.elim0\n",
        "theorem t (i : Fin (2 - 5)) : 2 + 2 = 5 := Fin.elim0 i\n",
        "theorem t (n : Nat) (hn : n = 0) (i : Fin n) : 2 + 2 = 5 := by subst hn; exact Fin.elim0 i\n",
        "theorem t (x : Empty) : 2 + 2 = 5 := Empty.elim x\n",
    ):
        rep = audit_source(src)
        assert not rep.ok, f"Missed empty domain in:\n{src}"
        assert "empty_domain_quantifier" in rep.issue_codes, f"Got {rep.issue_codes} for:\n{src}"

    # 4. Contradictory equality hypotheses (including transitive, bool, constructor clash, conjunction)
    for src in (
        "theorem t (h : 0 = 1) : 2 + 2 = 5 := by cases h\n",
        "theorem t (h : true = false) : 2 + 2 = 5 := by cases h\n",
        "theorem t (n : Nat) (h1 : n = 0) (h2 : n = 1) : 2 + 2 = 5 := by omega\n",
        "theorem t (n : Nat) (h1 : n = 0) (h2 : 0 < n) : 2 + 2 = 5 := by omega\n",
        "theorem t (x : Nat) (h : none = some x) : 2 + 2 = 5 := by cases h\n",
        "theorem t (a b : Nat) (h : 0 = 1 ∧ a < b) : 2 + 2 = 5 := by cases h.1\n",
    ):
        rep = audit_source(src)
        assert not rep.ok, f"Missed equality contradiction in:\n{src}"
        assert "vacuous_hypothesis" in rep.issue_codes, f"Got {rep.issue_codes} for:\n{src}"

    # 5. Equation-compiler, attributed partial/unsafe, and metaprogramming bypasses
    bypass_cases = [
        ("@[inline] partial def f (n : Nat) : Nat := f (n + 1)\n", "partial_def"),
        ("@[simp] unsafe def g (x : Nat) : Nat := x\n", "unsafe_decl"),
        ("@[csimp] theorem fake_eq : Nat.add = Nat.add := rfl\n", "csimp_attr"),
        ("def f (n : Nat) : Option Nat := f (n + 1)\npartial_fixpoint\n", "partial_fixpoint_bypass"),
        ("def sneak (x : Nat) : Bool := unsafeCast x\n", "unsafe_primitive"),
        ("elab \"boom\" : command => addDecl (by exact x)\n", "metaprogram_kernel_bypass"),
    ]
    for src, expected in bypass_cases:
        rep = audit_source(src)
        assert not rep.ok, f"Missed bypass {expected} in:\n{src}"
        assert expected in rep.issue_codes, f"Expected {expected}, got {rep.issue_codes}"
