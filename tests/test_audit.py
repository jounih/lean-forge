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
