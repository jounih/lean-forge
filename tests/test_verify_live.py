"""Live Lean 4 + `leanchecker --fresh` + `#print axioms` + LSP verification tests."""

from __future__ import annotations

from pathlib import Path

import pytest

from lean_forge.verify import (
    LeanVerifier,
    ParallelLeanPool,
    PersistentLeanServer,
    resolve_lean_binaries,
)

LEAN_BIN, LEANCHKR_BIN = resolve_lean_binaries()
pytestmark = pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")

CLEAN_ZERO_MATHLIB_SRC = """prelude
import Init.Data.Nat.Basic
import Init.Data.Nat.Lemmas

namespace LiveTest

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

theorem gauss_sum_twice (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [Nat.mul_add, ih]
    have h : k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := (Nat.add_mul k 2 (k + 1)).symm
    rw [h, Nat.mul_comm]

theorem add_zero_comm (a b : Nat) : a + b + 0 = b + a := by
  rw [Nat.add_zero, Nat.add_comm]

end LiveTest
"""


def test_live_lean_and_leanchecker_fresh_clean_fixture(tmp_path: Path) -> None:
    lean_file = tmp_path / "CleanFixture.lean"
    lean_file.write_text(CLEAN_ZERO_MATHLIB_SRC, encoding="utf-8")

    verifier = LeanVerifier(strict_warnings=True, run_leanchecker=True, check_axioms=True)
    res = verifier.verify_file(lean_file)
    assert res.ok is True, f"Verification failed: {res.errors}\n{res.stderr}"
    assert res.passed_audit is True
    assert res.passed_lean is True
    if LEANCHKR_BIN is not None:
        assert res.passed_leanchecker is True
        assert res.leanchecker_ms > 0.0
    assert res.passed_axioms is True
    assert res.axioms is not None
    assert "LiveTest.gauss_sum_twice" in res.axioms.axioms_by_theorem
    assert "LiveTest.add_zero_comm" in res.axioms.axioms_by_theorem
    assert res.axioms.nonstandard == ()


def test_live_verifier_blocks_poisoned_vacuity_and_cheat_fixtures(tmp_path: Path) -> None:
    verifier = LeanVerifier(strict_warnings=True, run_leanchecker=True, check_axioms=True)

    # 1. Poisoned vacuity fixture (`0 = 1` hypothesis) — valid Lean syntax, caught by hostile auditor!
    vacuous_src = "theorem fake_breakthrough (h : 0 = 1) : 2 + 2 = 5 := by\n  cases h\n"
    res_vac = verifier.verify_source(vacuous_src)
    assert res_vac.ok is False
    assert res_vac.passed_audit is False
    assert res_vac.lean_called is False
    assert "vacuous_hypothesis" in res_vac.audit.issue_codes

    # 2. Poisoned `sorry` fixture — rejected before spawning Lean
    sorry_src = "theorem unfinished (n : Nat) : n + 1 = 1 + n := by\n  sorry\n"
    res_sorry = verifier.verify_source(sorry_src)
    assert res_sorry.ok is False
    assert res_sorry.lean_called is False
    assert "sorry" in res_sorry.audit.issue_codes

    # 3. Genuine Lean type error — passes audit, fails Lean compiler
    bad_proof = "prelude\nimport Init.Data.Nat.Basic\ntheorem wrong_stmt (n : Nat) : n + 1 = n := by\n  rfl\n"
    res_bad = verifier.verify_source(bad_proof)
    assert res_bad.passed_audit is True
    assert res_bad.lean_called is True
    assert res_bad.passed_lean is False
    assert res_bad.ok is False


def test_parallel_lean_pool_verifies_multiple_files(tmp_path: Path) -> None:
    files = []
    for idx in range(3):
        p = tmp_path / f"Mod{idx}.lean"
        p.write_text(
            f"prelude\nimport Init.Data.Nat.Basic\n"
            f"theorem thm_{idx} (n : Nat) : n + {idx} = {idx} + n := Nat.add_comm n {idx}\n",
            encoding="utf-8",
        )
        files.append(p)

    pool = ParallelLeanPool(max_workers=3, strict_warnings=True, run_leanchecker=True, check_axioms=True)
    res_map, wall_ms = pool.verify_files(files)
    assert len(res_map) == 3
    assert wall_ms > 0.0
    for p in files:
        r = res_map[str(p)]
        assert r.ok is True, f"{p.name} failed: {r.errors}"
        if LEANCHKR_BIN is not None:
            assert r.passed_leanchecker is True


def test_persistent_lean_server_incremental_verification() -> None:
    preamble = "def doubleNat (n : Nat) : Nat := n + n\n"
    with PersistentLeanServer(preamble=preamble, warning_as_error=True) as srv:
        assert srv.is_alive
        assert srv.boot_ms > 0.0

        r1 = srv.verify_theorem(
            "t_double",
            "theorem t_double (n : Nat) : doubleNat n = 2 * n",
            "simp [doubleNat, Nat.two_mul]",
        )
        assert r1.ok is True, f"r1 failed: {r1.errors}"

        r2 = srv.verify_theorem(
            "t_comm",
            "theorem t_comm (a b : Nat) : a + b = b + a",
            "exact Nat.add_comm a b",
        )
        assert r2.ok is True, f"r2 failed: {r2.errors}"

        # Cheat rejected before touching LSP
        r3 = srv.verify_theorem(
            "t_cheat",
            "theorem t_cheat (a b : Nat) : a + b = b + a",
            "sorry",
        )
        assert r3.ok is False
        assert r3.lean_called is False
        assert r3.passed_audit is False
    assert not srv.is_alive


def test_anonymous_section_inside_namespace_keeps_qualification() -> None:
    from lean_forge.verify import _extract_qualified_public_theorems

    src = """
namespace Outer.Inner
section
theorem inside_sec : True := trivial
end
theorem after_sec : True := trivial
section Named
theorem inside_named : True := trivial
end Named
end Outer.Inner
theorem top_level : True := trivial
"""
    thms = _extract_qualified_public_theorems(src)
    assert thms == [
        "Outer.Inner.inside_sec",
        "Outer.Inner.after_sec",
        "Outer.Inner.inside_named",
        "top_level",
    ]


def test_cli_accepts_positive_leanchecker_flag() -> None:
    from lean_forge.cli import build_parser

    parser = build_parser()
    ns1 = parser.parse_args(["verify", "--leanchecker", "foo.lean"])
    assert ns1.leanchecker is True
    ns2 = parser.parse_args(["verify", "--no-leanchecker", "foo.lean"])
    assert ns2.leanchecker is False
    ns3 = parser.parse_args(["bundle", "--leanchecker", "."])
    assert ns3.leanchecker is True
