"""Unit and live Lean 4 tests for the Golden-Library Faithfulness Collimator."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from lean_forge.cli import main as cli_main
from lean_forge.golden_collimator import (
    FaithfulnessWeights,
    ModuleFaithfulnessInput,
    StatementLock,
    audit_witnesses,
    compute_faithfulness_graph,
    extract_statement_signatures,
    generate_hypothesis_mutants,
    run_collimator,
    verify_statement_lock,
)
from lean_forge.mcp_server import call_tool
from lean_forge.verify import resolve_lean_binaries

LEAN_BIN, _ = resolve_lean_binaries()


# ---------------------------------------------------------------------------
# 1. Statement-Signature Lock Tests
# ---------------------------------------------------------------------------


SAMPLE_SPEC_V1 = """
namespace DemoLib

/-- Strictly positive gap predicate. -/
public def StrictGap (a b : Nat) : Prop :=
  a + 1 < b

public structure OrderedPair where
  lo : Nat
  hi : Nat
  valid : lo < hi

public inductive Parity
  | even
  | odd

@[simp]
public theorem gap_implies_lt (a b : Nat) (h : StrictGap a b) :
    let d := b - a
    a < b ∧ 1 < d := by
  dsimp [StrictGap] at h
  omega

public theorem pattern_thm : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => by simp

end DemoLib
"""

SAMPLE_SPEC_REFACTORED_PROOF = SAMPLE_SPEC_V1.replace(
    "dsimp [StrictGap] at h\n  omega",
    "unfold StrictGap at h\n  constructor <;> omega",
).replace(
    "| n + 1 => by simp",
    "| n + 1 => congrArg Nat.succ (pattern_thm n)",
)


def test_statement_lock_ignores_proof_refactor_and_catches_drift(tmp_path: Path) -> None:
    sigs = extract_statement_signatures(SAMPLE_SPEC_V1)
    by_name = {s.name: s for s in sigs}
    assert {
        "DemoLib.StrictGap",
        "DemoLib.OrderedPair",
        "DemoLib.Parity",
        "DemoLib.gap_implies_lt",
        "DemoLib.pattern_thm",
    }.issubset(by_name.keys())
    # Ensure `let d := b - a` inside return type was preserved inside theorem header!
    assert "let d := b - a" in by_name["DemoLib.gap_implies_lt"].header
    assert "a < b ∧ 1 < d" in by_name["DemoLib.gap_implies_lt"].header
    # Ensure equation-compiler pattern arm was split cleanly out of header!
    assert "| 0 =>" not in by_name["DemoLib.pattern_thm"].header
    assert "∀ n : Nat, n + 0 = n" in by_name["DemoLib.pattern_thm"].header

    lock = StatementLock.from_source(SAMPLE_SPEC_V1, source_key="Demo.lean")
    lock_file = tmp_path / "statement.lock.json"
    lock.save(lock_file)
    reloaded = StatementLock.load(lock_file)
    assert reloaded.total_declarations == lock.total_declarations

    # Refactoring proofs must produce ZERO drift
    ok_diff = verify_statement_lock(reloaded, SAMPLE_SPEC_REFACTORED_PROOF)
    assert ok_diff.ok is True
    assert ok_diff.drifted == ()
    assert ok_diff.missing == ()

    # Proof-time drift in theorem hypothesis/conclusion caught with exact diff
    drifted_thm = SAMPLE_SPEC_V1.replace("a < b ∧ 1 < d", "a ≤ b ∧ 1 < d")
    d1 = verify_statement_lock(reloaded, drifted_thm)
    assert d1.ok is False
    assert len(d1.drifted) == 1
    assert d1.drifted[0].name == "DemoLib.gap_implies_lt"
    assert "-public theorem" in d1.drifted[0].diff
    assert "+public theorem" in d1.drifted[0].diff

    # Proof-time drift in `def` body caught immediately
    drifted_def = SAMPLE_SPEC_V1.replace("a + 1 < b", "a < b")
    d2 = verify_statement_lock(reloaded, drifted_def)
    assert d2.ok is False
    assert any(dr.name == "DemoLib.StrictGap" for dr in d2.drifted)

    # Proof-time drift in `structure` field caught immediately
    drifted_struct = SAMPLE_SPEC_V1.replace("valid : lo < hi", "valid : True")
    d3 = verify_statement_lock(reloaded, drifted_struct)
    assert d3.ok is False
    assert any(dr.name == "DemoLib.OrderedPair" for dr in d3.drifted)

    # Deleting a locked declaration is caught as missing
    deleted_decl = SAMPLE_SPEC_V1.split("public theorem pattern_thm")[0] + "\nend DemoLib\n"
    d4 = verify_statement_lock(reloaded, deleted_decl)
    assert d4.ok is False
    assert "DemoLib.pattern_thm" in d4.missing

    # Adding a helper lemma is allowed by default, rejected under strict_added (allow_added=False)
    with_helper = SAMPLE_SPEC_V1.replace(
        "end DemoLib",
        "lemma helper_extra (n : Nat) : n = n := rfl\nend DemoLib",
    )
    assert verify_statement_lock(reloaded, with_helper, allow_added=True).ok is True
    d5 = verify_statement_lock(reloaded, with_helper, allow_added=False)
    assert d5.ok is False
    assert "DemoLib.helper_extra" in d5.added


# ---------------------------------------------------------------------------
# 2. Planted-Mutant Collimator Tests (Unit + Live Lean 4)
# ---------------------------------------------------------------------------


def test_generate_hypothesis_mutants_operators_and_comment_safety() -> None:
    src = """
-- Comment containing a < b and (h : x = 0) should never be mutated!
def StrictGap (a b : Nat) : Prop := a + 1 < b

structure PosPair where
  lo : Nat
  hi : Nat
  ok : lo < hi

theorem check_gap (a b : Nat) (h : a + 1 < b) (hpos : 0 < a) : a < b := by
  omega
"""
    muts = generate_hypothesis_mutants(src, max_mutants=30)
    ops = {m.operator for m in muts}
    assert "drop_hypothesis" in ops
    assert "flip_relation" in ops
    assert "mutate_def_clause" in ops
    # Every mutant preserves the comment verbatim
    for m in muts:
        assert "-- Comment containing a < b and (h : x = 0) should never be mutated!" in m.mutated_source
        assert m.mutated_source != src


_LIVE_TARGET_DEF = """prelude
import Init.Data.Nat.Basic
import Init.Data.Nat.Lemmas

def StrictGap (a b : Nat) : Prop := a + 1 < b

structure PosSpan where
  lo : Nat
  hi : Nat
  valid : lo + 1 < hi
"""

_LIVE_STRONG_HARNESS = """
-- Concrete positive & negative non-degenerate witnesses that collimate `StrictGap` and `PosSpan`
theorem witness_gap_positive : StrictGap 2 5 := by
  dsimp [StrictGap]
  decide

theorem witness_gap_boundary_rejected : ¬ StrictGap 2 3 := by
  dsimp [StrictGap]
  decide

theorem witness_gap_tight_rejected : ¬ StrictGap 3 4 := by
  dsimp [StrictGap]
  decide

theorem witness_gap_equal_rejected : ¬ StrictGap 2 2 := by
  dsimp [StrictGap]
  decide

def witness_pos_span : PosSpan where
  lo := 2
  hi := 5
  valid := by decide

theorem witness_pos_span_strict (p : PosSpan) : p.lo + 1 < p.hi := p.valid
"""

_LIVE_WEAK_HARNESS = """
-- Deliberately weak harness: only checks one positive example, never checks boundary rejection!
theorem weak_positive : StrictGap 2 10 := by
  dsimp [StrictGap]
  decide
"""


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_collimator_kills_all_planted_mutants_with_strong_harness() -> None:
    rep = run_collimator(
        _LIVE_TARGET_DEF,
        harness_source=_LIVE_STRONG_HARNESS,
        target_decls=["StrictGap", "PosSpan"],
        operators=["flip_relation", "mutate_def_clause"],
        max_mutants=10,
        max_workers=2,
        timeout_s=60.0,
    )
    assert rep.canonical_passed is True, f"Canonical failed: {rep.canonical_error}"
    assert rep.total_mutants >= 4
    assert rep.mutants_killed == rep.total_mutants, (
        f"Expected all mutants killed, survived: {[s.to_dict() for s in rep.surviving_mutants]}"
    )
    assert rep.mutation_score == 1.0
    assert rep.ok is True


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_collimator_exposes_surviving_mutant_on_weak_harness() -> None:
    rep = run_collimator(
        _LIVE_TARGET_DEF,
        harness_source=_LIVE_WEAK_HARNESS,
        target_decls=["StrictGap"],
        operators=["flip_relation", "mutate_def_clause"],
        max_mutants=6,
        max_workers=2,
        timeout_s=60.0,
    )
    assert rep.canonical_passed is True
    assert rep.total_mutants >= 3
    # Weak harness misses `a + 1 ≤ b` and `True`!
    assert rep.mutants_survived >= 1
    assert rep.mutation_score < 1.0
    assert rep.ok is False


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_collimator_separate_harness_olean_mode() -> None:
    target = """prelude
import Init.Data.Nat.Basic
def StrictGap (a b : Nat) : Prop := a + 1 < b
"""
    harness = """prelude
import Init.Data.Nat.Basic
import DemoGap
theorem ok_pos : StrictGap 2 5 := by dsimp [StrictGap]; decide
theorem ok_neg : ¬ StrictGap 2 3 := by dsimp [StrictGap]; decide
"""
    rep = run_collimator(
        target,
        harness_source=harness,
        target_decls=["StrictGap"],
        operators=["flip_relation", "mutate_def_clause"],
        max_mutants=4,
        max_workers=2,
        separate_harness=True,
        module_name="DemoGap",
        timeout_s=60.0,
    )
    assert rep.canonical_passed is True, f"Separate-harness canonical failed: {rep.canonical_error}"
    assert rep.total_mutants >= 2
    assert rep.mutants_killed == rep.total_mutants


# ---------------------------------------------------------------------------
# 3. Non-Degenerate Witness & Degeneracy Auditor Tests
# ---------------------------------------------------------------------------


def test_witness_auditor_flags_degenerate_and_unexercised_hypotheses() -> None:
    src = """
structure MyBox where
  val : Nat
  ok : val = val

def MyBox.zero : MyBox where
  val := 0
  ok := rfl

theorem has_dead_hyp (n : Nat) (h_unused : 2 < n) (h_disc : 3 < n) : n + 0 = n := by
  have _ := h_disc
  exact Nat.add_zero n
"""
    rep = audit_witnesses(src)
    assert rep.ok is False
    codes = {i.code for i in rep.issues}
    assert "degenerate_only_structure_witness" in codes
    assert "unexercised_hypothesis" in codes
    unex_map = {u["hypothesis"]: u["reason"] for u in rep.unexercised_hypotheses}
    assert unex_map["h_unused"] == "unused_in_proof_body"
    assert unex_map["h_disc"] == "discarded_in_have_underscore"


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_witness_auditor_compiles_live_nondegenerate_witness() -> None:
    src = """prelude
import Init.Data.Nat.Basic

structure PosSpan where
  lo : Nat
  hi : Nat
  valid : lo + 1 < hi

theorem span_lt (p : PosSpan) : p.lo < p.hi :=
  Nat.lt_trans (Nat.lt_succ_self p.lo) p.valid
"""
    witness = """
def concrete_span_witness : PosSpan where
  lo := 2
  hi := 5
  valid := by decide

example : concrete_span_witness.lo < concrete_span_witness.hi :=
  span_lt concrete_span_witness
"""
    rep = audit_witnesses(
        src,
        witness_source=witness,
        compile_witness=True,
        timeout_s=60.0,
    )
    assert rep.witness_compiled is True, f"Witness compile failed: {rep.witness_compile_error}"
    assert rep.witness_audit_clean is True
    assert rep.structures_witnessed_nondegenerate == 1
    assert rep.theorems_witnessed_nondegenerate == 1
    assert rep.ok is True


# ---------------------------------------------------------------------------
# 4. Dependency-Capped Faithfulness Graph Tests
# ---------------------------------------------------------------------------


def test_faithfulness_graph_min_capping_bottlenecks_and_zero_proof_bleed() -> None:
    weights = FaithfulnessWeights(tests=0.25, mutants_killed=0.30, audit_clean=0.25, semantic_agreement=0.20)
    modules_a = {
        "CoreDef": ModuleFaithfulnessInput(
            tests_ratio=0.40,
            mutants_killed_ratio=0.50,
            audit_clean_ratio=1.00,
            semantic_agreement_ratio=0.80,
            proof_progress=0.0,
        ),
        "MidLemma": ModuleFaithfulnessInput(
            tests_ratio=0.95,
            mutants_killed_ratio=0.90,
            audit_clean_ratio=1.00,
            semantic_agreement_ratio=0.95,
            proof_progress=0.5,
        ),
        "Pinnacle": ModuleFaithfulnessInput(
            tests_ratio=1.00,
            mutants_killed_ratio=1.00,
            audit_clean_ratio=1.00,
            semantic_agreement_ratio=1.00,
            proof_progress=1.0,
        ),
        "IndependentClean": ModuleFaithfulnessInput(
            tests_ratio=1.00,
            mutants_killed_ratio=1.00,
            audit_clean_ratio=1.00,
            semantic_agreement_ratio=1.00,
            proof_progress=0.0,
        ),
    }
    imports = {
        "CoreDef": [],
        "MidLemma": ["CoreDef"],
        "Pinnacle": ["MidLemma"],
        "IndependentClean": [],
    }
    rep_a = compute_faithfulness_graph(modules_a, imports, weights=weights)
    assert set(rep_a.pinnacles) == {"Pinnacle", "IndependentClean"}

    expected_core = 0.25 * 0.40 + 0.30 * 0.50 + 0.25 * 1.00 + 0.20 * 0.80
    assert abs(rep_a.modules["CoreDef"].local_score - expected_core) < 1e-12
    assert abs(rep_a.modules["Pinnacle"].local_score - 1.0) < 1e-12
    # Transitive cap: Pinnacle must be strictly capped by CoreDef!
    assert abs(rep_a.modules["Pinnacle"].capped_score - expected_core) < 1e-12
    assert rep_a.modules["Pinnacle"].capped_by_dependency is True
    assert rep_a.modules["Pinnacle"].bottlenecks == ("CoreDef",)
    assert rep_a.modules["Pinnacle"].bottleneck_weakest_channels == {"CoreDef": "tests_ratio"}
    assert rep_a.modules["IndependentClean"].capped_score == 1.0
    assert rep_a.modules["IndependentClean"].capped_by_dependency is False

    # Zero cross-channel bleed from proof_progress: flipping every proof_progress changes NOTHING!
    modules_b = {
        k: ModuleFaithfulnessInput(
            tests_ratio=v.tests_ratio,
            mutants_killed_ratio=v.mutants_killed_ratio,
            audit_clean_ratio=v.audit_clean_ratio,
            semantic_agreement_ratio=v.semantic_agreement_ratio,
            proof_progress=1.0 - (v.proof_progress or 0.0),
        )
        for k, v in modules_a.items()
    }
    rep_b = compute_faithfulness_graph(modules_b, imports, weights=weights)
    for mod in modules_a:
        assert rep_a.modules[mod].local_score == rep_b.modules[mod].local_score
        assert rep_a.modules[mod].capped_score == rep_b.modules[mod].capped_score

    # Cycle detection
    with pytest.raises(ValueError, match="Cyclic import"):
        compute_faithfulness_graph(modules_a, {"CoreDef": ["MidLemma"], "MidLemma": ["CoreDef"]})

    # Invalid ratio validation
    with pytest.raises(ValueError):
        ModuleFaithfulnessInput(1.2, 1.0, 1.0, 1.0)


# ---------------------------------------------------------------------------
# 5. CLI & MCP Wiring Tests
# ---------------------------------------------------------------------------


def test_cli_lock_faithfulness_and_mcp_collimator(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    lean_f = tmp_path / "Spec.lean"
    lean_f.write_text(SAMPLE_SPEC_V1, encoding="utf-8")
    lock_json = tmp_path / "spec.lock.json"

    assert cli_main(["lock", str(lean_f), "--create", str(lock_json), "--root", str(tmp_path), "--json"]) == 0
    created = json.loads(capsys.readouterr().out)
    assert created["schema"] == "lean-forge.statement-lock.v1"

    assert cli_main(["lock", str(lean_f), "--verify", str(lock_json), "--root", str(tmp_path), "--json"]) == 0
    verified = json.loads(capsys.readouterr().out)
    assert verified["ok"] is True

    # Introduce drift and verify CLI exits nonzero
    lean_f.write_text(SAMPLE_SPEC_V1.replace("a + 1 < b", "a < b"), encoding="utf-8")
    assert cli_main(["lock", str(lean_f), "--verify", str(lock_json), "--root", str(tmp_path), "--json"]) == 1
    drifted = json.loads(capsys.readouterr().out)
    assert drifted["ok"] is False
    assert drifted["n_drifted"] == 1

    # CLI faithfulness
    faith_json = tmp_path / "faith.json"
    faith_json.write_text(
        json.dumps(
            {
                "modules": {
                    "Base": {
                        "tests_ratio": 0.5,
                        "mutants_killed_ratio": 0.5,
                        "audit_clean_ratio": 1.0,
                        "semantic_agreement_ratio": 0.8,
                        "proof_progress": 1.0,
                    },
                    "Top": {
                        "tests_ratio": 1.0,
                        "mutants_killed_ratio": 1.0,
                        "audit_clean_ratio": 1.0,
                        "semantic_agreement_ratio": 1.0,
                        "proof_progress": 0.0,
                    },
                },
                "imports": {"Base": [], "Top": ["Base"]},
            }
        ),
        encoding="utf-8",
    )
    assert cli_main(["faithfulness", str(faith_json), "--json"]) == 0
    f_out = json.loads(capsys.readouterr().out)
    assert f_out["pinnacles"] == ["Top"]
    assert f_out["pinnacle_summary"]["Top"]["bottlenecks"] == ["Base"]

    # MCP tool round-trip
    mcp_lock = call_tool("lean_forge_collimator", {"mode": "lock", "source": SAMPLE_SPEC_V1})
    mcp_ver = call_tool(
        "lean_forge_collimator",
        {"mode": "verify_lock", "lock": mcp_lock, "source": SAMPLE_SPEC_REFACTORED_PROOF},
    )
    assert mcp_ver["ok"] is True


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_cli_collimator_live(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    t_file = tmp_path / "Target.lean"
    h_file = tmp_path / "Harness.lean"
    t_file.write_text(_LIVE_TARGET_DEF, encoding="utf-8")
    h_file.write_text(_LIVE_STRONG_HARNESS, encoding="utf-8")

    rc = cli_main(
        [
            "collimator",
            str(t_file),
            "--harness",
            str(h_file),
            "--target",
            "StrictGap",
            "--operator",
            "flip_relation",
            "--operator",
            "mutate_def_clause",
            "--max-mutants",
            "4",
            "--workers",
            "2",
            "--witness-audit",
            "--witness-file",
            str(h_file),
            "--json",
        ]
    )
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["ok"] is True
    assert out["collimator"]["mutation_score"] == 1.0
