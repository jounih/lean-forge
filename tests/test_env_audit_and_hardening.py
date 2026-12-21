"""Adversarial unit + live Lean 4.36/4.37 hardening tests for Environment walking,
fail-closed leanchecker enforcement, multi-file LEAN_PATH bundling, and 2 + 2 = 5 exploits.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from lean_forge.bundle import bundle_directory, verify_manifest
from lean_forge.env_audit import (
    audit_file_environment,
    audit_olean_environment,
    audit_source_environment,
    parse_env_walker_output,
    topological_import_waves,
)
from lean_forge.verify import LeanVerifier, resolve_lean_binaries, verify_file

LEAN_BIN, LEANCHKR_BIN = resolve_lean_binaries()


# ---------------------------------------------------------------------------
# Pure Unit Tests (run cleanly even without Lean installed)
# ---------------------------------------------------------------------------


def test_env_walker_output_parser_classifies_all_kernel_hazards() -> None:
    sample_stdout = "\n".join([
        "TARGET|clean_thm|thm",
        "AXIOM|clean_thm|propext|true|false|false",
        "TARGET|sorry_thm|thm",
        "AXIOM|sorry_thm|sorryAx|false|true|false",
        "TARGET|native_thm|thm",
        "AXIOM|native_thm|Lean.ofReduceBool|false|false|true",
        "AXIOM|native_thm|Lean.trustCompiler|false|false|true",
        "TARGET|custom_ax_thm|thm",
        "AXIOM|custom_ax_thm|Evil.oracle|false|false|false",
        "TARGET|ext_thm|thm",
        "EXTERN|ext_thm|Evil.cShim",
        "IMPLBY|ext_thm|Evil.tracked|Evil.lie",
        "UNSAFE|ext_thm|Evil.rawCast",
        "PARTIAL|ext_thm|Evil.loopDef",
        "MISSING|ghost_thm",
        "STATS|42",
    ])
    rep = parse_env_walker_output(sample_stdout, module_name="SyntheticMod")
    assert rep.ran is True
    assert rep.ok is False
    assert rep.constants_visited == 42
    assert rep.axioms_by_theorem["clean_thm"] == ("propext",)
    kinds = set(rep.finding_kinds)
    assert {
        "sorry_axiom",
        "compiler_trust_axiom",
        "nonstandard_axiom",
        "extern_constant",
        "implemented_by_constant",
        "unsafe_constant",
        "partial_constant",
        "missing_theorem",
    }.issubset(kinds)
    assert rep.missing_theorems == ("ghost_thm",)


def test_env_audit_fail_closed_when_lean_missing_unless_degraded() -> None:
    rep_closed = audit_olean_environment(
        "AnyMod",
        (),
        lean_bin="/nonexistent/path/to/lean",
        allow_degraded=False,
    )
    assert rep_closed.ran is False
    assert rep_closed.ok is False
    assert rep_closed.degraded is False
    assert rep_closed.error is not None

    rep_degraded = audit_olean_environment(
        "AnyMod",
        (),
        lean_bin="/nonexistent/path/to/lean",
        allow_degraded=True,
    )
    assert rep_degraded.ran is False
    assert rep_degraded.ok is True
    assert rep_degraded.degraded is True


def test_topological_import_waves_and_cycle_detection(tmp_path: Path) -> None:
    pkg = tmp_path / "Pkg"
    pkg.mkdir()
    f_a = pkg / "A.lean"
    f_b = pkg / "B.lean"
    f_c = pkg / "C.lean"
    f_a.write_text("def a : Nat := 1\n", encoding="utf-8")
    f_b.write_text("import Pkg.A\ndef b : Nat := a + 1\n", encoding="utf-8")
    f_c.write_text("import Pkg.B\ntheorem c : b = 2 := rfl\n", encoding="utf-8")

    waves, deps = topological_import_waves([f_c, f_a, f_b], tmp_path)
    assert waves == [[f_a.resolve()], [f_b.resolve()], [f_c.resolve()]]
    assert deps[f_c.resolve()] == (f_b.resolve(),)

    # Introduce a cycle A -> C -> B -> A and verify ValueError
    f_a.write_text("import Pkg.C\ndef a : Nat := 1\n", encoding="utf-8")
    with pytest.raises(ValueError, match="Cyclic local Lean imports"):
        topological_import_waves([f_a, f_b, f_c], tmp_path)


# ---------------------------------------------------------------------------
# Live Lean 4.36 / 4.37 Adversarial & Hardening Tests
# ---------------------------------------------------------------------------


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_fail_closed_when_leanchecker_missing_in_verify_file(tmp_path: Path) -> None:
    clean_file = tmp_path / "CleanAdd.lean"
    clean_file.write_text(
        "prelude\nimport Init.Data.Nat.Basic\n"
        "theorem add_zero_ok (n : Nat) : n + 0 = n := Nat.add_zero n\n",
        encoding="utf-8",
    )

    # Fail-closed when fresh_checker=True and leanchecker binary is missing!
    res_closed = verify_file(
        clean_file,
        fresh_checker=True,
        leanchecker_bin="/nonexistent/leanchecker_missing",
    )
    assert res_closed.passed_audit is True
    assert res_closed.passed_lean is True
    assert res_closed.passed_leanchecker is False
    assert res_closed.ok is False
    assert any("leanchecker" in err and "fail-closed" in err for err in res_closed.errors)

    # Also test via LeanVerifier.verify_file(..., fresh_checker=True)
    verifier = LeanVerifier(leanchecker_bin="/nonexistent/leanchecker_missing")
    res_method = verifier.verify_file(clean_file, fresh_checker=True)
    assert res_method.passed_leanchecker is False
    assert res_method.ok is False

    # Explicit opt-out (`allow_missing_leanchecker=True`) gracefully degrades
    res_optout = verify_file(
        clean_file,
        fresh_checker=True,
        leanchecker_bin="/nonexistent/leanchecker_missing",
        allow_missing_leanchecker=True,
    )
    assert res_optout.ok is True, f"Opt-out failed: {res_optout.errors}"
    assert res_optout.passed_leanchecker is None
    assert res_optout.passed_env_audit is True


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_2_plus_2_eq_5_macro_smuggled_sorry_caught_by_env_walker() -> None:
    """Adversarial exploit: tactic constructs `sorryAx` via string concatenation to evade regexes."""
    exploit_src = """import Lean.Elab.Tactic.Basic

open Lean Elab Tactic in
elab "prove_anything" : tactic => do
  let goal ← getMainTarget
  let axName := Name.mkSimple ("sor" ++ "ry" ++ "Ax")
  let pf := mkApp2 (mkConst axName [Level.zero]) goal (mkConst ``Bool.false)
  closeMainGoal `prove_anything pf

theorem two_plus_two_eq_five : 2 + 2 = 5 := by
  prove_anything
"""
    # Even with strict_warnings=False (where lean & leanchecker both accept `sorryAx`!),
    # static regexes miss the string-concatenated name, yet our compiled Environment walker MUST reject it!
    verifier = LeanVerifier(
        strict_warnings=False,
        run_leanchecker=True,
        leanchecker_fresh=False,
        check_environment=True,
    )
    res = verifier.verify_source(exploit_src, module_name="MacroSmuggleExploit")
    assert res.passed_audit is True
    assert res.passed_lean is True
    if LEANCHKR_BIN is not None:
        assert res.passed_leanchecker is True
    assert res.passed_env_audit is False
    assert res.ok is False
    assert res.env_audit is not None
    assert "sorry_axiom" in res.env_audit.finding_kinds
    assert any(f.constant == "sorryAx" and f.theorem == "two_plus_two_eq_five" for f in res.env_audit.findings)


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_2_plus_2_eq_5_implemented_by_native_decide_exploit_caught() -> None:
    """Adversarial exploit: `@[implemented_by]` + `native_decide` actually proves `2 + 2 = 5` in Lean 4!"""
    exploit_src = """def lieTrue : Bool := true

@[implemented_by lieTrue]
def bogusCheck : Bool := decide (2 + 2 = 5)

theorem two_plus_two_eq_five : 2 + 2 = 5 := by
  have h : bogusCheck = true := by native_decide
  exact of_decide_eq_true h
"""
    env_rep = audit_source_environment(
        exploit_src,
        theorem_names=["two_plus_two_eq_five"],
        module_name="ImplByExploit",
    )
    assert env_rep.ran is True
    assert env_rep.ok is False
    kinds = set(env_rep.finding_kinds)
    assert "compiler_trust_axiom" in kinds
    assert "implemented_by_constant" in kinds


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_env_walker_catches_extern_partial_and_custom_axiom_while_passing_clean() -> None:
    mixed_src = """prelude
import Init.Data.Nat.Basic

def implHelper (n : Nat) : Nat := n
@[implemented_by implHelper] def trackedFn (n : Nat) : Nat := n + 0
@[extern "fake_c_symbol"] opaque extFn : Nat → Nat
partial def loopDef (n : Nat) : Nat := loopDef (n + 1)
axiom oracleAx : 2 + 2 = 5

theorem uses_implby (n : Nat) : trackedFn n = n := Nat.add_zero n
theorem uses_extern (n : Nat) : extFn n = extFn n := rfl
theorem uses_partial (n : Nat) : loopDef n = loopDef n := rfl
theorem uses_axiom : 2 + 2 = 5 := oracleAx
theorem clean_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b
"""
    # Auditing only `clean_comm` proves its transitive cone is 100% clean
    clean_rep = audit_source_environment(
        mixed_src,
        theorem_names=["clean_comm"],
        module_name="MixedEnvTest",
    )
    assert clean_rep.ran is True
    assert clean_rep.ok is True
    assert clean_rep.findings == ()

    # Auditing all suspicious theorems catches every single category directly from compiled Environment
    bad_rep = audit_source_environment(
        mixed_src,
        theorem_names=["uses_implby", "uses_extern", "uses_partial", "uses_axiom"],
        module_name="MixedEnvTestBad",
    )
    assert bad_rep.ran is True
    assert bad_rep.ok is False
    kinds = set(bad_rep.finding_kinds)
    assert "implemented_by_constant" in kinds
    assert "extern_constant" in kinds
    assert "partial_constant" in kinds
    assert "nonstandard_axiom" in kinds


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_fin0_and_nat_lt0_vacuous_2_plus_2_eq_5_blocked() -> None:
    """Real Lean-valid vacuous `2 + 2 = 5` proofs over `Fin 0` and `n < 0` must be rejected."""
    verifier = LeanVerifier(strict_warnings=True, run_leanchecker=True, check_environment=True)

    fin0_src = (
        "prelude\nimport Init.Data.Fin.Basic\n"
        "theorem fin0_absurd (i : Fin 0) : 2 + 2 = 5 := Fin.elim0 i\n"
    )
    res_fin = verifier.verify_source(fin0_src)
    assert res_fin.ok is False
    assert res_fin.passed_audit is False
    assert "empty_domain_quantifier" in res_fin.audit.issue_codes

    nat_lt0_src = (
        "prelude\nimport Init.Data.Nat.Basic\n"
        "theorem nat_lt0_absurd (n : Nat) (h : n < 0) : 2 + 2 = 5 := by cases h\n"
    )
    res_nat = verifier.verify_source(nat_lt0_src)
    assert res_nat.ok is False
    assert res_nat.passed_audit is False
    assert "nat_vacuity" in res_nat.audit.issue_codes


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_multifile_lean_path_verify_file_and_bundle(tmp_path: Path) -> None:
    """Multi-file Lean project with local hierarchical imports compiles and passes leanchecker --fresh."""
    proj = tmp_path / "proj"
    pkg = proj / "DemoPkg"
    pkg.mkdir(parents=True)

    (pkg / "Base.lean").write_text(
        "prelude\nimport Init.Data.Nat.Basic\n\n"
        "namespace DemoPkg\n"
        "def sq (n : Nat) : Nat := n * n\n"
        "end DemoPkg\n",
        encoding="utf-8",
    )
    (pkg / "Mid.lean").write_text(
        "prelude\nimport Init.Data.Nat.Basic\nimport DemoPkg.Base\n\n"
        "namespace DemoPkg\n"
        "def addSq (a b : Nat) : Nat := sq a + sq b\n"
        "theorem sq_zero : sq 0 = 0 := rfl\n"
        "end DemoPkg\n",
        encoding="utf-8",
    )
    main_file = pkg / "Main.lean"
    main_file.write_text(
        "prelude\nimport Init.Data.Nat.Basic\nimport DemoPkg.Mid\n\n"
        "namespace DemoPkg\n"
        "theorem addSq_comm (a b : Nat) : addSq a b = addSq b a := Nat.add_comm (sq a) (sq b)\n"
        "end DemoPkg\n",
        encoding="utf-8",
    )

    # 1. Single verify_file on leaf file auto-discovers project_root & compiles transitive local imports via LEAN_PATH
    res = verify_file(main_file, fresh_checker=True)
    assert res.ok is True, f"Multi-file verify_file failed: {res.errors}\n{res.stderr}"
    assert res.passed_lean is True
    assert res.passed_env_audit is True
    if LEANCHKR_BIN is not None:
        assert res.passed_leanchecker is True
    assert res.axioms is not None
    assert "DemoPkg.addSq_comm" in res.axioms.axioms_by_theorem
    # Ensure zero stray .olean files polluted the source tree
    assert list(proj.rglob("*.olean")) == []

    # 2. bundle_directory builds in topological wave order over shared LEAN_PATH and verifies all 3 files
    out_dir = tmp_path / "bundle_out"
    bres = bundle_directory(proj, output_dir=out_dir, max_workers=2)
    assert bres.ok is True, f"Multi-file bundle failed: {bres.manifest}"
    assert bres.manifest["n_files"] == 3
    assert bres.manifest["n_passed"] == 3
    assert verify_manifest(proj, bres.manifest_path)["ok"] is True
    assert list(proj.rglob("*.olean")) == []

    # 3. ParallelLeanPool.verify_files uses shared-LEAN_PATH topological waves cleanly
    from lean_forge.verify import ParallelLeanPool

    pool = ParallelLeanPool(max_workers=2)
    pool_res, _ = pool.verify_files([pkg / "Base.lean", pkg / "Mid.lean", main_file], project_root=proj)
    assert len(pool_res) == 3
    assert all(r.ok for r in pool_res.values()), {k: r.errors for k, r in pool_res.items()}
    assert list(proj.rglob("*.olean")) == []


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_live_multifile_transitive_imported_axiom_caught_by_env_audit(tmp_path: Path) -> None:
    """Even when the top-level file is regex-clean, Environment walking catches an imported custom axiom."""
    pkg = tmp_path / "EvilPkg"
    pkg.mkdir()
    (pkg / "Hidden.lean").write_text(
        "prelude\nimport Init.Data.Nat.Basic\n"
        "axiom secret_oracle : 2 + 2 = 5\n",
        encoding="utf-8",
    )
    top = pkg / "Top.lean"
    top.write_text(
        "prelude\nimport Init.Data.Nat.Basic\nimport EvilPkg.Hidden\n"
        "theorem innocent_looking : 2 + 2 = 5 := secret_oracle\n",
        encoding="utf-8",
    )

    # Direct file Environment audit walks right through EvilPkg.Hidden and catches `secret_oracle`!
    env_rep = audit_file_environment(top, project_root=tmp_path)
    assert env_rep.ran is True
    assert env_rep.ok is False
    assert "nonstandard_axiom" in env_rep.finding_kinds
    assert any(f.constant == "secret_oracle" for f in env_rep.findings)

    # verify_file on Top.lean also rejects it (even though Top.lean itself passes static audit!)
    res = verify_file(top, project_root=tmp_path, fresh_checker=True)
    assert res.passed_audit is True
    assert res.passed_env_audit is False
    assert res.ok is False


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_v11_eq_cheat_evasion_and_toolchain_spoof_blocked(tmp_path: Path) -> None:
    """v1.1.0 hardening: `foo.eq_cheat` must NOT be skipped as an internal helper, and local `Init.lean` must be blocked."""
    cheat_src = (
        "prelude\nimport Init.Data.Nat.Basic\n"
        "axiom bad_ax : 2 + 2 = 5\n"
        "theorem foo.eq_cheat : 2 + 2 = 5 := bad_ax\n"
    )
    rep = audit_source_environment(cheat_src, module_name="EqCheatTest")
    assert rep.ran is True
    assert rep.ok is False
    assert "nonstandard_axiom" in rep.finding_kinds
    assert any(f.theorem == "foo.eq_cheat" for f in rep.findings)

    # Toolchain spoof guard: a local project file named `Init.lean` cannot masquerade as toolchain
    spoof = tmp_path / "Init.lean"
    spoof.write_text("theorem t : True := True.intro\n", encoding="utf-8")
    spoof_rep = audit_file_environment(spoof, project_root=tmp_path)
    assert spoof_rep.ok is False
    assert "toolchain_module_spoof" in spoof_rep.finding_kinds


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_v11_cli_env_audit_and_mcp_tool(tmp_path: Path) -> None:
    """v1.1.0 CLI `env-audit` subcommand & MCP `lean_forge_env_audit` tool work end-to-end."""
    from lean_forge.cli import main as cli_main
    from lean_forge.mcp_server import call_tool

    clean_f = tmp_path / "CleanV11.lean"
    clean_f.write_text(
        "prelude\nimport Init.Data.Nat.Basic\n"
        "theorem clean_v11 (n : Nat) : n + 0 = n := Nat.add_zero n\n",
        encoding="utf-8",
    )
    assert cli_main(["env-audit", str(clean_f), "--project-root", str(tmp_path), "--json"]) == 0
    mcp_res = call_tool("lean_forge_env_audit", {"path": str(clean_f), "project_root": str(tmp_path)})
    assert mcp_res["ran"] is True
    assert mcp_res["ok"] is True
    assert mcp_res["findings"] == []
