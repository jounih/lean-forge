"""Live multi-kernel paranoid verification and frozen Challenge.lean comparator tests."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from lean_forge import (
    ALL_KERNEL_NAMES,
    discover_kernel_binaries,
    run_challenge_comparator,
    verify_source_multi_kernel,
)
from lean_forge.cli import main as cli_main
from lean_forge.mcp_server import call_tool


def _has_multi_kernel_toolchain() -> bool:
    bins = discover_kernel_binaries()
    return bool(bins.get("lean") and bins.get("lake") and bins.get("leanexport") and bins.get("nanoda_bin"))


def test_discover_kernel_binaries_keys() -> None:
    bins = discover_kernel_binaries()
    for name in ("lean", "lake", "leanexport", "nanoda_bin", "lean4lean", "con-leche", "con-ron"):
        assert name in bins


@pytest.mark.skipif(not _has_multi_kernel_toolchain(), reason="Lean 4.35+ multi-kernel toolchain not installed")
def test_six_kernel_accepts_clean_proof() -> None:
    src = """
namespace LeanForgeMKTest
theorem add_comm_zero (n : Nat) : n + 0 = 0 + n := by
  simp
end LeanForgeMKTest
"""
    rep = verify_source_multi_kernel(
        src,
        module_name="LeanForgeMKClean",
        target_constants=["LeanForgeMKTest.add_comm_zero"],
        paranoid=True,
    )
    assert rep.ok, f"Expected all 6 kernels to accept, got errors={rep.errors} kernels={rep.kernels}"
    assert rep.audit_clean is True
    assert not rep.nonstandard_axioms
    assert len(rep.export_sha256) == 64
    assert rep.export_bytes > 0
    for kname in ALL_KERNEL_NAMES:
        assert kname in rep.kernels, f"Missing kernel {kname} in {list(rep.kernels)}"
        assert rep.kernels[kname].passed, f"Kernel {kname} failed: {rep.kernels[kname]}"


@pytest.mark.skipif(not _has_multi_kernel_toolchain(), reason="Lean 4.35+ multi-kernel toolchain not installed")
def test_six_kernel_rejects_custom_axiom_even_without_static_audit() -> None:
    src = """
namespace LeanForgeMKPoison
axiom fake_magic : 1 = 2
theorem bogus : 1 = 2 := fake_magic
end LeanForgeMKPoison
"""
    # Bypass static audit intentionally to test kernel-level axiom rejection.
    rep = verify_source_multi_kernel(
        src,
        module_name="LeanForgeMKPoison",
        target_constants=["LeanForgeMKPoison.bogus"],
        paranoid=True,
        run_static_audit=False,
    )
    assert not rep.ok
    assert "LeanForgeMKPoison.fake_magic" in rep.nonstandard_axioms or any(
        "axiom" in e.lower() or "rejected" in e.lower() for e in rep.errors
    )


@pytest.mark.skipif(not _has_multi_kernel_toolchain(), reason="Lean 4.35+ multi-kernel toolchain not installed")
def test_lake_comparator_accepts_match_and_rejects_statement_tamper(tmp_path: Path) -> None:
    proj = tmp_path / "cmp_proj"
    proj.mkdir()
    (proj / "lakefile.toml").write_text(
        'name = "cmp_proj"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Challenge"\n\n[[lean_lib]]\nname = "GoodSol"\n\n[[lean_lib]]\nname = "BadSol"\n',
        encoding="utf-8",
    )
    (proj / "Challenge.lean").write_text(
        "theorem target_sum (n : Nat) : n + 0 = n := sorry\n",
        encoding="utf-8",
    )
    (proj / "GoodSol.lean").write_text(
        "theorem target_sum (n : Nat) : n + 0 = n := Nat.add_zero n\n",
        encoding="utf-8",
    )
    (proj / "BadSol.lean").write_text(
        "theorem target_sum (n : Nat) : n = n := rfl\n",
        encoding="utf-8",
    )
    # Build once so lake-manifest.json and .olean files exist.
    bins = discover_kernel_binaries()
    assert bins["lake"] is not None
    subprocess.run([bins["lake"], "build"], cwd=str(proj), check=True, capture_output=True)

    good = run_challenge_comparator(
        "Challenge",
        "GoodSol",
        ["target_sum"],
        lake_dir=proj,
        paranoid=True,
    )
    assert good.ok, f"Expected comparator PASS for GoodSol, got {good.to_dict()}"
    assert len(good.kernels) >= 5

    bad = run_challenge_comparator(
        "Challenge",
        "BadSol",
        ["target_sum"],
        lake_dir=proj,
        paranoid=True,
    )
    assert not bad.ok, f"Expected comparator REJECT for tampered statement BadSol, got {bad.to_dict()}"


@pytest.mark.skipif(not _has_multi_kernel_toolchain(), reason="Lean 4.35+ multi-kernel toolchain not installed")
def test_cli_and_mcp_multikernel_surface(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    f = tmp_path / "SimpleMK.lean"
    f.write_text("theorem one_plus_one : 1 + 1 = 2 := rfl\n", encoding="utf-8")

    rc = cli_main(["multikernel", str(f), "--constant", "one_plus_one", "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["ok"] is True
    assert "nanoda" in payload["passed_kernels"]

    mcp_res = call_tool(
        "lean_forge_multikernel",
        {
            "mode": "source",
            "source": "theorem two_plus_two : 2 + 2 = 4 := rfl\n",
            "target_constants": ["two_plus_two"],
        },
    )
    assert mcp_res["ok"] is True
    assert "con-leche" in mcp_res["passed_kernels"]
