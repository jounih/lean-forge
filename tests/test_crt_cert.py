"""Unit and live Lean 4.37.0 kernel tests for lean-forge v0.4.0 CRT binary-tree certificates."""

from __future__ import annotations

from pathlib import Path

from lean_forge import (
    __version__,
    audit_checker_portability_source,
    audit_source,
    build_crt_factorial_nonsquare_cert,
    emit_lean4_crt_certificate,
    select_primes_3mod4,
)


def test_version_is_040():
    assert __version__.startswith("1.")


def test_select_primes_3mod4():
    ps = select_primes_3mod4(1000, 8)
    assert len(ps) == 8
    assert all(p > 1000 and p % 4 == 3 for p in ps)
    assert ps[0] == 1019


def test_crt_cert_brocard_and_dabrowski_square_shifts_python_replay():
    # Brocard-Ramanujan shift A=1 on [8, 264)
    c1 = build_crt_factorial_nonsquare_cert(shift=1, n_start=8, n_end=264, num_primes=16, block_size=64)
    assert c1.verify_python() is True
    assert c1.total_indices == 256
    assert c1.tree_depth == 2
    assert len(c1.blocks) == 4
    assert c1.to_dict()["verified_python"] is True

    # Dabrowski square-shift A=9 (3^2): 6! + 9 = 729 = 27^2 is a true square, so exclude [7, 263)!
    c9 = build_crt_factorial_nonsquare_cert(shift=9, n_start=7, n_end=263, num_primes=16, block_size=64)
    assert c9.verify_python() is True

    # Dabrowski square-shift A=25 (5^2): 4! + 25 = 49 = 7^2 is a true square, so exclude [5, 261)!
    c25 = build_crt_factorial_nonsquare_cert(shift=25, n_start=5, n_end=261, num_primes=16, block_size=64)
    assert c25.verify_python() is True


def test_emit_lean4_crt_certificate_passes_audit_and_portability():
    cert = build_crt_factorial_nonsquare_cert(shift=9, n_start=7, n_end=71, num_primes=12, block_size=32)
    src = emit_lean4_crt_certificate(cert, namespace="CRTSmokeTest")
    assert "Cert.join" in src
    assert "native_decide" not in src
    assert "sorry" not in src
    assert audit_source(src).clean is True
    assert audit_checker_portability_source(src).portable is True


def test_emit_lean4_crt_certificate_live_kernel_if_lean_available(tmp_path: Path):
    from lean_forge import LeanVerifier, resolve_lean_binaries

    lean_bin, _ = resolve_lean_binaries()
    if not lean_bin:
        return
    cert = build_crt_factorial_nonsquare_cert(shift=9, n_start=7, n_end=135, num_primes=12, block_size=32)
    src = emit_lean4_crt_certificate(cert, namespace="CRTLiveTest")
    lean_file = tmp_path / "CRTLiveTest.lean"
    lean_file.write_text(src, encoding="utf-8")
    verifier = LeanVerifier()
    res = verifier.verify_file(lean_file, run_leanchecker=True)
    d = res.to_dict()
    assert d["passed_lean"] is True, f"Lean compile failed: {d}"
    assert d["passed_leanchecker"] is True, f"leanchecker failed: {d}"
    assert d["passed_axioms"] is True, f"Axiom check failed: {d}"
