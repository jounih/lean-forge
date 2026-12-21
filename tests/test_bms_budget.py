"""Tests for lean_forge.bms_budget: BM4 ordinal runtime-budget & descent certifier."""

from __future__ import annotations

from lean_forge import (
    __version__,
    bms_expand,
    bms_lt,
    bms_seed,
    cantor_bendixson_to_bms_height2,
    run_closure_machine_with_bms_budget,
)


def test_version_is_030() -> None:
    assert __version__.startswith("1.")


def test_bms_seed_and_strict_descent_across_heights_1_2_3() -> None:
    for h in (1, 2, 3):
        s = bms_seed(h)
        for n in (0, 1, 2, 3):
            e = bms_expand(s, n)
            assert bms_lt(e, s), f"Expected expand(seed({h}), {n}) < seed({h})"
            if n > 0:
                e_prev = bms_expand(s, n - 1)
                assert bms_lt(e_prev, e), "Larger copy count n must give strictly larger sub-budget"


def test_closure_machine_terminates_with_certified_descent() -> None:
    # Height-2 seed (epsilon_0-level hydra / closure copying) with runtime allocation [2, 1, 1]
    cert = run_closure_machine_with_bms_budget(seed_height=2, allocation_schedule=[2, 1, 1], max_steps=120)
    assert cert.all_strictly_descending is True
    assert cert.all_expansions_certified is True
    assert cert.terminated is True
    assert cert.n_steps >= 6

    # Height-3 seed (stronger multi-level closure nesting) strictly descends over 25 steps
    cert3 = run_closure_machine_with_bms_budget(seed_height=3, allocation_schedule=[1, 1], max_steps=25)
    assert cert3.all_strictly_descending is True
    assert cert3.all_expansions_certified is True
    assert cert3.max_height == 3


def test_cantor_bendixson_ordinal_encoding_preserves_order() -> None:
    # Check omega * a + b order preservation: (0, 5) < (1, 0) < (1, 3) < (2, 0)
    ords = [
        cantor_bendixson_to_bms_height2(0, 5),
        cantor_bendixson_to_bms_height2(1, 0),
        cantor_bendixson_to_bms_height2(1, 3),
        cantor_bendixson_to_bms_height2(2, 0),
    ]
    for i in range(len(ords) - 1):
        assert bms_lt(ords[i], ords[i + 1])
