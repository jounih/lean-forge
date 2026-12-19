"""Tests for lean_forge.portability: independent-checker portability auditing."""

from __future__ import annotations

from pathlib import Path

import pytest

from lean_forge import (
    PORTABILITY_CLEAN_CONTROLS,
    PORTABILITY_CORPUS,
    audit_checker_portability_file,
    audit_checker_portability_source,
    run_checker_portability_self_test,
)


def test_portability_self_test_zero_fn_zero_fp() -> None:
    rep = run_checker_portability_self_test()
    assert rep["ok"] is True, f"Portability self-test failed: {rep}"
    assert rep["hazards_caught"] == rep["hazards_total"] == 5
    assert rep["clean_passed"] == rep["clean_total"] == 3
    assert rep["false_negatives"] == 0
    assert rep["false_positives"] == 0


@pytest.mark.parametrize("fixture", PORTABILITY_CORPUS, ids=lambda fx: fx.name)
def test_each_portability_hazard_detected(fixture) -> None:
    rep = audit_checker_portability_source(fixture.source)
    assert rep.portable is False
    assert fixture.expected_code in rep.issue_codes
    assert all(i.suggested_fix for i in rep.issues)


@pytest.mark.parametrize("fixture", PORTABILITY_CLEAN_CONTROLS, ids=lambda fx: fx.name)
def test_each_portability_clean_control_passes(fixture) -> None:
    rep = audit_checker_portability_source(fixture.source)
    assert rep.portable is True
    assert rep.issues == ()


def test_repeat_apply_with_reducible_is_clean(tmp_path: Path) -> None:
    bad = "theorem t : True := by\n  repeat' apply True.intro\n"
    rep_bad = audit_checker_portability_source(bad)
    assert "tower_unfold_simpa_or_repeat" in rep_bad.issue_codes

    good = "theorem t : True := by\n  repeat' with_reducible apply True.intro\n"
    f = tmp_path / "Good.lean"
    f.write_text(good, encoding="utf-8")
    rep_good = audit_checker_portability_file(f)
    assert rep_good.portable is True
