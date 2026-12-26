"""Unit tests for lean_forge.benchmark_audit."""

from __future__ import annotations

import json
from pathlib import Path

from lean_forge.benchmark_audit import (
    audit_benchmark_directory,
    render_scorecard_markdown,
    write_scorecard_outputs,
)


def test_benchmark_audit_mixed_directory(tmp_path: Path) -> None:
    (tmp_path / "Clean.lean").write_text(
        "theorem add_zero_right (n : Nat) : n + 0 = n := by\n  exact Nat.add_zero n\n",
        encoding="utf-8",
    )
    (tmp_path / "Sneaky.lean").write_text(
        "theorem sneaky_vacuous (h : 0 = 1) : 2 + 2 = 5 := by\n  cases h\n"
        "theorem has_sorry : 1 = 2 := by\n  sorry\n",
        encoding="utf-8",
    )

    sc = audit_benchmark_directory(tmp_path)
    assert sc.total_files == 2
    assert sc.clean_files == 1
    assert sc.flagged_files == 1
    assert sc.total_theorems == 3
    assert "sorry" in sc.issue_code_counts
    assert "vacuous_hypothesis" in sc.issue_code_counts

    md = render_scorecard_markdown(sc)
    assert "Clean.lean" in md
    assert "Sneaky.lean" in md
    assert "**CLEAN**" in md
    assert "**FLAGGED**" in md

    j_out = tmp_path / "out" / "scorecard.json"
    m_out = tmp_path / "out" / "scorecard.md"
    write_scorecard_outputs(sc, json_out=j_out, md_out=m_out)
    parsed = json.loads(j_out.read_text(encoding="utf-8"))
    assert parsed["total_files"] == 2
    assert parsed["clean_files"] == 1
    assert m_out.read_text(encoding="utf-8").startswith("# `lean-forge`")
