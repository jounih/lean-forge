"""Tests for clean-room bundling, CLI subcommands, and stdio JSON-RPC MCP server."""

from __future__ import annotations

import io
import json
from pathlib import Path

import pytest

from lean_forge.bundle import bundle_directory, verify_manifest
from lean_forge.cli import main as cli_main
from lean_forge.mcp_server import handle_rpc_request, serve_stdio
from lean_forge.verify import resolve_lean_binaries

LEAN_BIN, _ = resolve_lean_binaries()


def test_cli_audit_self_test_and_lockfile(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    rc = cli_main(["audit", "--self-test", "--json"])
    assert rc == 0
    data = json.loads(capsys.readouterr().out)
    assert data["ok"] is True
    assert data["false_negatives"] == 0
    assert data["false_positives"] == 0

    spec = tmp_path / "Spec.lean"
    spec.write_text("theorem ok_add (n : Nat) : n + 0 = n := Nat.add_zero n\n", encoding="utf-8")
    lock_file = tmp_path / "tdb.lock.json"

    assert cli_main(["audit", str(spec), "--create-lock", str(lock_file), "--root", str(tmp_path)]) == 0
    capsys.readouterr()
    assert cli_main(["audit", str(spec), "--tdb-lock", str(lock_file), "--root", str(tmp_path)]) == 0
    capsys.readouterr()


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_bundle_directory_and_manifest_tamper_detection(tmp_path: Path) -> None:
    (tmp_path / "A.lean").write_text(
        "prelude\nimport Init.Data.Nat.Basic\n"
        "theorem a_comm (x y : Nat) : x + y = y + x := Nat.add_comm x y\n",
        encoding="utf-8",
    )
    (tmp_path / "B.lean").write_text(
        "prelude\nimport Init.Data.Nat.Basic\n"
        "theorem b_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n",
        encoding="utf-8",
    )

    out_dir = tmp_path / "release_out"
    bres = bundle_directory(tmp_path, output_dir=out_dir, max_workers=2)
    assert bres.ok is True, f"Bundle failed: {bres.manifest}"
    assert Path(bres.manifest_path).is_file()
    assert Path(bres.summary_path).is_file()
    assert "PASS" in bres.summary_markdown
    assert bres.manifest["n_files"] == 2
    assert bres.manifest["n_passed"] == 2

    # Clean manifest check passes
    m_ok = verify_manifest(tmp_path, bres.manifest_path)
    assert m_ok["ok"] is True

    # Tampering with B.lean immediately fails manifest verification
    (tmp_path / "B.lean").write_text("theorem b_zero (n : Nat) : n + 0 = n := by sorry\n", encoding="utf-8")
    m_bad = verify_manifest(tmp_path, bres.manifest_path)
    assert m_bad["ok"] is False
    assert len(m_bad["mismatched_files"]) == 1


@pytest.mark.skipif(LEAN_BIN is None, reason="lean binary not installed")
def test_cli_verify_and_bundle(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    f = tmp_path / "Clean.lean"
    f.write_text(
        "prelude\nimport Init.Data.Nat.Basic\n"
        "theorem id_nat (n : Nat) : n + 0 = n := Nat.add_zero n\n",
        encoding="utf-8",
    )

    rc_v = cli_main(["verify", str(f), "--json"])
    assert rc_v == 0
    v_out = json.loads(capsys.readouterr().out)
    assert v_out["ok"] is True
    assert v_out["files"][0]["passed_lean"] is True

    rc_b = cli_main(["bundle", str(tmp_path), "--json"])
    assert rc_b == 0
    b_out = json.loads(capsys.readouterr().out)
    assert b_out["ok"] is True


def test_mcp_server_rpc_and_stdio_framing() -> None:
    init_resp = handle_rpc_request({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
    assert init_resp is not None
    assert init_resp["result"]["serverInfo"]["name"] == "lean-forge-mcp"

    list_resp = handle_rpc_request({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    assert list_resp is not None
    tool_names = {t["name"] for t in list_resp["result"]["tools"]}
    assert {
        "lean_forge_audit",
        "lean_forge_verify",
        "lean_forge_bundle",
        "lean_forge_self_test",
        "lean_forge_egraph_hints",
    }.issubset(tool_names)

    # Call self-test + egraph hints over newline-delimited JSON stdio
    req1 = {"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "lean_forge_self_test", "arguments": {}}}
    req2 = {
        "jsonrpc": "2.0",
        "id": 4,
        "method": "tools/call",
        "params": {"name": "lean_forge_egraph_hints", "arguments": {"lhs": "(a + 0) + b", "rhs": "b + a"}},
    }
    in_buf = io.BytesIO((json.dumps(req1) + "\n" + json.dumps(req2) + "\n").encode("utf-8"))
    out_buf = io.BytesIO()
    serve_stdio(in_buf, out_buf)
    lines = [json.loads(ln) for ln in out_buf.getvalue().decode("utf-8").splitlines() if ln.strip()]
    assert len(lines) == 2
    st_payload = json.loads(lines[0]["result"]["content"][0]["text"])
    assert st_payload["ok"] is True
    eg_payload = json.loads(lines[1]["result"]["content"][0]["text"])
    assert eg_payload["equivalent"] is True
    assert eg_payload["rw_hint"] is not None
