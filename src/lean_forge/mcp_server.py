"""Minimal Stdlib-Only Model Context Protocol (MCP) Server for ``lean-forge``.

Speaks JSON-RPC 2.0 over stdio (supporting both newline-delimited JSON and
``Content-Length`` framing) with zero external dependencies.

Exposed tools:
  - ``lean_forge_audit``: Hostile TDB & spec-vacuity audit on Lean 4 source
  - ``lean_forge_verify``: Audit + ``lean`` + ``leanchecker --fresh`` + ``#print axioms``
  - ``lean_forge_bundle``: Audit & verify a directory into ``VERIFICATION_MANIFEST.json``
  - ``lean_forge_self_test``: Run the built-in poisoned-corpus self-test
  - ``lean_forge_egraph_hints``: Saturate Nat algebraic equivalences and emit Lean ``calc``/``rw`` hints
"""

from __future__ import annotations

import json
import sys
from typing import Any, BinaryIO, Dict, List, Optional, Tuple

from . import __version__
from .accel import (
    Const,
    Expr,
    RewriteEGraph,
    Var,
    binop,
    standard_nat_algebra_rules,
)
from .audit import audit_source, run_poisoned_corpus_self_test
from .bundle import bundle_directory
from .env_audit import audit_file_environment, audit_source_environment
from .golden_collimator import (
    StatementLock,
    audit_witnesses,
    compute_faithfulness_graph,
    run_collimator,
    verify_statement_lock,
)
from .multi_kernel import (
    run_challenge_comparator,
    verify_file_multi_kernel,
    verify_module_multi_kernel,
    verify_source_multi_kernel,
)
from .verify import LeanVerifier

SERVER_INFO: Dict[str, str] = {
    "name": "lean-forge-mcp",
    "version": __version__,
}

PROTOCOL_VERSION = "2024-11-05"

TOOLS: List[Dict[str, Any]] = [
    {
        "name": "lean_forge_audit",
        "description": "Run hostile proof-integrity and spec-vacuity audit on Lean 4 source code.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "source": {"type": "string", "description": "Lean 4 source code to audit."},
                "expected_theorems": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional theorem names required to exist.",
                },
                "expected_signatures": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional exact normalized theorem signatures that must remain unmodified.",
                },
            },
            "required": ["source"],
        },
    },
    {
        "name": "lean_forge_verify",
        "description": "Audit and verify Lean 4 source with lean, leanchecker --fresh, Environment constant walk, and #print axioms.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "source": {"type": "string", "description": "Lean 4 source code to verify."},
                "strict_warnings": {"type": "boolean", "default": True},
                "run_leanchecker": {"type": "boolean", "default": True},
                "allow_missing_leanchecker": {"type": "boolean", "default": False},
                "check_axioms": {"type": "boolean", "default": True},
                "check_environment": {"type": "boolean", "default": True},
                "timeout_s": {"type": "number", "default": 60.0},
            },
            "required": ["source"],
        },
    },
    {
        "name": "lean_forge_env_audit",
        "description": "Walk the compiled Lean 4 Environment constant graph for sorryAx, extern, implemented_by, unsafe, partial, and non-standard axioms.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "path": {"type": "string", "description": "Path to a .lean file to compile and audit."},
                "source": {"type": "string", "description": "Alternative raw Lean 4 source string to audit."},
                "project_root": {"type": "string", "description": "Optional project root for local imports."},
                "timeout_s": {"type": "number", "default": 60.0},
            },
        },
    },
    {
        "name": "lean_forge_bundle",
        "description": "Audit and verify all .lean files in a directory and write VERIFICATION_MANIFEST.json.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "directory": {"type": "string", "description": "Target directory containing .lean files."},
                "output_dir": {"type": "string", "description": "Optional output directory for manifest."},
                "max_workers": {"type": "integer", "default": 4},
                "run_leanchecker": {"type": "boolean", "default": True},
                "allow_missing_leanchecker": {"type": "boolean", "default": False},
                "check_environment": {"type": "boolean", "default": True},
            },
            "required": ["directory"],
        },
    },
    {
        "name": "lean_forge_self_test",
        "description": "Run the built-in adversarial poisoned-corpus self-test.",
        "inputSchema": {
            "type": "object",
            "properties": {},
        },
    },
    {
        "name": "lean_forge_egraph_hints",
        "description": "Check Nat algebraic equivalence with RewriteEGraph and emit Lean 4 rw/calc hints.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "lhs": {"type": "string", "description": "Left-hand arithmetic expression (e.g. '(a + 0) + b')."},
                "rhs": {"type": "string", "description": "Right-hand arithmetic expression (e.g. 'b + a')."},
                "max_iters": {"type": "integer", "default": 4},
            },
            "required": ["lhs", "rhs"],
        },
    },
    {
        "name": "lean_forge_collimator",
        "description": "Golden-library faithfulness collimator: statement lock, planted-mutant testing, witness audit, or dependency-capped faithfulness.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "mode": {
                    "type": "string",
                    "enum": ["lock", "verify_lock", "collimator", "witness_audit", "faithfulness"],
                },
                "source": {"type": "string"},
                "harness_source": {"type": "string"},
                "lock": {"type": "object"},
                "target_decls": {"type": "array", "items": {"type": "string"}},
                "max_mutants": {"type": "integer", "default": 12},
                "modules": {"type": "object"},
                "imports": {"type": "object"},
            },
            "required": ["mode"],
        },
    },
    {
        "name": "lean_forge_multikernel",
        "description": "Replay Lean 4 source, file, or Lake module across all 6 independent kernels (Lean default, Lean paranoid, nanoda Rust, lean4lean, con-leche, con-ron) or run frozen Challenge.lean comparator.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "mode": {
                    "type": "string",
                    "enum": ["source", "file", "module", "comparator"],
                    "default": "source",
                },
                "source": {"type": "string"},
                "path": {"type": "string"},
                "lake_dir": {"type": "string"},
                "module_name": {"type": "string"},
                "target_constants": {"type": "array", "items": {"type": "string"}},
                "challenge_module": {"type": "string"},
                "solution_module": {"type": "string"},
                "theorems": {"type": "array", "items": {"type": "string"}},
                "paranoid": {"type": "boolean", "default": True},
                "timeout_s": {"type": "number", "default": 300.0},
            },
        },
    },
]


def _parse_arith_expr(text: str) -> Expr:
    """Minimal recursive-descent parser for ``+``, ``*``, parens, identifiers, and digits."""
    tokens: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "+*()":
            tokens.append(ch)
            i += 1
        elif ch.isdigit():
            j = i
            while j < n and text[j].isdigit():
                j += 1
            tokens.append(text[i:j])
            i = j
        elif ch.isalpha() or ch == "_":
            j = i
            while j < n and (text[j].isalnum() or text[j] in "_'"):
                j += 1
            tokens.append(text[i:j])
            i = j
        else:
            raise ValueError(f"Unsupported token character: {ch!r}")

    pos = [0]

    def _parse_add() -> Expr:
        left = _parse_mul()
        while pos[0] < len(tokens) and tokens[pos[0]] == "+":
            pos[0] += 1
            right = _parse_mul()
            left = binop("+", left, right)
        return left

    def _parse_mul() -> Expr:
        left = _parse_atom()
        while pos[0] < len(tokens) and tokens[pos[0]] == "*":
            pos[0] += 1
            right = _parse_atom()
            left = binop("*", left, right)
        return left

    def _parse_atom() -> Expr:
        if pos[0] >= len(tokens):
            raise ValueError("Unexpected end of expression")
        tok = tokens[pos[0]]
        if tok == "(":
            pos[0] += 1
            inner = _parse_add()
            if pos[0] >= len(tokens) or tokens[pos[0]] != ")":
                raise ValueError("Missing closing ')'")
            pos[0] += 1
            return inner
        pos[0] += 1
        if tok.isdigit():
            return Const(tok)
        return Var(tok)

    expr = _parse_add()
    if pos[0] != len(tokens):
        raise ValueError(f"Unexpected trailing token: {tokens[pos[0]]!r}")
    return expr


def call_tool(name: str, arguments: Dict[str, Any]) -> Dict[str, Any]:
    """Execute one MCP tool call and return a structured JSON-serializable dict."""
    if name == "lean_forge_audit":
        rep = audit_source(
            str(arguments["source"]),
            expected_theorems=arguments.get("expected_theorems"),
            expected_signatures=arguments.get("expected_signatures"),
        )
        return rep.to_dict()

    if name == "lean_forge_verify":
        verifier = LeanVerifier(
            strict_warnings=bool(arguments.get("strict_warnings", True)),
            run_leanchecker=bool(arguments.get("run_leanchecker", True)),
            allow_missing_leanchecker=bool(arguments.get("allow_missing_leanchecker", False)),
            check_axioms=bool(arguments.get("check_axioms", True)),
            check_environment=bool(arguments.get("check_environment", True)),
            timeout_s=float(arguments.get("timeout_s", 60.0)),
        )
        res = verifier.verify_source(str(arguments["source"]))
        return res.to_dict()

    if name == "lean_forge_env_audit":
        timeout_s = float(arguments.get("timeout_s", 60.0))
        if arguments.get("path"):
            rep = audit_file_environment(
                str(arguments["path"]),
                project_root=arguments.get("project_root"),
                timeout_s=timeout_s,
            )
            return rep.to_dict()
        if arguments.get("source"):
            rep = audit_source_environment(str(arguments["source"]), timeout_s=timeout_s)
            return rep.to_dict()
        raise ValueError("lean_forge_env_audit requires either 'path' or 'source'")

    if name == "lean_forge_bundle":
        res = bundle_directory(
            str(arguments["directory"]),
            output_dir=arguments.get("output_dir"),
            max_workers=int(arguments.get("max_workers", 4)),
            run_leanchecker=bool(arguments.get("run_leanchecker", True)),
            allow_missing_leanchecker=bool(arguments.get("allow_missing_leanchecker", False)),
            check_environment=bool(arguments.get("check_environment", True)),
        )
        return res.to_dict()

    if name == "lean_forge_self_test":
        return run_poisoned_corpus_self_test()

    if name == "lean_forge_egraph_hints":
        lhs = _parse_arith_expr(str(arguments["lhs"]))
        rhs = _parse_arith_expr(str(arguments["rhs"]))
        eg = RewriteEGraph(standard_nat_algebra_rules())
        eg.add(lhs)
        eg.add(rhs)
        stats = eg.saturate(max_iters=int(arguments.get("max_iters", 4)))
        eq = eg.are_equivalent(lhs, rhs)
        return {
            "equivalent": eq,
            "rw_hint": eg.emit_lean_rw_hint(lhs, rhs) if eq else None,
            "calc_hint": eg.emit_lean_calc(lhs, rhs) if eq else None,
            "stats": stats,
        }

    if name == "lean_forge_collimator":
        mode = str(arguments["mode"])
        if mode == "lock":
            return StatementLock.from_source(str(arguments["source"])).to_dict()
        if mode == "verify_lock":
            return verify_statement_lock(arguments["lock"], str(arguments["source"])).to_dict()
        if mode == "collimator":
            return run_collimator(
                str(arguments["source"]),
                harness_source=str(arguments.get("harness_source", "")),
                target_decls=arguments.get("target_decls"),
                max_mutants=int(arguments.get("max_mutants", 12)),
            ).to_dict()
        if mode == "witness_audit":
            return audit_witnesses(
                str(arguments["source"]),
                witness_source=arguments.get("harness_source"),
            ).to_dict()
        if mode == "faithfulness":
            return compute_faithfulness_graph(
                arguments["modules"],
                arguments.get("imports", {}),
            ).to_dict()
        raise ValueError(f"Unknown collimator mode: {mode!r}")

    if name == "lean_forge_multikernel":
        mode = str(arguments.get("mode", "source"))
        paranoid = bool(arguments.get("paranoid", True))
        timeout_s = float(arguments.get("timeout_s", 300.0))
        if mode == "source":
            return verify_source_multi_kernel(
                str(arguments["source"]),
                module_name=str(arguments.get("module_name", "LeanForgeInline")),
                target_constants=arguments.get("target_constants"),
                paranoid=paranoid,
                timeout_s=timeout_s,
            ).to_dict()
        if mode == "file":
            return verify_file_multi_kernel(
                str(arguments["path"]),
                module_name=arguments.get("module_name"),
                target_constants=arguments.get("target_constants"),
                paranoid=paranoid,
                timeout_s=timeout_s,
            ).to_dict()
        if mode == "module":
            return verify_module_multi_kernel(
                str(arguments["module_name"]),
                lake_dir=str(arguments["lake_dir"]),
                target_constants=arguments.get("target_constants"),
                source_path=arguments.get("path"),
                paranoid=paranoid,
                timeout_s=timeout_s,
            ).to_dict()
        if mode == "comparator":
            return run_challenge_comparator(
                str(arguments["challenge_module"]),
                str(arguments["solution_module"]),
                arguments["theorems"],
                lake_dir=str(arguments["lake_dir"]),
                paranoid=paranoid,
                timeout_s=timeout_s,
            ).to_dict()
        raise ValueError(f"Unknown multikernel mode: {mode!r}")

    raise KeyError(f"Unknown tool: {name}")


def handle_rpc_request(req: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    """Handle one JSON-RPC 2.0 MCP message. Returns ``None`` for notifications."""
    method = req.get("method")
    req_id = req.get("id")
    params = req.get("params") or {}

    if method == "notifications/initialized":
        return None

    if method == "ping":
        return {"jsonrpc": "2.0", "id": req_id, "result": {}}

    if method == "initialize":
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": PROTOCOL_VERSION,
                "capabilities": {"tools": {}},
                "serverInfo": SERVER_INFO,
            },
        }

    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": TOOLS}}

    if method == "tools/call":
        tool_name = str(params.get("name", ""))
        tool_args = params.get("arguments") or {}
        try:
            payload = call_tool(tool_name, tool_args)
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "content": [{"type": "text", "text": json.dumps(payload, indent=2)}],
                    "isError": False,
                },
            }
        except Exception as exc:
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "content": [{"type": "text", "text": json.dumps({"error": str(exc)})}],
                    "isError": True,
                },
            }

    if req_id is None:
        return None
    return {
        "jsonrpc": "2.0",
        "id": req_id,
        "error": {"code": -32601, "message": f"Method not found: {method}"},
    }


def _read_message(stream: BinaryIO) -> Tuple[Optional[Dict[str, Any]], str]:
    """Read either a newline-delimited JSON line or a Content-Length framed message."""
    first = stream.readline()
    if not first:
        return None, "jsonl"
    stripped = first.strip()
    if not stripped:
        return _read_message(stream)
    if stripped.startswith(b"{"):
        return json.loads(stripped.decode("utf-8")), "jsonl"

    # Content-Length header framing
    headers: Dict[str, str] = {}
    line = first
    while line and line not in (b"\r\n", b"\n"):
        if b":" in line:
            k, v = line.decode("ascii", errors="replace").split(":", 1)
            headers[k.strip().lower()] = v.strip()
        line = stream.readline()
    cl = int(headers.get("content-length", "0"))
    if cl <= 0:
        return None, "lsp"
    body = stream.read(cl)
    if not body:
        return None, "lsp"
    return json.loads(body.decode("utf-8")), "lsp"


def _write_message(stream: BinaryIO, payload: Dict[str, Any], mode: str) -> None:
    raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    if mode == "lsp":
        header = f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii")
        stream.write(header + raw)
    else:
        stream.write(raw + b"\n")
    stream.flush()


def serve_stdio(
    in_stream: Optional[BinaryIO] = None,
    out_stream: Optional[BinaryIO] = None,
) -> None:
    """Run the MCP JSON-RPC stdio server loop until EOF."""
    inp = in_stream if in_stream is not None else sys.stdin.buffer
    out = out_stream if out_stream is not None else sys.stdout.buffer
    while True:
        msg, mode = _read_message(inp)
        if msg is None:
            break
        resp = handle_rpc_request(msg)
        if resp is not None:
            _write_message(out, resp, mode)


def main() -> int:
    serve_stdio()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
