"""Live benchmark for lean-forge: audit latency, poisoned catch rate, trie/e-graph µs, and live Lean 4 replay.

Run from the repository root with:
    PYTHONPATH=packages/lean-forge/src python3 packages/lean-forge/examples/benchmark_audit_and_verify.py
"""

from __future__ import annotations

import json
import sys
import tempfile
import time
from pathlib import Path

from lean_forge import (
    Const,
    LeanVerifier,
    MacroPrefixTrie,
    ParallelLeanPool,
    PersistentLeanServer,
    RewriteEGraph,
    Var,
    audit_file,
    binop,
    bundle_directory,
    run_poisoned_corpus_self_test,
    standard_nat_algebra_rules,
    verify_manifest,
)


def main() -> int:
    example_lean = Path(__file__).resolve().parent / "clean_proofs.lean"
    src = example_lean.read_text(encoding="utf-8")

    # 1. Poisoned-corpus self-test
    self_test = run_poisoned_corpus_self_test()

    # 2. Static audit latency (ms/file)
    n_audit = 250
    t0 = time.perf_counter()
    for _ in range(n_audit):
        rep = audit_file(example_lean)
        assert rep.clean
    audit_ms = ((time.perf_counter() - t0) * 1e3) / n_audit

    # 3. MacroPrefixTrie lookup (µs) + identifier completion (µs)
    trie = MacroPrefixTrie(active_identifiers=[f"macro_nat_id_{i}" for i in range(250)])
    for i in range(80):
        trie.record(
            f"forall (x y : Nat), x + y + {i} = y + x + {i}",
            "rw [Nat.add_comm x y]",
            elapsed_ms=10.0,
            theorem_name=f"nat_comm_{i}",
        )
    query_goal = "forall (a b : Nat), a + b + 0 = b + a + 0"
    n_trie = 2000
    t0 = time.perf_counter()
    for _ in range(n_trie):
        hits = trie.lookup(query_goal, top_k=3)
        assert hits
    trie_lookup_us = ((time.perf_counter() - t0) * 1e6) / n_trie

    t0 = time.perf_counter()
    for _ in range(n_trie):
        comps = trie.complete_identifier("macro_nat_id_1", limit=8)
        assert comps
    ident_complete_us = ((time.perf_counter() - t0) * 1e6) / n_trie

    # 4. RewriteEGraph saturation + Lean calc / rw hint emission
    a, b = Var("a"), Var("b")
    lhs = binop("+", binop("+", a, Const("0")), b)
    rhs = binop("+", b, a)
    n_eg = 100
    t0 = time.perf_counter()
    rw_hint = ""
    calc_hint = ""
    for _ in range(n_eg):
        eg = RewriteEGraph(standard_nat_algebra_rules())
        eg.add(lhs)
        eg.add(rhs)
        eg.saturate(max_iters=3, max_nodes=400)
        assert eg.are_equivalent(lhs, rhs)
        rw_hint = eg.emit_lean_rw_hint(lhs, rhs) or ""
        calc_hint = eg.emit_lean_calc(lhs, rhs) or ""
    egraph_ms = ((time.perf_counter() - t0) * 1e3) / n_eg

    # 5. Live Lean 4 + leanchecker --fresh + #print axioms + ParallelLeanPool + PersistentLeanServer + Bundle
    verifier = LeanVerifier(strict_warnings=True, run_leanchecker=True, check_axioms=True)
    live: dict = {
        "lean_available": verifier.has_lean,
        "leanchecker_available": verifier.has_leanchecker,
        "lean_version": verifier.lean_version,
    }
    if verifier.has_lean:
        vr = verifier.verify_file(example_lean)
        live["single_file"] = {
            "ok": vr.ok,
            "passed_audit": vr.passed_audit,
            "passed_lean": vr.passed_lean,
            "passed_leanchecker": vr.passed_leanchecker,
            "passed_axioms": vr.passed_axioms,
            "lean_compile_ms": round(vr.lean_compile_ms, 2),
            "leanchecker_ms": round(vr.leanchecker_ms, 2),
            "axiom_check_ms": round(vr.axiom_check_ms, 2),
            "total_ms": round(vr.total_ms, 2),
            "axioms_by_theorem": vr.axioms.to_dict()["axioms_by_theorem"] if vr.axioms else {},
        }

        # Parallel pool across 4 copies
        pool = ParallelLeanPool(max_workers=4, verifier=verifier)
        items = [(f"BatchMod_{i}", src) for i in range(4)]
        batch_res, batch_wall_ms = pool.verify_sources(items)
        live["parallel_4_files"] = {
            "all_ok": all(r.ok for r in batch_res.values()),
            "wall_ms": round(batch_wall_ms, 2),
            "ms_per_file_effective": round(batch_wall_ms / len(items), 2),
        }

        # Persistent LSP server warm incremental verification (using the e-graph generated rw hint!)
        with PersistentLeanServer(preamble="def doubleNat (n : Nat) : Nat := n + n") as srv:
            r1 = srv.verify_theorem(
                "egraph_hint_thm",
                "theorem egraph_hint_thm (a b : Nat) : (a + 0) + b = b + a",
                rw_hint,
            )
            r2 = srv.verify_theorem(
                "double_nat_thm",
                "theorem double_nat_thm (n : Nat) : doubleNat n = 2 * n",
                "simp [doubleNat, Nat.two_mul]",
            )
            r3 = srv.verify_theorem(
                "add_assoc_comm_thm",
                "theorem add_assoc_comm_thm (a b c : Nat) : a + b + c = c + (a + b)",
                "exact Nat.add_comm (a + b) c",
            )
            live["persistent_lsp"] = {
                "boot_ms": round(srv.boot_ms, 2),
                "incremental_ms": [round(r1.elapsed_ms, 2), round(r2.elapsed_ms, 2), round(r3.elapsed_ms, 2)],
                "avg_incremental_ms": round((r1.elapsed_ms + r2.elapsed_ms + r3.elapsed_ms) / 3.0, 2),
                "all_ok": bool(r1.ok and r2.ok and r3.ok),
            }

        # End-to-end clean-room bundle + manifest verification
        with tempfile.TemporaryDirectory(prefix="lean_forge_bench_bundle_") as td:
            td_path = Path(td)
            (td_path / "CleanProofs.lean").write_text(src, encoding="utf-8")
            bres = bundle_directory(td_path, max_workers=2)
            mcheck = verify_manifest(td_path, bres.manifest_path)
            live["bundle"] = {
                "ok": bres.ok,
                "manifest_verified": mcheck["ok"],
                "wall_ms": bres.manifest["wall_ms"],
            }

    summary = {
        "poisoned_corpus": self_test,
        "audit_ms_per_file": round(audit_ms, 4),
        "trie_lookup_us": round(trie_lookup_us, 2),
        "ident_complete_us": round(ident_complete_us, 2),
        "egraph_saturate_and_hint_ms": round(egraph_ms, 3),
        "egraph_rw_hint": rw_hint,
        "egraph_calc_preview": calc_hint,
        "live_lean": live,
    }
    print(json.dumps(summary, indent=2))
    ok = self_test["ok"] and (not verifier.has_lean or live["single_file"]["ok"])
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
