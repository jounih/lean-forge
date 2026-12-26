"""Command-line interface for ``lean-forge`` (`audit`, `verify`, `env-audit`, `bundle`, `lock`, `collimator`, `faithfulness`, `bench`)."""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

from .accel import (
    App,
    Const,
    Lam,
    MacroPrefixTrie,
    RewriteEGraph,
    Var,
    binop,
    standard_nat_algebra_rules,
)
from .audit import (
    CLEAN_CONTROL_CORPUS,
    audit_file,
    audit_project,
    audit_source,
    create_tdb_lockfile,
    run_poisoned_corpus_self_test,
    verify_tdb_lockfile,
)
from .benchmark_audit import (
    audit_benchmark_directory,
    render_scorecard_markdown,
    write_scorecard_outputs,
)
from .bundle import bundle_directory, discover_lean_files, verify_manifest
from .env_audit import audit_file_environment
from .golden_collimator import (
    FaithfulnessWeights,
    StatementLock,
    audit_witnesses,
    compute_faithfulness_graph,
    run_collimator,
    verify_statement_lock,
)
from .multi_kernel import (
    run_challenge_comparator,
    verify_export_multi_kernel,
    verify_file_multi_kernel,
    verify_module_multi_kernel,
)
from .verify import LeanVerifier, ParallelLeanPool, PersistentLeanServer


def _collect_target_files(paths: Sequence[str]) -> List[Path]:
    found: List[Path] = []
    for raw in paths:
        p = Path(raw)
        if p.is_dir():
            found.extend(discover_lean_files(p))
        elif p.is_file():
            found.append(p)
        else:
            raise FileNotFoundError(f"Path not found: {raw}")
    return found


def _cmd_audit(args: argparse.Namespace) -> int:
    if args.self_test:
        rep = run_poisoned_corpus_self_test()
        if args.json:
            print(json.dumps(rep, indent=2))
        else:
            status = "PASS" if rep["ok"] else "FAIL"
            print(
                f"[{status}] Poisoned-corpus self-test: "
                f"{rep['poisoned_caught']}/{rep['poisoned_total']} cheats caught "
                f"(FN={rep['false_negatives']}), "
                f"{rep['clean_passed']}/{rep['clean_total']} clean controls passed "
                f"(FP={rep['false_positives']})"
            )
        return 0 if rep["ok"] else 1

    if args.create_lock:
        root = Path(args.root or ".").resolve()
        files = _collect_target_files(args.paths)
        lock = create_tdb_lockfile(root, files, output_path=args.create_lock)
        if args.json:
            print(json.dumps(lock, indent=2))
        else:
            print(f"Wrote TDB SHA-256 lockfile ({len(lock['files'])} files) -> {args.create_lock}")
        return 0

    if args.tdb_lock and not args.paths:
        root = Path(args.root or ".").resolve()
        res = verify_tdb_lockfile(root, args.tdb_lock)
        if args.json:
            print(json.dumps(res.to_dict(), indent=2))
        else:
            print(f"[{'PASS' if res.ok else 'FAIL'}] TDB lockfile check ({res.checked_files} files)")
        return 0 if res.ok else 1

    files = _collect_target_files(args.paths)
    if not files:
        print("No .lean files specified. Pass paths or --self-test.", file=sys.stderr)
        return 2

    tdb_res = None
    if args.tdb_lock:
        root = Path(args.root or ".").resolve()
        tdb_res = verify_tdb_lockfile(root, args.tdb_lock)

    if getattr(args, "project", False) and len(files) > 1:
        reports = audit_project(files, strict_partial=not args.allow_partial_def)
    else:
        reports = [audit_file(f, strict_partial=not args.allow_partial_def) for f in files]
    all_clean = all(r.clean for r in reports) and (tdb_res is None or tdb_res.ok)

    if args.json:
        payload: Dict[str, Any] = {
            "ok": all_clean,
            "files": [r.to_dict() for r in reports],
        }
        if tdb_res is not None:
            payload["tdb_lock"] = tdb_res.to_dict()
        print(json.dumps(payload, indent=2))
    else:
        for r in reports:
            tag = "CLEAN" if r.clean else r.severity.upper()
            print(f"[{tag}] {r.source_path} ({len(r.declared_theorems)} theorems, {len(r.issues)} issues)")
            for iss in r.issues:
                loc = f"L{iss.line} " if iss.line is not None else ""
                print(f"  - {loc}[{iss.severity}] {iss.code}: {iss.message}")
        if tdb_res is not None and not tdb_res.ok:
            print(f"[FAIL] TDB lockfile mismatch: {tdb_res.mismatches or tdb_res.missing_files}")
    return 0 if all_clean else 1


def _cmd_verify(args: argparse.Namespace) -> int:
    files = _collect_target_files(args.paths)
    if not files:
        print("No .lean files found to verify.", file=sys.stderr)
        return 2

    verifier = LeanVerifier(
        strict_warnings=not args.no_strict_warnings,
        run_leanchecker=args.leanchecker,
        leanchecker_fresh=not args.fast_leanchecker,
        allow_missing_leanchecker=args.allow_missing_leanchecker,
        check_axioms=not args.no_axioms,
        check_environment=not args.no_env_audit,
        allow_degraded_env_audit=args.allow_degraded_env_audit,
        timeout_s=args.timeout,
    )
    pool = ParallelLeanPool(max_workers=args.workers, verifier=verifier)
    results_map, wall_ms = pool.verify_files(files)
    ordered = [results_map[str(f)] for f in files]
    all_ok = all(r.ok for r in ordered)

    if args.json:
        print(
            json.dumps(
                {
                    "ok": all_ok,
                    "lean_version": verifier.lean_version,
                    "wall_ms": round(wall_ms, 2),
                    "files": [r.to_dict() for r in ordered],
                },
                indent=2,
            )
        )
    else:
        print(f"Lean toolchain: {verifier.lean_version}")
        for r in ordered:
            chk = "PASS" if r.passed_leanchecker is True else ("SKIP" if r.passed_leanchecker is None else "FAIL")
            env_s = "PASS" if r.passed_env_audit is True else ("SKIP" if r.passed_env_audit is None else "FAIL")
            ax = "PASS" if r.passed_axioms is True else ("SKIP" if r.passed_axioms is None else "FAIL")
            ax_detail = ""
            if r.axioms is not None:
                uniq_ax = sorted({a for axs in r.axioms.axioms_by_theorem.values() for a in axs})
                ax_set = ", ".join(uniq_ax) if uniq_ax else "none"
                ax_detail = f"({r.axiom_check_ms:.1f}ms, {{{ax_set}}})"
            print(
                f"[{'PASS' if r.ok else 'FAIL'}] {r.source_path} | "
                f"audit={'PASS' if r.passed_audit else 'FAIL'} "
                f"lean={r.lean_compile_ms:.1f}ms "
                f"leanchecker={chk}({r.leanchecker_ms:.1f}ms) "
                f"env_audit={env_s} "
                f"axioms={ax}{ax_detail}"
            )
            for err in r.errors:
                print(f"  ! {err}")
        print(f"Total: {sum(1 for r in ordered if r.ok)}/{len(ordered)} verified in {wall_ms:.1f} ms")
    return 0 if all_ok else 1


def _cmd_env_audit(args: argparse.Namespace) -> int:
    files = _collect_target_files(args.paths)
    if not files:
        print("No .lean files found for env-audit.", file=sys.stderr)
        return 2
    reports = [
        audit_file_environment(
            f,
            project_root=args.project_root,
            timeout_s=args.timeout,
            allow_degraded=args.allow_degraded_env_audit,
        )
        for f in files
    ]
    all_ok = all(r.ok for r in reports)
    if args.json:
        print(json.dumps({"ok": all_ok, "files": [r.to_dict() for r in reports]}, indent=2))
    else:
        for f, r in zip(files, reports):
            print(
                f"[{'PASS' if r.ok else 'FAIL'}] {f} | backend={r.backend} "
                f"theorems={len(r.audited_theorems)} visited={r.constants_visited} "
                f"findings={len(r.findings)} ({r.elapsed_ms:.1f}ms)"
            )
            for fd in r.findings:
                print(f"  - [{fd.kind}] {fd.theorem} -> {fd.constant}: {fd.detail}")
            if r.error:
                print(f"  ! {r.error}")
    return 0 if all_ok else 1


def _cmd_bundle(args: argparse.Namespace) -> int:
    if args.verify_manifest:
        res = verify_manifest(args.directory, args.verify_manifest)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            print(f"[{'PASS' if res['ok'] else 'FAIL'}] Manifest check ({res['checked_files']} files)")
            if res["mismatched_files"]:
                print(f"  Mismatched: {res['mismatched_files']}")
            if res["missing_files"]:
                print(f"  Missing: {res['missing_files']}")
            if res["extra_files"]:
                print(f"  Extra: {res['extra_files']}")
        return 0 if res["ok"] else 1

    res = bundle_directory(
        args.directory,
        output_dir=args.out,
        strict_warnings=not args.no_strict_warnings,
        run_leanchecker=args.leanchecker,
        leanchecker_fresh=not args.fast_leanchecker,
        allow_missing_leanchecker=args.allow_missing_leanchecker,
        check_axioms=not args.no_axioms,
        check_environment=not args.no_env_audit,
        max_workers=args.workers,
        tdb_lockfile=args.tdb_lock,
        timeout_s=args.timeout,
    )
    if args.json:
        print(json.dumps(res.to_dict(), indent=2))
    else:
        m = res.manifest
        print(
            f"[{'PASS' if res.ok else 'FAIL'}] Bundled {m['n_passed']}/{m['n_files']} files "
            f"in {m['wall_ms']:.1f} ms"
        )
        print(f"  Manifest: {res.manifest_path}")
        print(f"  Summary:  {res.summary_path}")
    return 0 if res.ok else 1


def run_benchmark() -> Dict[str, Any]:
    """Run live audit, poisoned-corpus, prefix-trie, e-graph, and real Lean 4 benchmarks."""
    # 1. Poisoned corpus self-test
    self_test = run_poisoned_corpus_self_test()

    # 2. Audit latency (ms/file) over 200 iterations on clean fixtures
    sample_src = CLEAN_CONTROL_CORPUS[1].source
    n_audit = 200
    t0 = time.perf_counter()
    for _ in range(n_audit):
        rep = audit_source(sample_src)
        assert rep.clean
    audit_ms_per_file = ((time.perf_counter() - t0) * 1e3) / n_audit

    # 3. MacroPrefixTrie lookup latency (µs)
    trie = MacroPrefixTrie(
        active_identifiers=[f"macro_nat_rule_{i}" for i in range(200)]
    )
    for i in range(60):
        trie.record(
            f"forall (x y : Nat), x + y + {i} = y + x + {i}",
            "rw [Nat.add_comm x y]",
            elapsed_ms=12.0,
            theorem_name=f"thm_{i}",
        )
    query_goal = "forall (a b : Nat), a + b + 0 = b + a + 0"
    n_trie = 2000
    t0 = time.perf_counter()
    for _ in range(n_trie):
        hits = trie.lookup(query_goal, top_k=3)
        assert hits
    trie_lookup_us = ((time.perf_counter() - t0) * 1e6) / n_trie

    # 4. RewriteEGraph saturation + Lean calc hint emission (µs)
    a, b = Var("a"), Var("b")
    lhs = binop("+", binop("+", a, Const("0")), b)
    rhs = binop("+", b, a)
    n_eg = 100
    t0 = time.perf_counter()
    calc_hint = ""
    rw_hint = ""
    for _ in range(n_eg):
        eg = RewriteEGraph(standard_nat_algebra_rules())
        eg.add(lhs)
        eg.add(rhs)
        eg.saturate(max_iters=3, max_nodes=400)
        assert eg.are_equivalent(lhs, rhs)
        rw_hint = eg.emit_lean_rw_hint(lhs, rhs) or ""
        calc_hint = eg.emit_lean_calc(lhs, rhs) or ""
    egraph_ms = ((time.perf_counter() - t0) * 1e3) / n_eg

    # 5. Live Lean 4 + leanchecker --fresh + PersistentLeanServer benchmark
    bench_lean_src = (
        "prelude\n"
        "import Init.Data.Nat.Basic\n"
        "import Init.Data.Nat.Lemmas\n\n"
        + sample_src
    )
    verifier = LeanVerifier(strict_warnings=True, run_leanchecker=True, check_axioms=True)
    live_verify: Dict[str, Any] = {"lean_available": verifier.has_lean, "lean_version": verifier.lean_version}
    if verifier.has_lean:
        vr = verifier.verify_source(bench_lean_src, module_name="BenchClean")
        live_verify.update({
            "ok": vr.ok,
            "lean_compile_ms": round(vr.lean_compile_ms, 2),
            "leanchecker_ms": round(vr.leanchecker_ms, 2),
            "axiom_check_ms": round(vr.axiom_check_ms, 2),
            "total_ms": round(vr.total_ms, 2),
            "passed_leanchecker": vr.passed_leanchecker,
            "passed_axioms": vr.passed_axioms,
            "axioms": vr.axioms.to_dict()["axioms_by_theorem"] if vr.axioms else {},
        })
        with PersistentLeanServer(preamble="def doubleNat (n : Nat) : Nat := n + n") as srv:
            r1 = srv.verify_theorem(
                "bench_inc_1",
                "theorem bench_inc_1 (a b : Nat) : a + 0 + b = b + a",
                rw_hint or "rw [Nat.add_zero, Nat.add_comm]",
            )
            r2 = srv.verify_theorem(
                "bench_inc_2",
                "theorem bench_inc_2 (n : Nat) : doubleNat n = 2 * n",
                "simp [doubleNat, Nat.two_mul]",
            )
            live_verify["lsp_boot_ms"] = round(srv.boot_ms, 2)
            live_verify["lsp_incremental_avg_ms"] = round((r1.elapsed_ms + r2.elapsed_ms) / 2.0, 2)
            live_verify["lsp_both_ok"] = bool(r1.ok and r2.ok)

    return {
        "self_test": self_test,
        "audit_ms_per_file": round(audit_ms_per_file, 4),
        "trie_lookup_us": round(trie_lookup_us, 2),
        "egraph_saturate_and_hint_ms": round(egraph_ms, 3),
        "egraph_rw_hint": rw_hint,
        "egraph_calc_lines": len(calc_hint.splitlines()),
        "live_verify": live_verify,
    }


def _cmd_lock(args: argparse.Namespace) -> int:
    if args.create:
        files = _collect_target_files(args.paths)
        if not files:
            print("No .lean files specified to lock.", file=sys.stderr)
            return 2
        root = Path(args.root).resolve() if args.root else None
        lock = StatementLock.from_files(
            files,
            root_dir=root,
            lock_definitions=not args.header_only,
            include_private=not args.public_only,
        )
        lock.save(args.create)
        if args.json:
            print(json.dumps(lock.to_dict(), indent=2))
        else:
            print(
                f"[LOCKED] Wrote StatementLock ({lock.total_declarations} declarations "
                f"across {len(lock.files)} file(s)) -> {args.create}"
            )
        return 0

    if args.verify:
        root = Path(args.root).resolve() if args.root else None
        if len(args.paths) == 1:
            target: Any = Path(args.paths[0])
        elif len(args.paths) > 1:
            files = _collect_target_files(args.paths)
            target = {
                (f.resolve().relative_to(root).as_posix() if root is not None else f.resolve().as_posix()): f.read_text(
                    encoding="utf-8"
                )
                for f in files
            }
        else:
            target = root if root is not None else Path(".")
        diff = verify_statement_lock(
            args.verify,
            target,
            root_dir=root,
            allow_added=not args.strict_added,
        )
        if args.json:
            print(json.dumps(diff.to_dict(), indent=2))
        else:
            tag = "PASS" if diff.ok else "FAIL"
            print(
                f"[{tag}] StatementLock check: {len(diff.unchanged)}/{diff.checked} unchanged, "
                f"{len(diff.drifted)} drifted, {len(diff.missing)} missing, {len(diff.added)} added"
            )
            for dr in diff.drifted:
                print(f"  ~ DRIFT {dr.name} ({dr.kind}):")
                for ln in dr.diff.splitlines():
                    print(f"      {ln}")
            for ms in diff.missing:
                print(f"  - MISSING {ms}")
        return 0 if diff.ok else 1

    print("Specify either --create LOCKFILE or --verify LOCKFILE.", file=sys.stderr)
    return 2


def _cmd_collimator(args: argparse.Namespace) -> int:
    target_path = Path(args.file)
    if not target_path.is_file():
        print(f"File not found: {args.file}", file=sys.stderr)
        return 2
    source = target_path.read_text(encoding="utf-8")
    harness_src = Path(args.harness).read_text(encoding="utf-8") if args.harness else ""
    witness_src = Path(args.witness_file).read_text(encoding="utf-8") if args.witness_file else None

    w_rep = None
    if args.witness_audit or witness_src is not None:
        w_rep = audit_witnesses(
            source,
            witness_source=witness_src,
            witness_path=args.witness_file,
            source_path=str(target_path),
            lake_dir=args.lake_dir,
            compile_witness=bool(args.compile_witness),
            timeout_s=args.timeout,
        )

    col_rep = None
    if not args.witness_only:
        col_rep = run_collimator(
            source,
            harness_source=harness_src,
            target_decls=args.target or None,
            operators=args.operator or None,
            max_mutants=args.max_mutants,
            lake_dir=args.lake_dir,
            timeout_s=args.timeout,
            max_workers=args.workers,
            min_mutation_score=args.min_score,
            separate_harness=args.separate_harness,
            module_name=args.module_name,
        )

    ok = (col_rep.ok if col_rep is not None else True) and (w_rep.ok if w_rep is not None else True)
    if args.json:
        payload: Dict[str, Any] = {"ok": ok, "file": str(target_path)}
        if col_rep is not None:
            payload["collimator"] = col_rep.to_dict()
        if w_rep is not None:
            payload["witness_audit"] = w_rep.to_dict()
        print(json.dumps(payload, indent=2))
    else:
        if col_rep is not None:
            status = "PASS" if col_rep.ok else "FAIL"
            print(
                f"[{status}] Collimator {target_path}: canonical={'PASS' if col_rep.canonical_passed else 'FAIL'} "
                f"({col_rep.canonical_elapsed_ms:.1f}ms), "
                f"killed={col_rep.mutants_killed}/{col_rep.total_mutants} "
                f"(score={col_rep.mutation_score:.1%}, lean={col_rep.lean_version})"
            )
            if col_rep.canonical_error:
                print(f"  ! {col_rep.canonical_error}")
            for s in col_rep.surviving_mutants:
                print(f"  ~ SURVIVED [{s.operator}] {s.mutant_id}: {s.description}")
        if w_rep is not None:
            wstatus = "PASS" if w_rep.ok else "WARN"
            print(
                f"[{wstatus}] Witness audit: structures={w_rep.structures_witnessed_nondegenerate}/{w_rep.structures_total}, "
                f"theorems={w_rep.theorems_witnessed_nondegenerate}/{w_rep.theorems_total}, "
                f"unexercised_hyps={len(w_rep.unexercised_hypotheses)}, "
                f"compiled={w_rep.witness_compiled}"
            )
            for iss in w_rep.issues:
                if iss.severity in ("critical", "warning"):
                    print(f"  - [{iss.severity}] {iss.code}: {iss.message}")
    return 0 if ok else 1


def _cmd_faithfulness(args: argparse.Namespace) -> int:
    data = json.loads(Path(args.spec_json).read_text(encoding="utf-8"))
    modules = data.get("modules", {})
    imports = data.get("imports", {})
    weights_raw = data.get("weights")
    weights = (
        FaithfulnessWeights(
            tests=float(weights_raw.get("tests", 0.25)),
            mutants_killed=float(weights_raw.get("mutants_killed", 0.30)),
            audit_clean=float(weights_raw.get("audit_clean", 0.25)),
            semantic_agreement=float(weights_raw.get("semantic_agreement", 0.20)),
        )
        if isinstance(weights_raw, dict)
        else None
    )
    pinnacles = args.pinnacle or data.get("pinnacles")
    rep = compute_faithfulness_graph(
        modules,
        imports,
        weights=weights,
        pinnacles=pinnacles,
    )
    if args.json:
        print(json.dumps(rep.to_dict(), indent=2))
    else:
        print(f"Faithfulness Graph ({len(rep.modules)} modules, global_min={rep.global_min_score:.4f})")
        for p in rep.pinnacles:
            ps = rep.pinnacle_summary[p]
            cap_note = f"CAPPED by {ps['bottlenecks']}" if ps["capped_by_dependency"] else f"self ({ps['bottlenecks']})"
            print(
                f"  [PINNACLE] {p}: local={ps['local_score']:.4f} -> capped={ps['capped_score']:.4f} "
                f"({cap_note}, weakest={ps['bottleneck_weakest_channels']})"
            )
    return 0


def _cmd_multikernel(args: argparse.Namespace) -> int:
    if args.from_export:
        rep = verify_export_multi_kernel(
            args.from_export,
            target_module=args.module or "<export>",
            target_constants=args.constant,
            lake_dir=args.lake_dir,
            toolchain_spec=args.toolchain,
            paranoid=not args.no_paranoid,
            use_sandbox=args.sandbox,
            timeout_s=args.timeout,
        )
    elif args.lake_dir and args.module:
        rep = verify_module_multi_kernel(
            args.module,
            lake_dir=args.lake_dir,
            target_constants=args.constant,
            source_path=args.file,
            paranoid=not args.no_paranoid,
            use_sandbox=args.sandbox,
            run_static_audit=not args.no_static_audit,
            keep_export_path=args.keep_export,
            timeout_s=args.timeout,
        )
    elif args.file:
        rep = verify_file_multi_kernel(
            args.file,
            module_name=args.module,
            target_constants=args.constant,
            toolchain_spec=args.toolchain,
            paranoid=not args.no_paranoid,
            strict_warnings=not args.no_strict_warnings,
            run_static_audit=not args.no_static_audit,
            use_sandbox=args.sandbox,
            timeout_s=args.timeout,
        )
    else:
        print("Pass a .lean file, --from-export, or --lake-dir + --module.", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(rep.to_dict(), indent=2))
    else:
        status = "PASS" if rep.ok else "FAIL"
        print(
            f"[{status}] {rep.target_module} ({len(rep.passed_kernels)}/{len(rep.kernels)} kernels passed, "
            f"{rep.elapsed_ms:.0f} ms, axioms={list(rep.axioms_used)})"
        )
        for kname, kv in rep.kernels.items():
            dc = f" ({kv.declarations_checked} decls)" if kv.declarations_checked is not None else ""
            print(f"  - {kname}: {kv.judgement}{dc}")
        for err in rep.errors:
            print(f"  ! {err}")
    return 0 if rep.ok else 1


def _cmd_comparator(args: argparse.Namespace) -> int:
    rep = run_challenge_comparator(
        args.challenge_module,
        args.solution_module,
        args.theorem,
        lake_dir=args.lake_dir,
        paranoid=not args.no_paranoid,
        use_sandbox=args.sandbox,
        timeout_s=args.timeout,
    )
    if args.json:
        print(json.dumps(rep.to_dict(), indent=2))
    else:
        status = "PASS" if rep.ok else "FAIL"
        print(
            f"[{status}] comparator {rep.solution_module} vs {rep.challenge_module} "
            f"({len(rep.theorems)} theorems, {rep.elapsed_ms:.0f} ms, axioms={list(rep.axioms_used)})"
        )
        for kname, kv in rep.kernels.items():
            print(f"  - {kname}: {kv.judgement}")
        for err in rep.errors:
            print(f"  ! {err}")
    return 0 if rep.ok else 1


def _cmd_benchmark_audit(args: argparse.Namespace) -> int:
    sc = audit_benchmark_directory(
        args.target,
        max_files=args.max_files,
        live_verify=args.live_verify,
        run_multi_kernel=args.multi_kernel,
        timeout_s=args.timeout,
    )
    if args.json_out or args.md_out:
        write_scorecard_outputs(sc, json_out=args.json_out, md_out=args.md_out)
    if args.json:
        print(json.dumps(sc.to_dict(), indent=2))
    else:
        print(render_scorecard_markdown(sc))
    return 0 if sc.flagged_files == 0 else 1


def _cmd_bench(args: argparse.Namespace) -> int:
    data = run_benchmark()
    if args.json:
        print(json.dumps(data, indent=2))
    else:
        st = data["self_test"]
        lv = data["live_verify"]
        print("=== lean-forge benchmark ===")
        print(f"Poisoned-corpus catch rate: {st['poisoned_caught']}/{st['poisoned_total']} (FN={st['false_negatives']}, FP={st['false_positives']})")
        print(f"Static audit latency:       {data['audit_ms_per_file']:.4f} ms/file")
        print(f"MacroPrefixTrie lookup:     {data['trie_lookup_us']:.2f} us")
        print(f"RewriteEGraph sat+hint:     {data['egraph_saturate_and_hint_ms']:.3f} ms ({data['egraph_rw_hint']})")
        if lv.get("lean_available"):
            print(f"Lean toolchain:             {lv['lean_version']}")
            print(
                f"Cold lean + leanchecker:    compile={lv['lean_compile_ms']:.1f} ms, "
                f"leanchecker --fresh={lv['leanchecker_ms']:.1f} ms, "
                f"axioms={lv['axiom_check_ms']:.1f} ms (ok={lv['ok']})"
            )
            print(
                f"Warm LSP server:            boot={lv.get('lsp_boot_ms', 0.0):.1f} ms, "
                f"incremental={lv.get('lsp_incremental_avg_ms', 0.0):.1f} ms/theorem (ok={lv.get('lsp_both_ok')})"
            )
        else:
            print("Lean toolchain:             unavailable")
    return 0 if data["self_test"]["ok"] else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="lean-forge",
        description="Lean 4 hostile spec-vacuity auditor, parallel kernel verifier, and release bundler.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_aud = sub.add_parser("audit", help="Run hostile TDB & spec-vacuity audit on .lean files")
    p_aud.add_argument("paths", nargs="*", help="Files or directories to audit")
    p_aud.add_argument("--self-test", action="store_true", help="Run built-in poisoned-corpus self-test")
    p_aud.add_argument("--tdb-lock", help="Verify against an existing TDB SHA-256 lockfile JSON")
    p_aud.add_argument("--create-lock", help="Create a TDB SHA-256 lockfile JSON for the given files")
    p_aud.add_argument("--root", help="Root directory for relative lockfile paths")
    p_aud.add_argument("--allow-partial-def", action="store_true", help="Downgrade partial def from critical to warning")
    p_aud.add_argument(
        "--project",
        action="store_true",
        help="Resolve existence/constructive witnesses across all supplied sibling .lean files",
    )
    p_aud.add_argument("--json", action="store_true", help="Output JSON")
    p_aud.set_defaults(func=_cmd_audit)

    p_ver = sub.add_parser("verify", help="Audit and verify .lean files with lean + leanchecker --fresh + axioms")
    p_ver.add_argument("paths", nargs="+", help="Files or directories to verify")
    p_ver.add_argument("--workers", type=int, default=4, help="Parallel worker count")
    p_ver.add_argument("--timeout", type=float, default=60.0, help="Per-file timeout in seconds")
    p_ver.add_argument(
        "--leanchecker",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Run leanchecker replay (default: enabled; use --no-leanchecker to skip)",
    )
    p_ver.add_argument("--fast-leanchecker", action="store_true", help="Use module-only leanchecker (omit --fresh)")
    p_ver.add_argument("--allow-missing-leanchecker", action="store_true", help="Do not fail if leanchecker binary is missing")
    p_ver.add_argument("--no-strict-warnings", action="store_true", help="Disable -DwarningAsError=true")
    p_ver.add_argument("--no-axioms", action="store_true", help="Skip #print axioms check")
    p_ver.add_argument("--no-env-audit", action="store_true", help="Skip compiled Lean Environment constant walk")
    p_ver.add_argument("--allow-degraded-env-audit", action="store_true", help="Permit degraded Environment audit when lean is missing")
    p_ver.add_argument("--json", action="store_true", help="Output JSON")
    p_ver.set_defaults(func=_cmd_verify)

    p_ea = sub.add_parser("env-audit", help="Run compiled Lean 4 Environment constant walker on .lean files")
    p_ea.add_argument("paths", nargs="+", help="Files or directories to audit")
    p_ea.add_argument("--project-root", help="Optional Lean project root directory")
    p_ea.add_argument("--timeout", type=float, default=60.0, help="Per-file timeout in seconds")
    p_ea.add_argument("--allow-degraded-env-audit", action="store_true", help="Permit degraded mode if lean is unavailable")
    p_ea.add_argument("--json", action="store_true", help="Output JSON")
    p_ea.set_defaults(func=_cmd_env_audit)

    p_bun = sub.add_parser("bundle", help="Audit, verify, and bundle a directory into VERIFICATION_MANIFEST.json")
    p_bun.add_argument("directory", help="Directory containing .lean proofs")
    p_bun.add_argument("--out", help="Output directory for manifest & summary (defaults to target directory)")
    p_bun.add_argument("--workers", type=int, default=4, help="Parallel worker count")
    p_bun.add_argument("--timeout", type=float, default=60.0, help="Per-file timeout in seconds")
    p_bun.add_argument("--tdb-lock", help="Optional TDB SHA-256 lockfile to check before bundling")
    p_bun.add_argument("--verify-manifest", help="Verify directory files against an existing VERIFICATION_MANIFEST.json")
    p_bun.add_argument(
        "--leanchecker",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Run leanchecker replay (default: enabled; use --no-leanchecker to skip)",
    )
    p_bun.add_argument("--fast-leanchecker", action="store_true", help="Use module-only leanchecker (omit --fresh)")
    p_bun.add_argument("--allow-missing-leanchecker", action="store_true", help="Do not fail if leanchecker binary is missing")
    p_bun.add_argument("--no-strict-warnings", action="store_true", help="Disable -DwarningAsError=true")
    p_bun.add_argument("--no-axioms", action="store_true", help="Skip #print axioms check")
    p_bun.add_argument("--no-env-audit", action="store_true", help="Skip compiled Lean Environment constant walk")
    p_bun.add_argument("--json", action="store_true", help="Output JSON")
    p_bun.set_defaults(func=_cmd_bundle)

    p_lock = sub.add_parser("lock", help="Freeze and verify Lean 4 statement/definition SHA-256 signatures")
    p_lock.add_argument("paths", nargs="*", help="Lean files or directories")
    p_lock.add_argument("--create", help="Write StatementLock JSON to this path")
    p_lock.add_argument("--verify", help="Verify current files against an existing StatementLock JSON")
    p_lock.add_argument("--root", help="Optional root directory for relative file keys")
    p_lock.add_argument("--header-only", action="store_true", help="Hash only declaration headers even for defs/structures")
    p_lock.add_argument("--public-only", action="store_true", help="Exclude private declarations from lock")
    p_lock.add_argument("--strict-added", action="store_true", help="Fail verification if new declarations were added")
    p_lock.add_argument("--json", action="store_true", help="Output JSON")
    p_lock.set_defaults(func=_cmd_lock)

    p_col = sub.add_parser("collimator", help="Run planted-mutant collimator and witness degeneracy audit in Lean 4")
    p_col.add_argument("file", help="Target .lean file")
    p_col.add_argument("--harness", help="Optional Lean test/witness harness file appended to target")
    p_col.add_argument("--target", action="append", help="Specific declaration name(s) to mutate (repeatable)")
    p_col.add_argument("--operator", action="append", help="Mutation operator(s) to enable (repeatable)")
    p_col.add_argument("--lake-dir", help="Lake project directory (uses `lake env` Lean toolchain and LEAN_PATH)")
    p_col.add_argument("--max-mutants", type=int, default=16, help="Maximum planted mutants to test")
    p_col.add_argument("--min-score", type=float, default=1.0, help="Minimum mutation kill ratio required to pass")
    p_col.add_argument("--workers", type=int, default=4, help="Parallel Lean worker count")
    p_col.add_argument("--timeout", type=float, default=120.0, help="Per-compile timeout in seconds")
    p_col.add_argument("--separate-harness", action="store_true", help="Compile mutated module to .olean before running harness")
    p_col.add_argument("--module-name", help="Dotted Lean module name when using --separate-harness")
    p_col.add_argument("--witness-audit", action="store_true", help="Also run non-degenerate witness & hypothesis audit")
    p_col.add_argument("--witness-only", action="store_true", help="Run only witness audit without mutation loop")
    p_col.add_argument("--witness-file", help="Optional external witness .lean file to audit (and optionally compile)")
    p_col.add_argument("--compile-witness", action="store_true", help="Compile witness file live in Lean 4")
    p_col.add_argument("--json", action="store_true", help="Output JSON")
    p_col.set_defaults(func=_cmd_collimator)

    p_faith = sub.add_parser("faithfulness", help="Compute dependency-capped faithfulness scores across a module DAG")
    p_faith.add_argument("spec_json", help="JSON file containing `modules`, `imports`, and optional `weights`/`pinnacles`")
    p_faith.add_argument("--pinnacle", action="append", help="Override pinnacle module(s) (repeatable)")
    p_faith.add_argument("--json", action="store_true", help="Output JSON")
    p_faith.set_defaults(func=_cmd_faithfulness)

    p_mk = sub.add_parser(
        "multikernel",
        help="Replay a Lean 4 file, module, or NDJSON export across all 6 independent kernels (nanoda, lean4lean, con-leche, con-ron, paranoid, default)",
    )
    p_mk.add_argument("file", nargs="?", help="Standalone .lean file (or source file for static audit alongside --lake-dir/--module)")
    p_mk.add_argument("--lake-dir", help="Lake project directory")
    p_mk.add_argument("--module", help="Dotted Lean module name")
    p_mk.add_argument("--constant", action="append", help="Scope leanexport to specific theorem/constant name(s) (repeatable)")
    p_mk.add_argument("--from-export", help="Verify an existing leanexport NDJSON file directly")
    p_mk.add_argument("--keep-export", help="Save generated NDJSON export to this path")
    p_mk.add_argument("--toolchain", help="Explicit Lean toolchain spec or prefix directory")
    p_mk.add_argument("--no-paranoid", action="store_true", help="Run default Lean kernel only")
    p_mk.add_argument("--no-static-audit", action="store_true", help="Skip static hostile audit before export")
    p_mk.add_argument("--no-strict-warnings", action="store_true", help="Disable -DwarningAsError=true for standalone compile")
    p_mk.add_argument("--sandbox", action="store_true", help="Use bwrap sandbox (Linux only)")
    p_mk.add_argument("--timeout", type=float, default=600.0, help="Timeout in seconds")
    p_mk.add_argument("--json", action="store_true", help="Output JSON")
    p_mk.set_defaults(func=_cmd_multikernel)

    p_cmp = sub.add_parser("comparator", help="Judge a solution module against a frozen Challenge module across all 6 kernels")
    p_cmp.add_argument("--lake-dir", required=True, help="Lake project directory")
    p_cmp.add_argument("--challenge-module", required=True, help="Trusted Challenge module name")
    p_cmp.add_argument("--solution-module", required=True, help="Untrusted Solution module name")
    p_cmp.add_argument("--theorem", action="append", required=True, help="Theorem name(s) to compare (repeatable)")
    p_cmp.add_argument("--no-paranoid", action="store_true", help="Run default kernel only")
    p_cmp.add_argument("--sandbox", action="store_true", help="Use bwrap sandbox (Linux only)")
    p_cmp.add_argument("--timeout", type=float, default=600.0, help="Timeout in seconds")
    p_cmp.add_argument("--json", action="store_true", help="Output JSON")
    p_cmp.set_defaults(func=_cmd_comparator)

    p_ba = sub.add_parser("benchmark-audit", help="Audit a directory of Lean 4 files and emit a JSON/Markdown spec-vacuity scorecard")
    p_ba.add_argument("target", help="Directory containing Lean 4 files (e.g. miniF2F, PutnamBench, lean/)")
    p_ba.add_argument("--max-files", type=int, default=None, help="Optional cap on number of files to audit")
    p_ba.add_argument("--live-verify", action="store_true", help="Also run live lean + leanchecker verification when available")
    p_ba.add_argument("--multi-kernel", action="store_true", help="Also run multi-kernel replay when leanexport is available")
    p_ba.add_argument("--timeout", type=float, default=120.0, help="Per-file timeout in seconds")
    p_ba.add_argument("--json-out", default=None, help="Write machine-readable JSON scorecard to path")
    p_ba.add_argument("--md-out", default=None, help="Write Markdown scorecard table to path")
    p_ba.add_argument("--json", action="store_true", help="Print JSON scorecard to stdout")
    p_ba.set_defaults(func=_cmd_benchmark_audit)

    p_bench = sub.add_parser("bench", help="Run audit, trie, e-graph, and live Lean verification benchmark")
    p_bench.add_argument("--json", action="store_true", help="Output JSON")
    p_bench.set_defaults(func=_cmd_bench)

    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
