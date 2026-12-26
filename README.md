# lean-forge v1.2.0

**Standalone, zero-dependency Lean 4 formal-verification toolkit** for catching specification cheating and vacuity, auditing compiled Lean `.olean` environments, accelerating multi-file verification, and producing clean-room release bundles.

Pure Python standard library core (`dependencies = []`, Python 3.10+, MIT license).

---

## Why `lean-forge`?

Formal-verification pipelines — especially those pairing Lean 4 with automated theorem provers or LLM agents — fail in two recurring ways:

1. **Silent proof & specification cheating**: A file compiles cleanly, yet smuggles in `sorry`, `admit`, `native_decide`, `@[extern]`, `unsafe`, `set_option ... false`, contradictory hypotheses (`0 = 1`, `a < b ∧ b < a`), trivial `True` goals, shadowed core definitions (`def Nat.Prime ... := True`), macro-generated axioms, toolchain-module spoofing (`Init.lean`), or unwitnessed phantom quantifiers (where an assumed function never appears in the conclusion and has no existence proof).
2. **Slow verification & ad-hoc release artifacts**: Cold-spawning `lean` on every proof attempt costs hundreds of milliseconds per theorem, multi-file repositories need topological `LEAN_PATH` builds, and sharing verified Lean code lacks a standard tamper-evident manifest tying SHA-256 checksums, Lean version, compiled `Environment` axiom walks, and `leanchecker --fresh` replay together.

`lean-forge` packages six focused, zero-dependency modules plus a CLI and MCP server:

| Module | What it does |
| --- | --- |
| `lean_forge.audit` | Hostile proof-integrity & spec-vacuity auditor, SHA-256 Trusted Definition Base (TDB) lockfiles, and a built-in 17-fixture adversarial self-test corpus. |
| `lean_forge.golden_collimator` | Golden-Library Faithfulness Collimator: declaration-level SHA-256 statement locks (ignoring proof refactors while catching spec drift), parallel live Lean 4 planted-mutant collimation (`drop_hypothesis`, `flip_relation`, `weaken_bound`, `mutate_def_clause`), non-degenerate concrete witness auditing, and transitive `min`-capped faithfulness graphs with zero proof-progress bleed. |
| `lean_forge.env_audit` | Post-elaboration Lean `Environment` constant walker (inspects compiled `.olean` binaries for transitive `sorryAx`, `ofReduceBool`/`trustCompiler`, custom axioms, `opaque`/`unsafe`/`extern`, and spoofed toolchain modules) plus topological multi-file `LEAN_PATH` dependency resolution. |
| `lean_forge.verify` | Fail-closed `LeanVerifier` (`lean -DwarningAsError=true` + `leanchecker --fresh` + compiled `Environment` walk + `#print axioms`), topological-wave `ParallelLeanPool`, and `PersistentLeanServer` (warm in-RAM LSP verification in ~5 ms/theorem). |
| `lean_forge.accel` | Dependency-free `MacroPrefixTrie` (alpha-invariant goal-signature tactic caching & identifier prefix autocomplete) and `RewriteEGraph` (β-NF algebraic equality saturation emitting Lean 4 `rw`/`calc` hints). |
| `lean_forge.multi_kernel` | Six-kernel paranoid proof replay (`Lean default`, `Lean paranoid`, independent Rust `nanoda`, verified `lean4lean`, formally verified `con-leche` + Rust `con-ron`) over `leanexport` NDJSON proof cones, plus `lake comparator` frozen `Challenge.lean` judging. |
| `lean_forge.bundle` | One-command multi-file clean-room release bundler generating `VERIFICATION_MANIFEST.json` + `VERIFICATION_SUMMARY.md` (with `Env Audit` column) and SHA-256 tamper verification. |

---

## Installation

```bash
pip install -e packages/lean-forge
```

Requires Python 3.10+. Live verification commands use your installed `lean` and `leanchecker` binaries (discovered automatically on `PATH` or `~/.elan/bin`). Static auditing, TDB lockfiles, `MacroPrefixTrie`, and `RewriteEGraph` require **no Lean installation at all**.

---

## Measured Performance

Measured on Apple Silicon (`arm64-apple-darwin`) with `Lean 4.36.0` (`examples/benchmark_audit_and_verify.py` & `examples/clean_proofs.lean`):

| Benchmark | Measured Result |
| --- | --- |
| Poisoned-corpus self-test (17 cheats + 3 clean controls) | **17/17 caught** (0 FN, 0 FP) |
| Static hostile audit latency (`clean_proofs.lean`) | **1.43 ms / file** |
| `MacroPrefixTrie` goal-signature tactic lookup | **9.03 µs** |
| `MacroPrefixTrie` identifier prefix completion | **2.89 µs** |
| `RewriteEGraph` saturation + Lean `rw`/`calc` hint | **20.66 ms** |
| Cold `lean -DwarningAsError=true` compile (3 theorems) | **366.2 ms** |
| Independent `leanchecker --fresh` kernel replay (`prelude` file) | **2,498.6 ms** |
| `#print axioms` verification (`propext` only) | **368.5 ms** |
| `ParallelLeanPool` (4 files concurrently, full `lean` + `leanchecker --fresh` + axioms) | **3,792.1 ms** (**948.0 ms / file effective**) |
| `PersistentLeanServer` warm LSP incremental verify | **5.49 ms / theorem** avg (`1,637 ms` one-time boot) |
| Clean-room `bundle_directory` + `verify_manifest` | **3,567.2 ms** (`PASS`) |

> **Tip on `leanchecker --fresh` speed:** Files starting with `prelude` and targeted `Init.*` imports replay cleanly under `leanchecker --fresh` in ~1–2.5 s. Files that implicitly import all of `Init` (or Mathlib) can pass `--fast-leanchecker` (`leanchecker_fresh=False`) to run module-level independent kernel replay in ~1 s while keeping full `#print axioms` checks active.

---

## Quickstart

### CLI (`lean-forge`)

```bash
# 1. Run the built-in 17-cheat adversarial self-test
lean-forge audit --self-test

# 2. Audit Lean files for cheats, spec vacuity, and comment/Unicode smuggling
lean-forge audit examples/clean_proofs.lean

# 3. Lock frozen specification/challenge files with a SHA-256 TDB lockfile
lean-forge audit Challenge.lean --create-lock tdb.lock.json --root .
lean-forge audit Challenge.lean --tdb-lock tdb.lock.json --root .

# 4. Full parallel verification: hostile audit + lean + leanchecker --fresh + #print axioms
lean-forge verify examples/clean_proofs.lean --workers 4

# 5. Generate a reproducible clean-room release bundle + verify its manifest
lean-forge bundle examples/ --out release_manifest/
lean-forge bundle examples/ --verify-manifest release_manifest/VERIFICATION_MANIFEST.json

# 6. Run the built-in live benchmark
lean-forge bench

# 7. Golden-Library Faithfulness Collimator: statement lock, planted mutants & faithfulness graph
lean-forge lock MyLib.lean --create-lock stmt.lock.json
lean-forge lock MyLib.lean --verify-lock stmt.lock.json
lean-forge collimator MyLib.lean --target my_theorem --workers 4
lean-forge faithfulness --scores scores.json --files MyLib.lean DepLib.lean
```

### Python API

```python
from lean_forge import (
    Const,
    LeanVerifier,
    MacroPrefixTrie,
    PersistentLeanServer,
    RewriteEGraph,
    Var,
    audit_source,
    binop,
    bundle_directory,
    standard_nat_algebra_rules,
)

# 1. Hostile audit catches vacuous hypotheses even when Lean would accept the proof
rep = audit_source("theorem sneaky (h : 0 = 1) : 2 + 2 = 5 := by cases h\n")
assert not rep.ok
assert "vacuous_hypothesis" in rep.issue_codes

# 2. Generate verified Lean 4 rewrite & calc hints with RewriteEGraph
a, b = Var("a"), Var("b")
lhs, rhs = binop("+", binop("+", a, Const("0")), b), binop("+", b, a)
eg = RewriteEGraph(standard_nat_algebra_rules())
eg.add(lhs)
eg.add(rhs)
eg.saturate(max_iters=3)
rw_hint = eg.emit_lean_rw_hint(lhs, rhs)  # "rw [Nat.add_comm, Nat.add_zero]"
calc_hint = eg.emit_lean_calc(lhs, rhs)

# 3. Verify incrementally in ~5 ms/theorem using a warm Lean 4 LSP server
with PersistentLeanServer(preamble="def doubleNat (n : Nat) : Nat := n + n") as srv:
    res = srv.verify_theorem(
        "demo_comm",
        "theorem demo_comm (a b : Nat) : (a + 0) + b = b + a",
        rw_hint,
    )
    assert res.ok

# 4. Cache verified tactic prefixes for instant alpha-invariant reuse
trie = MacroPrefixTrie()
trie.record("forall (a b : Nat), (a + 0) + b = b + a", rw_hint, elapsed_ms=res.elapsed_ms)
best = trie.lookup("forall (x y : Nat), (x + 0) + y = y + x", top_k=1)

# 5. Full cold audit + lean + leanchecker --fresh + #print axioms
verifier = LeanVerifier(strict_warnings=True, run_leanchecker=True, check_axioms=True)
full_res = verifier.verify_file("examples/clean_proofs.lean")
assert full_res.ok
```

### Minimal Stdlib MCP Server (`lean-forge-mcp`)

`lean-forge-mcp` speaks JSON-RPC 2.0 over stdio (both newline-delimited JSON and `Content-Length` framing) with zero external dependencies and exposes:

- `lean_forge_audit`
- `lean_forge_env_audit`
- `lean_forge_verify`
- `lean_forge_bundle`
- `lean_forge_self_test`
- `lean_forge_egraph_hints`
- `lean_forge_collimator` (`lock_create`, `lock_verify`, `witness_audit`, `collimator`, `faithfulness`)

Example MCP client config:

```json
{
  "mcpServers": {
    "lean-forge": {
      "command": "lean-forge-mcp"
    }
  }
}
```

---

## Adversarial Patterns Detected by `lean_forge.audit`

The built-in `POISONED_CORPUS` verifies 17 distinct attack vectors (0 false negatives, 0 false positives on clean controls including comments/strings mentioning forbidden keywords):

- Direct escape hatches: `sorry`, `admit`, `sorryAx`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`
- Unsound declarations: custom `axiom`, `@[extern]`, `@[implemented_by]`, `unsafe`, `partial theorem`, `partial def`, bodyless `opaque`
- Compiler-flag disabling: `set_option warningAsError false`, `set_option linter.* false`, `set_option debug.skipKernelTC true`, `set_option debug.proofAsSorry true`
- Smuggling tricks: nested/unclosed block comment smuggling, stray `-/` delimiters, Trojan Source Unicode bidi/zero-width control characters
- Specification vacuity: `False` / `0 = 1` / contradictory order hypotheses (`a < b` and `b < a`), trivial conclusions (`True`, `x = x`), trivial predicate definitions (`def IsPrime _ := True`), shadowed core identifiers (`Nat.Prime`, `Eq`), and unwitnessed phantom quantifiers (where an assumed function never appears in the conclusion and has no existence proof in the file)
- Statement/TDB tampering: missing expected theorems, altered theorem signatures, and SHA-256 TDB lockfile mismatches

---

## Development & Tests

```bash
PYTHONPATH=packages/lean-forge/src pytest -q -W error packages/lean-forge/tests
PYTHONPATH=packages/lean-forge/src python3 packages/lean-forge/examples/benchmark_audit_and_verify.py
```

---

## License

MIT — see [LICENSE](LICENSE).
