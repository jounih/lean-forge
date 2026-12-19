"""Fast Dependency-Free Proof Acceleration Helpers: Tactic Prefix Trie & Rewrite E-Graph.

Pure Python stdlib primitives designed for microsecond-level proof search acceleration:
1. ``MacroPrefixTrie``:
   - Goal-signature tactic prefix cache & ranker: normalizes Lean 4 goal signatures into
     structural token skeletons and indexes verified tactic prefixes in a trie for
     sub-10 µs exact & longest-prefix retrieval ranked by success rate and brevity.
   - Identifier prefix trie: O(len(prefix)) valid lemma/macro autocompletion for constrained
     neural or symbolic decoding.
2. ``RewriteEGraph``:
   - Microsecond-level hash-consed e-graph with capture-avoiding β-normal-form reduction,
     union-find congruence closure, schematic bidirectional rewrite saturation, minimum-size
     AST extraction, and proof-forest path reconstruction that emits ready-to-paste Lean 4
     ``calc`` blocks and ``rw [...]`` tactic hints.
"""

from __future__ import annotations

import math
import re
from collections import deque
from dataclasses import dataclass, field
from typing import Any, Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

# ===========================================================================
# 1. Goal-Signature Tactic Prefix Trie & Identifier Autocomplete (`MacroPrefixTrie`)
# ===========================================================================

_GOAL_TOKEN_RE = re.compile(
    r"∀|∃|→|↔|≤|≥|≠|∧|∨|¬|:=|->|<=|>=|!=|[A-Za-z_][A-Za-z0-9_'.]*|\d+|[()\[\]{}:,=+\-*/]"
)
_LEAN_KEYWORDS: frozenset[str] = frozenset({
    "forall", "exists", "fun", "let", "in", "by", "if", "then", "else", "match", "with",
    "Nat", "Int", "Bool", "Prop", "Type", "List", "Fin", "Option", "String", "True", "False",
    "Eq", "And", "Or", "Not", "Iff",
})
_THEOREM_DECL_RE = re.compile(r"^(\s*(?:theorem|lemma)\s+)[A-Za-z_][A-Za-z0-9_']*")


def anonymize_theorem_signature(theorem_sig: str, replacement: str = "goal") -> str:
    """Replace the theorem name in a Lean signature with ``replacement`` to avoid name leakage."""
    return _THEOREM_DECL_RE.sub(rf"\1{replacement}", theorem_sig.strip(), count=1)


def normalize_goal_signature(goal: str) -> Tuple[str, ...]:
    """Convert a Lean 4 goal signature into a binder-alpha-invariant structural token sequence.

    Variables are canonicalized to ``$0``, ``$1``, ... in order of first appearance while
    preserving Lean core types, logical connectives, operators, and qualified library names.
    """
    raw_tokens = _GOAL_TOKEN_RE.findall(goal)
    var_map: Dict[str, str] = {}
    out: List[str] = []
    for tok in raw_tokens:
        if tok in _LEAN_KEYWORDS or "." in tok or tok[0].isupper() or not tok[0].isalpha():
            out.append(tok)
        else:
            if tok not in var_map:
                var_map[tok] = f"${len(var_map)}"
            out.append(var_map[tok])
    return tuple(out)


@dataclass
class CachedTacticEntry:
    """Verified tactic prefix cached inside ``MacroPrefixTrie``."""

    tactic_prefix: str
    goal_skeleton: Tuple[str, ...]
    success_count: int = 1
    total_ms: float = 0.0
    theorem_examples: List[str] = field(default_factory=list)

    @property
    def avg_ms(self) -> float:
        return self.total_ms / max(1, self.success_count)

    @property
    def score(self) -> float:
        """Higher is better: favors frequently verified, concise tactic prefixes."""
        length_penalty = 1.0 + 0.04 * len(self.tactic_prefix.splitlines()) + 0.002 * len(self.tactic_prefix)
        return (1.0 + math.log1p(self.success_count)) / length_penalty

    def to_dict(self) -> Dict[str, Any]:
        return {
            "tactic_prefix": self.tactic_prefix,
            "goal_skeleton": list(self.goal_skeleton),
            "success_count": self.success_count,
            "total_ms": round(self.total_ms, 3),
            "theorem_examples": list(self.theorem_examples),
        }


class _GoalTrieNode:
    __slots__ = ("children", "entries")

    def __init__(self) -> None:
        self.children: Dict[str, _GoalTrieNode] = {}
        self.entries: Dict[str, CachedTacticEntry] = {}


class _CharTrieNode:
    __slots__ = ("children", "terminal")

    def __init__(self) -> None:
        self.children: Dict[str, _CharTrieNode] = {}
        self.terminal: Optional[str] = None


class MacroPrefixTrie:
    """Fast stdlib prefix trie for verified Lean 4 tactic reuse & lemma identifier completion."""

    def __init__(self, active_identifiers: Iterable[str] = ()) -> None:
        self._goal_root = _GoalTrieNode()
        self._ident_root = _CharTrieNode()
        self._n_cached_entries = 0
        self._identifiers: Set[str] = set()
        for ident in active_identifiers:
            self.add_identifier(ident)

    # --- Identifier prefix autocomplete ---

    def add_identifier(self, name: str) -> None:
        clean = name.strip()
        if not clean or clean in self._identifiers:
            return
        self._identifiers.add(clean)
        node = self._ident_root
        for ch in clean:
            nxt = node.children.get(ch)
            if nxt is None:
                nxt = _CharTrieNode()
                node.children[ch] = nxt
            node = nxt
        node.terminal = clean

    def complete_identifier(self, prefix: str, *, limit: int = 16) -> List[str]:
        """Return up to ``limit`` declared identifiers starting with ``prefix`` in lexicographic order."""
        node = self._ident_root
        for ch in prefix:
            nxt = node.children.get(ch)
            if nxt is None:
                return []
            node = nxt
        results: List[str] = []

        def _dfs(cur: _CharTrieNode) -> None:
            if len(results) >= limit:
                return
            if cur.terminal is not None:
                results.append(cur.terminal)
                if len(results) >= limit:
                    return
            for ch in sorted(cur.children):
                _dfs(cur.children[ch])
                if len(results) >= limit:
                    return

        _dfs(node)
        return results

    def is_valid_identifier_prefix(self, prefix: str) -> bool:
        """O(len(prefix)) membership check used to constrain identifier decoding."""
        node = self._ident_root
        for ch in prefix:
            nxt = node.children.get(ch)
            if nxt is None:
                return False
            node = nxt
        return True

    @property
    def n_identifiers(self) -> int:
        return len(self._identifiers)

    # --- Goal-signature tactic prefix caching & ranking ---

    def record(
        self,
        goal_signature: str,
        tactic_prefix: str,
        *,
        elapsed_ms: float = 0.0,
        theorem_name: Optional[str] = None,
    ) -> CachedTacticEntry:
        """Insert or reinforce a verified tactic prefix for ``goal_signature``."""
        skel = normalize_goal_signature(goal_signature)
        tac = tactic_prefix.strip()
        if not tac:
            raise ValueError("tactic_prefix must be non-empty")

        node = self._goal_root
        for tok in skel:
            nxt = node.children.get(tok)
            if nxt is None:
                nxt = _GoalTrieNode()
                node.children[tok] = nxt
            node = nxt

        entry = node.entries.get(tac)
        if entry is None:
            entry = CachedTacticEntry(
                tactic_prefix=tac,
                goal_skeleton=skel,
                success_count=1,
                total_ms=float(elapsed_ms),
                theorem_examples=[theorem_name] if theorem_name else [],
            )
            node.entries[tac] = entry
            self._n_cached_entries += 1
        else:
            entry.success_count += 1
            entry.total_ms += float(elapsed_ms)
            if theorem_name and theorem_name not in entry.theorem_examples and len(entry.theorem_examples) < 8:
                entry.theorem_examples.append(theorem_name)
        return entry

    def lookup(
        self,
        goal_signature: str,
        *,
        top_k: int = 5,
        allow_prefix_fallback: bool = True,
    ) -> List[Tuple[CachedTacticEntry, float]]:
        """Return ranked ``(entry, match_score)`` pairs for ``goal_signature``.

        Checks exact normalized-skeleton match first; when ``allow_prefix_fallback=True``,
        also collects tactics along the deepest matching structural prefix so related goals
        immediately reuse proven tactic skeletons.
        """
        skel = normalize_goal_signature(goal_signature)
        node = self._goal_root
        path_nodes: List[Tuple[int, _GoalTrieNode]] = [(0, node)]
        matched_depth = 0
        for depth, tok in enumerate(skel, start=1):
            nxt = node.children.get(tok)
            if nxt is None:
                break
            node = nxt
            matched_depth = depth
            path_nodes.append((depth, node))

        scored: Dict[str, Tuple[CachedTacticEntry, float]] = {}
        denom = max(1, len(skel))

        # 1. Exact or ancestor prefix hits
        if matched_depth == len(skel) and node.entries:
            for tac, entry in node.entries.items():
                scored[tac] = (entry, entry.score * 2.0)

        if allow_prefix_fallback and len(scored) < top_k:
            # Ancestor entries along matched prefix
            for depth, pnode in reversed(path_nodes):
                if depth == 0:
                    continue
                ratio = depth / denom
                for tac, entry in pnode.entries.items():
                    s = entry.score * ratio
                    prev = scored.get(tac)
                    if prev is None or s > prev[1]:
                        scored[tac] = (entry, s)
            # Bounded BFS below deepest matched prefix node (sibling/extension goals)
            if matched_depth > 0:
                base_ratio = matched_depth / denom
                q: deque[Tuple[int, _GoalTrieNode]] = deque([(0, node)])
                visited = 0
                while q and visited < 64:
                    dist, cur = q.popleft()
                    visited += 1
                    if dist > 0 and cur.entries:
                        penalty = base_ratio / (1.0 + 0.25 * dist)
                        for tac, entry in cur.entries.items():
                            s = entry.score * penalty
                            prev = scored.get(tac)
                            if prev is None or s > prev[1]:
                                scored[tac] = (entry, s)
                    if dist < 6:
                        for child in cur.children.values():
                            q.append((dist + 1, child))

        ranked = sorted(scored.values(), key=lambda pair: (-pair[1], len(pair[0].tactic_prefix)))
        return ranked[:top_k]

    @property
    def n_cached_entries(self) -> int:
        return self._n_cached_entries

    def to_dict(self) -> Dict[str, Any]:
        entries: List[Dict[str, Any]] = []

        def _collect(cur: _GoalTrieNode) -> None:
            for e in cur.entries.values():
                entries.append(e.to_dict())
            for child in cur.children.values():
                _collect(child)

        _collect(self._goal_root)
        return {
            "schema": "lean-forge.prefix-trie.v1",
            "identifiers": sorted(self._identifiers),
            "entries": entries,
        }

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "MacroPrefixTrie":
        trie = cls(active_identifiers=data.get("identifiers", ()))
        for raw in data.get("entries", ()):
            skel = tuple(raw["goal_skeleton"])
            node = trie._goal_root
            for tok in skel:
                nxt = node.children.get(tok)
                if nxt is None:
                    nxt = _GoalTrieNode()
                    node.children[tok] = nxt
                node = nxt
            entry = CachedTacticEntry(
                tactic_prefix=str(raw["tactic_prefix"]),
                goal_skeleton=skel,
                success_count=int(raw.get("success_count", 1)),
                total_ms=float(raw.get("total_ms", 0.0)),
                theorem_examples=list(raw.get("theorem_examples", [])),
            )
            node.entries[entry.tactic_prefix] = entry
            trie._n_cached_entries += 1
        return trie


# ===========================================================================
# 2. Proof-Producing Algebraic & β-NF Rewrite E-Graph (`RewriteEGraph`)
# ===========================================================================


class Expr:
    """Base AST node for ``RewriteEGraph``."""


@dataclass(frozen=True)
class Var(Expr):
    name: str

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class Const(Expr):
    name: str

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class App(Expr):
    op: str
    args: Tuple[Expr, ...]

    def __str__(self) -> str:
        if self.op in ("+", "*", "-", "/") and len(self.args) == 2:
            return f"({self.args[0]} {self.op} {self.args[1]})"
        if not self.args:
            return self.op
        inner = " ".join(str(a) for a in self.args)
        return f"({self.op} {inner})"


@dataclass(frozen=True)
class Lam(Expr):
    param: str
    body: Expr

    def __str__(self) -> str:
        return f"(fun {self.param} => {self.body})"


def binop(op: str, lhs: Expr, rhs: Expr) -> App:
    return App(op, (lhs, rhs))


def expr_size(e: Expr) -> int:
    if isinstance(e, (Var, Const)):
        return 1
    if isinstance(e, Lam):
        return 1 + expr_size(e.body)
    if isinstance(e, App):
        return 1 + sum(expr_size(a) for a in e.args)
    raise TypeError(f"Unknown Expr: {e!r}")


def free_vars(e: Expr) -> FrozenSet[str]:
    if isinstance(e, Var):
        return frozenset((e.name,))
    if isinstance(e, Const):
        return frozenset()
    if isinstance(e, App):
        out: Set[str] = set()
        for a in e.args:
            out.update(free_vars(a))
        return frozenset(out)
    if isinstance(e, Lam):
        return free_vars(e.body) - {e.param}
    raise TypeError(f"Unknown Expr: {e!r}")


def _fresh_name(base: str, used: Set[str]) -> str:
    k = 1
    while f"{base}_{k}" in used:
        k += 1
    return f"{base}_{k}"


def subst(e: Expr, mapping: Dict[str, Expr]) -> Expr:
    """Capture-avoiding simultaneous substitution."""
    if not mapping:
        return e
    if isinstance(e, Var):
        return mapping.get(e.name, e)
    if isinstance(e, Const):
        return e
    if isinstance(e, App):
        return App(e.op, tuple(subst(a, mapping) for a in e.args))
    if isinstance(e, Lam):
        sub_map = {k: v for k, v in mapping.items() if k != e.param}
        if not sub_map:
            return e
        captured: Set[str] = set()
        for v in sub_map.values():
            captured.update(free_vars(v))
        if e.param not in captured:
            return Lam(e.param, subst(e.body, sub_map))
        used = captured | set(free_vars(e.body)) | set(sub_map.keys()) | {e.param}
        fresh = _fresh_name(e.param, used)
        sub_renamed = dict(sub_map)
        sub_renamed[e.param] = Var(fresh)
        return Lam(fresh, subst(e.body, sub_renamed))
    raise TypeError(f"Unknown Expr: {e!r}")


def beta_nf(e: Expr, *, fuel: int = 10_000) -> Expr:
    """Compute leftmost-outermost β-normal form for ``App('@', (Lam(x, body), arg))`` redexes."""

    def _step(cur: Expr) -> Optional[Expr]:
        if isinstance(cur, App):
            if cur.op == "@" and len(cur.args) == 2 and isinstance(cur.args[0], Lam):
                lam = cur.args[0]
                return subst(lam.body, {lam.param: cur.args[1]})
            for idx, arg in enumerate(cur.args):
                nxt = _step(arg)
                if nxt is not None:
                    new_args = cur.args[:idx] + (nxt,) + cur.args[idx + 1 :]
                    return App(cur.op, new_args)
            return None
        if isinstance(cur, Lam):
            nxt = _step(cur.body)
            return Lam(cur.param, nxt) if nxt is not None else None
        return None

    cur = e
    for _ in range(fuel):
        nxt = _step(cur)
        if nxt is None:
            return cur
        cur = nxt
    raise RuntimeError("beta_nf fuel exhausted")


def canonical_key(e: Expr) -> Tuple[Any, ...]:
    """Binder-independent de Bruijn key for exact α-equivalence."""

    def _go(t: Expr, env: Tuple[str, ...]) -> Tuple[Any, ...]:
        if isinstance(t, Var):
            for depth, b in enumerate(reversed(env)):
                if b == t.name:
                    return ("BVar", depth)
            return ("FVar", t.name)
        if isinstance(t, Const):
            return ("Const", t.name)
        if isinstance(t, App):
            return ("App", t.op, tuple(_go(a, env) for a in t.args))
        if isinstance(t, Lam):
            return ("Lam", _go(t.body, env + (t.param,)))
        raise TypeError(f"Unknown Expr: {t!r}")

    return _go(e, ())


def format_lean_expr(e: Expr, *, parent_prec: int = 0) -> str:
    """Render an ``Expr`` as clean, idiomatic Lean 4 arithmetic/lambda syntax."""
    if isinstance(e, (Var, Const)):
        return e.name
    if isinstance(e, Lam):
        s = f"fun {e.param} => {format_lean_expr(e.body, parent_prec=0)}"
        return f"({s})" if parent_prec > 0 else s
    if isinstance(e, App):
        if e.op in ("+", "-") and len(e.args) == 2:
            prec = 10
            s = f"{format_lean_expr(e.args[0], parent_prec=prec)} {e.op} {format_lean_expr(e.args[1], parent_prec=prec + 1)}"
            return f"({s})" if prec < parent_prec else s
        if e.op in ("*", "/") and len(e.args) == 2:
            prec = 20
            s = f"{format_lean_expr(e.args[0], parent_prec=prec)} {e.op} {format_lean_expr(e.args[1], parent_prec=prec + 1)}"
            return f"({s})" if prec < parent_prec else s
        if e.op == "@" and len(e.args) == 2:
            s = f"{format_lean_expr(e.args[0], parent_prec=30)} {format_lean_expr(e.args[1], parent_prec=31)}"
            return f"({s})" if 30 < parent_prec else s
        if not e.args:
            return e.op
        args_s = " ".join(format_lean_expr(a, parent_prec=31) for a in e.args)
        s = f"{e.op} {args_s}"
        return f"({s})" if 30 < parent_prec else s
    raise TypeError(f"Unknown Expr: {e!r}")


@dataclass(frozen=True)
class RewriteRule:
    """Named schematic algebraic/logical rewrite rule mapped to a Lean 4 lemma name."""

    name: str
    lhs: Expr
    rhs: Expr
    pattern_vars: Tuple[str, ...] = ()
    bidirectional: bool = True
    lean_lemma: Optional[str] = None

    @property
    def lemma_ref(self) -> str:
        return self.lean_lemma or self.name


@dataclass(frozen=True)
class ExplainStep:
    """Single justified rewrite step returned by ``RewriteEGraph.explain``."""

    src: Expr
    dst: Expr
    rule_name: str
    lean_lemma: str
    direction: str  # "fwd" | "bwd" | "congr" | "beta"

    def lean_rw_token(self) -> str:
        if self.direction == "bwd":
            return f"← {self.lean_lemma}"
        return self.lean_lemma


def standard_nat_algebra_rules() -> Tuple[RewriteRule, ...]:
    """Zero-Mathlib ``Init`` Lean 4 ``Nat`` algebraic rewrite rules for instant ``calc``/``rw`` hints."""
    a, b, c = Var("a"), Var("b"), Var("c")
    z, one = Const("0"), Const("1")
    return (
        RewriteRule("add_comm", binop("+", a, b), binop("+", b, a), ("a", "b"), False, "Nat.add_comm"),
        RewriteRule("add_assoc", binop("+", binop("+", a, b), c), binop("+", a, binop("+", b, c)), ("a", "b", "c"), True, "Nat.add_assoc"),
        RewriteRule("add_zero", binop("+", a, z), a, ("a",), True, "Nat.add_zero"),
        RewriteRule("zero_add", binop("+", z, a), a, ("a",), True, "Nat.zero_add"),
        RewriteRule("mul_comm", binop("*", a, b), binop("*", b, a), ("a", "b"), False, "Nat.mul_comm"),
        RewriteRule("mul_assoc", binop("*", binop("*", a, b), c), binop("*", a, binop("*", b, c)), ("a", "b", "c"), True, "Nat.mul_assoc"),
        RewriteRule("mul_one", binop("*", a, one), a, ("a",), True, "Nat.mul_one"),
        RewriteRule("one_mul", binop("*", one, a), a, ("a",), True, "Nat.one_mul"),
        RewriteRule("mul_zero", binop("*", a, z), z, ("a",), False, "Nat.mul_zero"),
        RewriteRule("zero_mul", binop("*", z, a), z, ("a",), False, "Nat.zero_mul"),
        RewriteRule(
            "mul_add",
            binop("*", a, binop("+", b, c)),
            binop("+", binop("*", a, b), binop("*", a, c)),
            ("a", "b", "c"),
            True,
            "Nat.mul_add",
        ),
        RewriteRule(
            "add_mul",
            binop("*", binop("+", a, b), c),
            binop("+", binop("*", a, c), binop("*", b, c)),
            ("a", "b", "c"),
            True,
            "Nat.add_mul",
        ),
    )


class RewriteEGraph:
    """Microsecond-level hash-consed e-graph with β-NF normalization and Lean 4 ``calc``/``rw`` hint emission."""

    def __init__(self, rules: Sequence[RewriteRule] = ()) -> None:
        self._parent: Dict[int, int] = {}
        self._class_nodes: Dict[int, Set[Tuple[Any, ...]]] = {}
        self._class_rep: Dict[int, Expr] = {}
        self._hashcons: Dict[Tuple[Any, ...], int] = {}
        self._node_expr: Dict[Tuple[Any, ...], Expr] = {}
        self._next_cid = 0

        # Spanning proof graph over canonical expression keys for path explanation
        self._pf_parent: Dict[Tuple[Any, ...], Tuple[Any, ...]] = {}
        self._pf_expr: Dict[Tuple[Any, ...], Expr] = {}
        self._pf_adj: Dict[Tuple[Any, ...], List[Tuple[Tuple[Any, ...], ExplainStep, bool]]] = {}

        self._rules: List[RewriteRule] = []
        for r in rules:
            self.add_rule(r)

    def add_rule(self, rule: RewriteRule) -> None:
        self._rules.append(rule)

    def _new_class(self, rep: Expr) -> int:
        cid = self._next_cid
        self._next_cid += 1
        self._parent[cid] = cid
        self._class_nodes[cid] = set()
        self._class_rep[cid] = rep
        return cid

    def find(self, cid: int) -> int:
        root = cid
        while self._parent[root] != root:
            root = self._parent[root]
        cur = cid
        while self._parent[cur] != root:
            nxt = self._parent[cur]
            self._parent[cur] = root
            cur = nxt
        return root

    def _pf_ensure(self, e: Expr) -> Tuple[Any, ...]:
        k = canonical_key(e)
        if k not in self._pf_parent:
            self._pf_parent[k] = k
            self._pf_expr[k] = e
            self._pf_adj[k] = []
        return k

    def _pf_find(self, k: Tuple[Any, ...]) -> Tuple[Any, ...]:
        r = k
        while self._pf_parent[r] != r:
            r = self._pf_parent[r]
        cur = k
        while self._pf_parent[cur] != r:
            nxt = self._pf_parent[cur]
            self._pf_parent[cur] = r
            cur = nxt
        return r

    def _pf_link(self, step: ExplainStep) -> bool:
        ks = self._pf_ensure(step.src)
        kd = self._pf_ensure(step.dst)
        rs, rd = self._pf_find(ks), self._pf_find(kd)
        if rs == rd:
            return False
        self._pf_parent[rd] = rs
        self._pf_adj[ks].append((kd, step, False))
        self._pf_adj[kd].append((ks, step, True))
        return True

    def _add_enode(self, enode: Tuple[Any, ...], concrete: Expr) -> int:
        if enode in self._hashcons:
            cid = self.find(self._hashcons[enode])
            existing = self._node_expr[enode]
            if canonical_key(existing) != canonical_key(concrete):
                self._pf_link(
                    ExplainStep(
                        src=concrete,
                        dst=existing,
                        rule_name="congr",
                        lean_lemma="congr",
                        direction="congr",
                    )
                )
            if expr_size(concrete) < expr_size(self._class_rep[cid]):
                self._class_rep[cid] = concrete
            return cid
        cid = self._new_class(concrete)
        self._hashcons[enode] = cid
        self._class_nodes[cid].add(enode)
        self._node_expr[enode] = concrete
        self._pf_ensure(concrete)
        return cid

    def add(self, expr: Expr) -> int:
        """β-normalize and hash-cons ``expr`` into the e-graph, returning its e-class id."""
        nf = beta_nf(expr)
        if canonical_key(nf) != canonical_key(expr):
            self._pf_link(
                ExplainStep(src=expr, dst=nf, rule_name="beta", lean_lemma="rfl", direction="beta")
            )

        def _insert(t: Expr) -> int:
            if isinstance(t, Var):
                return self._add_enode(("Var", t.name), t)
            if isinstance(t, Const):
                return self._add_enode(("Const", t.name), t)
            if isinstance(t, Lam):
                bc = self.find(_insert(t.body))
                return self._add_enode(("Lam", t.param, bc), t)
            if isinstance(t, App):
                child_ids = tuple(self.find(_insert(a)) for a in t.args)
                return self._add_enode(("App", t.op, child_ids), t)
            raise TypeError(f"Unknown Expr: {t!r}")

        return self.find(_insert(nf))

    def _union_classes(self, a: int, b: int) -> int:
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return ra
        if len(self._class_nodes[ra]) < len(self._class_nodes[rb]):
            ra, rb = rb, ra
        self._parent[rb] = ra
        self._class_nodes[ra].update(self._class_nodes[rb])
        if expr_size(self._class_rep[rb]) < expr_size(self._class_rep[ra]):
            self._class_rep[ra] = self._class_rep[rb]
        del self._class_nodes[rb]
        return ra

    def merge(self, a: Expr, b: Expr, *, rule_name: str = "given", lean_lemma: str = "rfl", direction: str = "fwd") -> int:
        """Merge the e-classes of ``a`` and ``b`` and record the justification edge."""
        ca = self.add(a)
        cb = self.add(b)
        na, nb = beta_nf(a), beta_nf(b)
        self._pf_link(
            ExplainStep(src=na, dst=nb, rule_name=rule_name, lean_lemma=lean_lemma, direction=direction)
        )
        root = self._union_classes(ca, cb)
        self.rebuild()
        return root

    def rebuild(self) -> int:
        """Restore hash-consing and congruence closure across merged e-classes."""
        merges = 0
        changed = True
        while changed:
            changed = False
            new_hc: Dict[Tuple[Any, ...], int] = {}
            new_expr: Dict[Tuple[Any, ...], Expr] = {}
            for enode, old_cid in list(self._hashcons.items()):
                root_cid = self.find(old_cid)
                t_node = self._node_expr[enode]
                if enode[0] == "App":
                    c_node: Tuple[Any, ...] = ("App", enode[1], tuple(self.find(c) for c in enode[2]))
                elif enode[0] == "Lam":
                    c_node = ("Lam", enode[1], self.find(enode[2]))
                else:
                    c_node = enode

                if c_node in new_hc:
                    ex_cid = self.find(new_hc[c_node])
                    ex_term = new_expr[c_node]
                    if canonical_key(t_node) != canonical_key(ex_term):
                        self._pf_link(
                            ExplainStep(
                                src=t_node,
                                dst=ex_term,
                                rule_name="congr",
                                lean_lemma="congr",
                                direction="congr",
                            )
                        )
                    if ex_cid != root_cid:
                        root_cid = self._union_classes(ex_cid, root_cid)
                        new_hc[c_node] = root_cid
                        merges += 1
                        changed = True
                    if expr_size(t_node) < expr_size(ex_term):
                        new_expr[c_node] = t_node
                else:
                    new_hc[c_node] = root_cid
                    new_expr[c_node] = t_node

            self._hashcons = new_hc
            self._node_expr = new_expr
            final_nodes: Dict[int, Set[Tuple[Any, ...]]] = {}
            for c_node, cid in self._hashcons.items():
                r = self.find(cid)
                self._hashcons[c_node] = r
                final_nodes.setdefault(r, set()).add(c_node)
            self._class_nodes = final_nodes
        return merges

    def _ematch(
        self,
        pat: Expr,
        cid: int,
        pat_vars: FrozenSet[str],
        env: Dict[str, int],
    ) -> List[Dict[str, int]]:
        root = self.find(cid)
        if isinstance(pat, Var) and pat.name in pat_vars:
            bound = env.get(pat.name)
            if bound is None:
                nxt = dict(env)
                nxt[pat.name] = root
                return [nxt]
            return [env] if self.find(bound) == root else []

        results: List[Dict[str, int]] = []
        for enode in self._class_nodes.get(root, ()):
            if isinstance(pat, Var) and enode == ("Var", pat.name):
                results.append(env)
            elif isinstance(pat, Const) and enode == ("Const", pat.name):
                results.append(env)
            elif isinstance(pat, App) and enode[0] == "App" and enode[1] == pat.op and len(enode[2]) == len(pat.args):
                envs = [env]
                for sub_p, sub_c in zip(pat.args, enode[2]):
                    next_envs: List[Dict[str, int]] = []
                    for cur_e in envs:
                        next_envs.extend(self._ematch(sub_p, sub_c, pat_vars, cur_e))
                    envs = next_envs
                    if not envs:
                        break
                results.extend(envs)
        return results

    def _instantiate_from_env(self, pat: Expr, env: Dict[str, int], pat_vars: FrozenSet[str]) -> Expr:
        if isinstance(pat, Var) and pat.name in pat_vars:
            return self._class_rep[self.find(env[pat.name])]
        if isinstance(pat, (Var, Const)):
            return pat
        if isinstance(pat, App):
            return App(pat.op, tuple(self._instantiate_from_env(a, env, pat_vars) for a in pat.args))
        if isinstance(pat, Lam):
            inner_pvars = pat_vars - {pat.param}
            return Lam(pat.param, self._instantiate_from_env(pat.body, env, inner_pvars))
        raise TypeError(f"Unknown Expr: {pat!r}")

    def saturate(self, *, max_iters: int = 8, max_nodes: int = 2000) -> Dict[str, int]:
        """Run bounded equality saturation until fixpoint or node budget."""
        total_merges = 0
        iters_run = 0
        for it in range(1, max_iters + 1):
            iters_run = it
            pending: List[Tuple[Expr, Expr, str, str, str]] = []
            cids = list(self._class_nodes.keys())
            for rule in self._rules:
                pvars = frozenset(rule.pattern_vars)
                directions: List[Tuple[Expr, Expr, str]] = [(rule.lhs, rule.rhs, "fwd")]
                if rule.bidirectional:
                    directions.append((rule.rhs, rule.lhs, "bwd"))
                for src_pat, dst_pat, direction in directions:
                    for cid in cids:
                        if len(self._hashcons) + len(pending) >= max_nodes:
                            break
                        for env in self._ematch(src_pat, cid, pvars, {}):
                            src_inst = self._instantiate_from_env(src_pat, env, pvars)
                            dst_inst = self._instantiate_from_env(dst_pat, env, pvars)
                            pending.append((src_inst, dst_inst, rule.name, rule.lemma_ref, direction))

            iter_merges = 0
            for src_inst, dst_inst, rname, lref, direction in pending:
                if len(self._hashcons) >= max_nodes:
                    break
                c1 = self.add(src_inst)
                c2 = self.add(dst_inst)
                if self.find(c1) != self.find(c2):
                    self._pf_link(
                        ExplainStep(
                            src=beta_nf(src_inst),
                            dst=beta_nf(dst_inst),
                            rule_name=rname,
                            lean_lemma=lref,
                            direction=direction,
                        )
                    )
                    self._union_classes(c1, c2)
                    iter_merges += 1
            iter_merges += self.rebuild()
            total_merges += iter_merges
            if iter_merges == 0 or len(self._hashcons) >= max_nodes:
                break
        return {
            "iterations": iters_run,
            "merges": total_merges,
            "n_classes": len(self._class_nodes),
            "n_nodes": len(self._hashcons),
        }

    def are_equivalent(self, a: Expr, b: Expr) -> bool:
        """O(1) union-find equivalence check modulo β-NF, congruence, and saturated rules."""
        return self.find(self.add(a)) == self.find(self.add(b))

    def extract_best(self, expr: Expr) -> Expr:
        """Return the minimum-AST-size representative in ``expr``'s equivalence class."""
        cid = self.find(self.add(expr))
        return self._class_rep[cid]

    def explain(self, src: Expr, dst: Expr, *, _depth: int = 0) -> Optional[List[ExplainStep]]:
        """Extract a concrete sequence of rule/beta rewrite steps connecting ``src`` to ``dst``.

        Congruence edges are recursively expanded into lifted subterm rewrite steps so
        every returned step names the exact rewrite rule needed for Lean ``rw``/``calc`` hints.
        """
        if _depth > 32:
            return None
        ks = self._pf_ensure(src)
        kd = self._pf_ensure(dst)
        if ks == kd:
            return []
        if self._pf_find(ks) != self._pf_find(kd):
            self.add(src)
            self.add(dst)
            if self._pf_find(ks) != self._pf_find(kd):
                return None

        q: deque[Tuple[Any, ...]] = deque([ks])
        prev: Dict[Tuple[Any, ...], Tuple[Tuple[Any, ...], ExplainStep, bool]] = {}
        seen: Set[Tuple[Any, ...]] = {ks}
        while q:
            cur = q.popleft()
            if cur == kd:
                break
            for nxt, step, rev in self._pf_adj.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    prev[nxt] = (cur, step, rev)
                    q.append(nxt)
        if kd not in prev:
            return None

        raw_chain: List[ExplainStep] = []
        node = kd
        while node != ks:
            par, step, rev = prev[node]
            if rev:
                rev_dir = "bwd" if step.direction == "fwd" else ("fwd" if step.direction == "bwd" else step.direction)
                raw_chain.append(
                    ExplainStep(
                        src=step.dst,
                        dst=step.src,
                        rule_name=step.rule_name,
                        lean_lemma=step.lean_lemma,
                        direction=rev_dir,
                    )
                )
            else:
                raw_chain.append(step)
            node = par
        raw_chain.reverse()

        # Expand congruence steps into lifted subterm rule steps
        expanded: List[ExplainStep] = []
        for st in raw_chain:
            if st.direction == "congr" and isinstance(st.src, App) and isinstance(st.dst, App) and st.src.op == st.dst.op and len(st.src.args) == len(st.dst.args):
                cur_args = list(st.src.args)
                all_lifted = True
                lifted_steps: List[ExplainStep] = []
                for idx, (a1, a2) in enumerate(zip(st.src.args, st.dst.args)):
                    if canonical_key(a1) == canonical_key(a2):
                        continue
                    sub_steps = self.explain(a1, a2, _depth=_depth + 1)
                    if sub_steps is None:
                        all_lifted = False
                        break
                    for sub in sub_steps:
                        before = App(st.src.op, tuple(cur_args))
                        cur_args[idx] = sub.dst
                        after = App(st.src.op, tuple(cur_args))
                        lifted_steps.append(
                            ExplainStep(
                                src=before,
                                dst=after,
                                rule_name=sub.rule_name,
                                lean_lemma=sub.lean_lemma,
                                direction=sub.direction,
                            )
                        )
                if all_lifted and lifted_steps:
                    expanded.extend(lifted_steps)
                elif not all_lifted:
                    expanded.append(st)
            else:
                expanded.append(st)
        return expanded

    def emit_lean_rw_hint(self, src: Expr, dst: Expr) -> Optional[str]:
        """Generate a clean Lean 4 ``rw [...]`` tactic hint for ``src = dst``."""
        steps = self.explain(src, dst)
        if steps is None:
            return None
        if not steps:
            return "rfl"
        rw_tokens = [
            st.lean_rw_token()
            for st in steps
            if st.direction in ("fwd", "bwd") and st.lean_lemma not in ("rfl", "congr")
        ]
        if not rw_tokens:
            return "rfl"
        return f"rw [{', '.join(rw_tokens)}]"

    def emit_lean_calc(self, src: Expr, dst: Expr) -> Optional[str]:
        """Generate a readable multi-step Lean 4 ``calc`` proof hint for ``src = dst``."""
        steps = self.explain(src, dst)
        if steps is None:
            return None
        if not steps:
            return f"calc\n  {format_lean_expr(src)} = {format_lean_expr(dst)} := rfl"
        lines = ["calc"]
        first_src = format_lean_expr(steps[0].src)
        for idx, st in enumerate(steps):
            dst_s = format_lean_expr(st.dst)
            if st.direction == "beta":
                just = "rfl"
            elif st.direction == "congr":
                just = "by simp [Nat.add_comm, Nat.add_assoc, Nat.mul_comm, Nat.mul_assoc]"
            else:
                just = f"by rw [{st.lean_rw_token()}]"
            if idx == 0:
                lines.append(f"  {first_src} = {dst_s} := {just}")
            else:
                lines.append(f"  _ = {dst_s} := {just}")
        return "\n".join(lines)


__all__ = [
    "App",
    "CachedTacticEntry",
    "Const",
    "ExplainStep",
    "Expr",
    "Lam",
    "MacroPrefixTrie",
    "RewriteEGraph",
    "RewriteRule",
    "Var",
    "anonymize_theorem_signature",
    "beta_nf",
    "binop",
    "canonical_key",
    "expr_size",
    "format_lean_expr",
    "normalize_goal_signature",
    "standard_nat_algebra_rules",
    "subst",
]
