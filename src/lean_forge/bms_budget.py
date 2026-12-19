"""Bashicu Matrix System (BM4) ordinal runtime-budget & descent certifier.

Implements the exact Bashicu Matrix System expansion rule (``seed``, ``expand``,
strict lexicographic comparison, and trace descent verification) alongside a
finite-step closure-machine budget certifier inspired by proof-to-machine
termination compilers (where rows track closure/reference nesting levels and
matrix expansion models copying an entire closure environment under a fixed
height budget).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

Matrix = Tuple[Tuple[int, ...], ...]


def bms_seed(height: int) -> Matrix:
    """Return the canonical BM4 seed matrix ``((0,)*h, (1,)*h)`` of height ``h >= 1``."""
    h = int(height)
    if h < 1:
        raise ValueError("height must be >= 1")
    return ((0,) * h, (1,) * h)


def bms_ancestors(matrix: Matrix) -> List[List[Tuple[int, ...]]]:
    """Compute per-row parent ancestor chains for every column of a Bashicu matrix."""
    if not matrix:
        return []
    height = len(matrix[0])
    ancestors: List[List[Tuple[int, ...]]] = []
    for row in range(height):
        chains: List[Tuple[int, ...]] = []
        for col in range(len(matrix)):
            candidates = range(col - 1, -1, -1) if row == 0 else ancestors[row - 1][col]
            parent = next((p for p in candidates if matrix[p][row] < matrix[col][row]), None)
            chains.append(() if parent is None else (parent,) + chains[parent])
        ancestors.append(chains)
    return ancestors


def _trim_zero_rows(cols: List[Tuple[int, ...]]) -> Matrix:
    if not cols:
        return ()
    height = max(
        (r + 1 for col in cols for r, val in enumerate(col) if val > 0),
        default=1,
    )
    return tuple(col[:height] for col in cols)


def bms_expand(matrix: Matrix, n: int) -> Matrix:
    """Apply one BM4 standard expansion ``expand(matrix, n)`` with copy count ``n >= 0``."""
    if n < 0:
        raise ValueError("expansion index n must be >= 0")
    if not matrix:
        return ()
    height = len(matrix[0])
    if any(len(col) != height for col in matrix):
        raise ValueError("all columns of a Bashicu matrix must share the same height")
    ancestors = bms_ancestors(matrix)
    last = len(matrix) - 1
    cut_row = max((r for r in range(height) if ancestors[r][last]), default=-1)
    if cut_row < 0:
        return _trim_zero_rows(list(matrix[:-1]))

    start = ancestors[cut_row][last][0]
    result: List[Tuple[int, ...]] = list(matrix[:start])
    for i in range(n + 1):
        for col in range(start, last):
            copy = list(matrix[col])
            for row in range(cut_row):
                if col == start or start in ancestors[row][col]:
                    copy[row] += i * (matrix[last][row] - matrix[start][row])
            result.append(tuple(copy))
    return _trim_zero_rows(result)


def bms_normalize(matrix: Matrix) -> Matrix:
    """Pad/trim a matrix to canonical minimal non-zero row height."""
    return _trim_zero_rows(list(matrix))


def bms_lt(a: Matrix, b: Matrix) -> bool:
    """Strict lexicographic comparison ``a < b`` on normalized Bashicu matrices.

    Columns are compared left-to-right; within a column, rows are compared
    top-to-bottom (padding missing trailing zero rows with 0). Shorter prefixes
    are strictly smaller.
    """
    an = bms_normalize(a)
    bn = bms_normalize(b)
    ha = len(an[0]) if an else 0
    hb = len(bn[0]) if bn else 0
    h = max(ha, hb)
    for ca, cb in zip(an, bn):
        pa = ca + (0,) * (h - len(ca))
        pb = cb + (0,) * (h - len(cb))
        if pa != pb:
            return pa < pb
    return len(an) < len(bn)


@dataclass(frozen=True)
class BMSDescentStep:
    """One verified step in a Bashicu-matrix budgeted execution trace."""

    step_index: int
    instruction: str
    expansion_n: Optional[int]
    budget_before: Matrix
    budget_after: Matrix
    strict_lex_drop: bool
    expansion_exact: bool


@dataclass(frozen=True)
class BMSBudgetCertificate:
    """Certificate verifying strict BM4 ordinal-budget descent along a trace."""

    seed_height: int
    n_steps: int
    terminated: bool
    all_strictly_descending: bool
    all_expansions_certified: bool
    max_width: int
    max_height: int
    steps: Tuple[BMSDescentStep, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "seed_height": self.seed_height,
            "n_steps": self.n_steps,
            "terminated": self.terminated,
            "all_strictly_descending": self.all_strictly_descending,
            "all_expansions_certified": self.all_expansions_certified,
            "max_width": self.max_width,
            "max_height": self.max_height,
        }


def verify_bms_descent_trace(
    trace: Sequence[Tuple[str, Matrix, Optional[int]]],
    *,
    seed_height: int = 1,
) -> BMSBudgetCertificate:
    """Verify that every step in ``trace = [(instr, matrix, expand_n), ...]``
    strictly descends in BM4 lexicographic order (and matches ``bms_expand``
    whenever ``expand_n`` is provided).
    """
    if len(trace) < 1:
        raise ValueError("trace must contain at least one state")

    steps: List[BMSDescentStep] = []
    max_w = max((len(m) for _, m, _ in trace), default=0)
    max_h = max((len(m[0]) if m else 0 for _, m, _ in trace), default=0)

    for idx in range(len(trace) - 1):
        instr, m_cur, exp_n = trace[idx]
        _, m_nxt, _ = trace[idx + 1]
        strict_drop = bms_lt(m_nxt, m_cur)
        if exp_n is not None:
            exp_exact = bms_normalize(bms_expand(m_cur, exp_n)) == bms_normalize(m_nxt)
        else:
            exp_exact = True
        steps.append(
            BMSDescentStep(
                step_index=idx,
                instruction=instr,
                expansion_n=exp_n,
                budget_before=bms_normalize(m_cur),
                budget_after=bms_normalize(m_nxt),
                strict_lex_drop=strict_drop,
                expansion_exact=exp_exact,
            )
        )

    final_m = bms_normalize(trace[-1][1])
    return BMSBudgetCertificate(
        seed_height=int(seed_height),
        n_steps=len(steps),
        terminated=(final_m == ()),
        all_strictly_descending=all(s.strict_lex_drop for s in steps),
        all_expansions_certified=all(s.expansion_exact for s in steps),
        max_width=max_w,
        max_height=max_h,
        steps=tuple(steps),
    )


def cantor_bendixson_to_bms_height2(omega_coeff: int, finite_part: int) -> Matrix:
    """Encode an ordinal ``omega * a + b`` directly into a height-1 Bashicu matrix.

    In BM4, ``(0,)`` is 1, ``((0,), (1,))`` is ``omega``, and repeating ``(0,),(1,)``
    ``a`` times followed by ``b`` copies of ``(0,)`` gives exact order type ``omega*a + b``.
    """
    a = max(0, int(omega_coeff))
    b = max(0, int(finite_part))
    cols: List[Tuple[int, ...]] = []
    for _ in range(a):
        cols.append((0,))
        cols.append((1,))
    for _ in range(b):
        cols.append((0,))
    return tuple(cols)


def run_closure_machine_with_bms_budget(
    seed_height: int,
    allocation_schedule: Sequence[int],
    *,
    max_steps: int = 200,
) -> BMSBudgetCertificate:
    """Execute a closure-copying abstract machine whose runtime budget starts at
    ``bms_seed(seed_height)`` and on each step pops a leaf closure (``call``) or
    copies an entire closure environment ``n`` times (``alloc(n)`` via ``bms_expand``).
    """
    cur = bms_seed(seed_height)
    sched_idx = 0
    trace: List[Tuple[str, Matrix, Optional[int]]] = []
    for _ in range(max_steps):
        if not cur:
            trace.append(("halt", (), None))
            break
        anc = bms_ancestors(cur)
        last = len(cur) - 1
        cut_row = max((r for r in range(len(cur[0])) if anc[r][last]), default=-1)
        if cut_row < 0:
            nxt = bms_expand(cur, 0)
            trace.append(("call_leaf", cur, 0))
            cur = nxt
        else:
            n_copies = (
                int(allocation_schedule[sched_idx])
                if sched_idx < len(allocation_schedule)
                else 0
            )
            sched_idx += 1
            nxt = bms_expand(cur, n_copies)
            trace.append((f"alloc_closures({n_copies})", cur, n_copies))
            cur = nxt
    else:
        trace.append(("budget_paused", cur, None))

    return verify_bms_descent_trace(trace, seed_height=seed_height)


__all__ = [
    "BMSBudgetCertificate",
    "BMSDescentStep",
    "Matrix",
    "bms_ancestors",
    "bms_expand",
    "bms_lt",
    "bms_normalize",
    "bms_seed",
    "cantor_bendixson_to_bms_height2",
    "run_closure_machine_with_bms_budget",
    "verify_bms_descent_trace",
]
