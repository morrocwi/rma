# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Linear PMU observability on exact rationals (v1.1).

Every equation here is a declared domain model, NOT YET IN TOLEDO / PROPOSAL:
pi-model branch admittance, the PMU measurement model and the loss form.
The exact rank / kernel routines are finite_diagnostic (no compiled theorem);
the dense certificate route uses RMA-C5.1 `section` / `residual`.

State z = (e_1, f_1, ..., e_n, f_n): rectangular bus voltages V = e + jf.
A PMU at bus i measures V_i and the current leaving bus i on every incident
branch. Noise-free, structural determination only.
"""

from dataclasses import dataclass
from fractions import Fraction as Q

from .certificates import Rect, residual, section
from .core import Matrix, Vector
from .ingest import Case

Row = dict[int, Q]


def _admittance(r: Q, x: Q, b: Q, tap: Q) -> tuple[tuple[Q, Q], ...]:
    """(Yff, Yft, Ytf, Ytt) as (re, im) pairs; real tap, no phase shift."""
    den = r * r + x * x
    gs, bs = r / den, -x / den
    return ((gs / (tap * tap), (bs + b / 2) / (tap * tap)),
            (-gs / tap, -bs / tap), (-gs / tap, -bs / tap),
            (gs, bs + b / 2))


def _current_rows(coeffs: list[tuple[int, tuple[Q, Q]]]) -> tuple[Row, Row]:
    """Real and imaginary rows of sum_k (a_k + j c_k)(e_k + j f_k)."""
    re: Row = {}
    im: Row = {}
    for k, (a, c) in coeffs:
        for row, ce, cf in ((re, a, -c), (im, c, a)):
            if ce:
                row[2 * k] = row.get(2 * k, Q(0)) + ce
            if cf:
                row[2 * k + 1] = row.get(2 * k + 1, Q(0)) + cf
    return re, im


@dataclass(frozen=True)
class Model:
    buses: tuple[int, ...]
    blocks: tuple[tuple[Row, ...], ...]  # per bus index: PMU rows
    zero_rows: tuple[Row, ...]  # zero-injection constraint rows (may be empty)
    zero_buses: tuple[int, ...]
    adjacency: tuple[frozenset[int], ...]
    branch_ends: tuple[tuple[int, int], ...]
    series_g: tuple[Q, ...]

    @property
    def d(self) -> int:
        return 2 * len(self.buses)


def build_model(case: Case, zero_injection: bool) -> Model:
    n = len(case.buses)
    index = {b: i for i, b in enumerate(case.buses)}
    leaving: list[list[tuple[int, tuple[Q, Q]]]] = [[] for _ in range(n)]
    adj: list[set[int]] = [set() for _ in range(n)]
    ends, gser = [], []
    for br in case.branches:
        i, j = index[br.f], index[br.t]
        yff, yft, ytf, ytt = _admittance(br.r, br.x, br.b, br.tap)
        leaving[i] += [(i, yff), (j, yft)]
        leaving[j] += [(j, ytt), (i, ytf)]
        adj[i].add(j)
        adj[j].add(i)
        ends.append((i, j))
        gser.append(br.r / (br.r * br.r + br.x * br.x))
    blocks = []
    for i in range(n):
        rows: list[Row] = [{2 * i: Q(1)}, {2 * i + 1: Q(1)}]
        for k in range(0, len(leaving[i]), 2):
            rows.extend(_current_rows(leaving[i][k:k + 2]))
        blocks.append(tuple(rows))
    zbuses, zrows = [], []
    if zero_injection:
        for i in range(n):
            if (case.pd[i] == 0 and case.qd[i] == 0
                    and case.buses[i] not in case.gen_buses):
                shunt = (case.gs[i] / case.base_mva, case.bs[i] / case.base_mva)
                zrows.extend(_current_rows(leaving[i] + [(i, shunt)]))
                zbuses.append(i)
    return Model(case.buses, tuple(blocks), tuple(zrows), tuple(zbuses),
                 tuple(frozenset(a) for a in adj), tuple(ends), tuple(gser))


def placement_rows(model: Model, placement: tuple[int, ...]) -> list[Row]:
    """Bus *indices* in `placement`; includes zero-injection rows if modelled."""
    rows: list[Row] = []
    for i in sorted(set(placement)):
        rows.extend(model.blocks[i])
    rows.extend(model.zero_rows)
    return rows


class Echelon:
    """Sparse exact row echelon form over Q."""

    def __init__(self) -> None:
        self.order: list[int] = []
        self.piv: dict[int, Row] = {}

    def add(self, row: Row) -> bool:
        row = dict(row)
        while True:
            hit = next((c for c in row if c in self.piv), None)
            if hit is None:
                break
            f = row[hit]
            for c, v in self.piv[hit].items():
                nv = row.get(c, Q(0)) - f * v
                if nv:
                    row[c] = nv
                else:
                    row.pop(c, None)
        if not row:
            return False
        c0 = min(row)
        lead = row[c0]
        self.piv[c0] = {c: v / lead for c, v in row.items()}
        self.order.append(c0)
        return True

    @property
    def rank(self) -> int:
        return len(self.piv)

    def kernel(self, d: int) -> tuple[Vector, ...]:
        """Exact basis of {w : P w = 0}: count d - rank, each Pw = 0."""
        for c in reversed(self.order):  # make reduced: later pivots first
            row = self.piv[c]
            for later in [k for k in row if k != c and k in self.piv]:
                f = row[later]
                for k, v in self.piv[later].items():
                    nv = row.get(k, Q(0)) - f * v
                    if nv:
                        row[k] = nv
                    else:
                        row.pop(k, None)
        free = [c for c in range(d) if c not in self.piv]
        basis = []
        for fcol in free:
            w = [Q(0)] * d
            w[fcol] = Q(1)
            for p, row in self.piv.items():
                w[p] = -row.get(fcol, Q(0))
            basis.append(tuple(w))
        return tuple(basis)


@dataclass(frozen=True)
class Decision:
    placement: tuple[int, ...]
    rank: int
    d: int
    determined: bool
    kernel: tuple[Vector, ...]  # empty iff determined


def decide(model: Model, placement: tuple[int, ...]) -> Decision:
    """Exact decision: determined iff rank P = d; else a kernel basis."""
    ech = Echelon()
    for row in placement_rows(model, placement):
        ech.add(row)
    ok = ech.rank == model.d
    return Decision(tuple(sorted(set(placement))), ech.rank, model.d, ok,
                    () if ok else ech.kernel(model.d))


def dense(rows: list[Row], d: int) -> Rect:
    """Dense Rect of sparse rows (for the RMA-C5.1 certificate route)."""
    return Rect(tuple(tuple(r.get(c, Q(0)) for c in range(d)) for r in rows), d)


def full_certificate(model: Model, placement: tuple[int, ...]):
    """RMA-C5.1: (P, D, N) with P D P = P; N = I - D P (zero iff determined)."""
    p = dense(placement_rows(model, placement), model.d)
    d = section(p)
    return p, d, residual(p, d)


def loss_form(model: Model, branch: int) -> Matrix:
    """PROPOSAL (NOT YET IN TOLEDO): g * |V_i - V_j|^2 as a symmetric form."""
    i, j = model.branch_ends[branch]
    g = model.series_g[branch]
    h = [[Q(0)] * model.d for _ in range(model.d)]
    for c in (0, 1):
        a, b = 2 * i + c, 2 * j + c
        h[a][a] += g
        h[b][b] += g
        h[a][b] -= g
        h[b][a] -= g
    return tuple(tuple(r) for r in h)


def quadratic_sufficient(p: Rect, d: Rect, h: Matrix) -> tuple[bool, tuple[int, Vector] | None]:
    """RMA-C5.2: H N = 0? If not, (column index, nonzero column of H N)."""
    n = residual(p, d)
    hn = Rect(h, p.cols).mul(n)
    for j in range(p.cols):
        col = tuple(hn.rows[i][j] for i in range(p.cols))
        if any(col):
            return False, (j, col)
    return True, None


def observed_buses(model: Model, placement: tuple[int, ...], zero_injection: bool) -> set[int]:
    """Topological comparator rule (not a judge): PMU covers itself and neighbours;
    optional zero-injection propagation."""
    seen = set(placement)
    for i in placement:
        seen |= model.adjacency[i]
    if zero_injection:
        changed = True
        while changed:
            changed = False
            for z in model.zero_buses:
                group = model.adjacency[z] | {z}
                missing = group - seen
                if len(missing) == 1:
                    seen |= missing
                    changed = True
    return seen
