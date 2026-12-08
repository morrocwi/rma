# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""RMA-C8.1–C8.8: frozen diagnostics; explicit acceptance gates."""

import json
from fractions import Fraction as Q
from itertools import product

from . import (
    Operator,
    add,
    aggregate,
    change_basis,
    compose,
    decode,
    equivalence,
    fold_word,
    identity,
    linear_sufficient,
    matmul,
    matrix,
    matvec,
    metric,
    pullback,
    quadratic,
    query_basis,
    rotation_factor,
    run_field,
    scalar_step,
    scale,
    vector,
)


def _require(condition: bool, label: str) -> None:
    if not condition:
        raise ArithmeticError(label)


def run_checks() -> dict[str, int]:
    ks = (Q(1, 2), Q(1), Q(2), Q(5, 2))
    ls = (Q(0), Q(1, 4), Q(1, 2))
    seeds = tuple(vector(z) for z in product(range(-2, 3), repeat=2))
    small = tuple(vector(z) for z in product(range(-1, 2), repeat=2))
    steps = tuple(scalar_step(k, lam) for k, lam in product(ks, ls))
    counts = dict(scalar=0, composition=0, associativity=0,
                  covariance=0, ledger=0, rotation=0, controls=0)
    for k, lam in product(ks, ls):
        p, g = scalar_step(k, lam), metric(k)
        _require(aggregate(p) == add(g, scale(-1, pullback(p.a, g))),
                 "local form ledger")
        for z in seeds:
            x, y = z
            out, t = p.run(z)
            u = out[0]
            _require(out[1] == x, "scalar state")
            _require((1+lam)*(u-x) == (1-lam)*(x-y)-k*x, "scalar residual")
            _require(t == (lam*(u-y)**2,) and t[0] >= 0, "append residual")
            _require(quadratic(g, z) == quadratic(g, out)+t[0], "ledger")
            counts["scalar"] += 1
    for p, q in product(steps, repeat=2):
        r = compose(p, q)
        for z in small:
            _require(r.run(z, (Q(7),)) == q.run(*p.run(z, (Q(7),))),
                     "ordered composition")
            counts["composition"] += 1
    for p, q, r in product(steps[:4], repeat=3):
        _require(compose(compose(p, q), r) == compose(p, compose(q, r)),
                 "associativity")
        counts["associativity"] += 1
    s, inv = matrix(((1, 1), (0, 1))), matrix(((1, -1), (0, 1)))
    for p in steps:
        p2 = change_basis(p, s, inv)
        for z in small:
            end, t = p2.run(z)
            _require(p.run(matvec(s, z)) == (matvec(s, end), t), "basis")
            counts["covariance"] += 1
    for k in ks:
        word = tuple(scalar_step(k, lam) for lam in ls)
        p, g = fold_word(2, word), metric(k)
        _require(aggregate(p) == add(g, scale(-1, pullback(p.a, g))),
                 "fixed metric telescope")
        counts["ledger"] += 1
    for lam in ls:
        p = scalar_step(2, lam)
        _require(matmul(p.a, p.a) == scale(-rotation_factor(lam), identity(2)),
                 "two tick rotation")
        counts["rotation"] += 1
    quiet, loss = scalar_step(2, 0), scalar_step(2, Q(1, 2))
    a = fold_word(2, (loss, quiet, quiet, quiet))
    b = fold_word(2, (quiet, quiet, loss, quiet))
    _require(equivalence(a, b) == (True, True, False), "order distinction")
    counts["controls"] += 1
    for p in (a, b, fold_word(2, steps)):
        basis, coefficients = query_basis(p.forms, 2)
        for z in small:
            values = tuple(quadratic(h, z) for h in basis)
            _require(decode(coefficients, values) == p.run(z)[1], "decode")
            counts["controls"] += 1
    h = matrix(((1, 0), (0, 0)))
    _require(linear_sufficient(((1, 0),), (h,), 2), "sufficient")
    _require(not linear_sufficient(((0, 1),), (h,), 2), "insufficient")
    counts["controls"] += 2

    def select(z: tuple[Q, ...], t: tuple[Q, ...], c: int) -> Operator:
        return loss if t and t[-1] > c else quiet

    for t in ((), (Q(2),)):
        z = vector((1, 1))
        end, records, word = run_field(select, (0, 0, 0), z, t)
        _require(fold_word(2, word).run(z, t) == (end, records), "field replay")
        _require(records[:len(t)] == t, "tape prefix")
        counts["controls"] += 1
    return counts


def main() -> None:
    print(json.dumps(run_checks(), sort_keys=True))


if __name__ == "__main__":
    main()
