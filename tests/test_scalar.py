# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT

from fractions import Fraction as Q

import pytest

from rma import (
    add,
    aggregate,
    fold_word,
    identity,
    matmul,
    metric,
    pullback,
    quadratic,
    rotation_factor,
    scalar_step,
    scale,
    vector,
)


def test_scalar_domain() -> None:
    for k in (0, 4, -1):
        with pytest.raises(ValueError):
            metric(k)
    for lam in (-1, 1):
        with pytest.raises(ValueError):
            scalar_step(2, lam)


def test_scalar_rotation() -> None:
    lam = Q(1, 2)
    p = scalar_step(2, lam)
    z = vector((1, 1))
    end, t = p.run(z)
    assert end == vector((Q(-1, 3), 1))
    assert t == (Q(8, 9),)
    assert rotation_factor(lam) == Q(1, 3)
    assert matmul(p.a, p.a) == scale(Q(-1, 3), identity(2))
    assert quadratic(metric(2), z) == quadratic(metric(2), end) + t[0]


def test_changing_metric_ledger() -> None:
    k1, k2 = Q(1), Q(5, 2)
    p, q = scalar_step(k1, Q(1, 4)), scalar_step(k2, Q(1, 2))
    word = fold_word(2, (p, q))
    g1, g2 = metric(k1), metric(k2)
    work = pullback(p.a, add(g2, scale(-1, g1)))
    expected = add(add(g1, scale(-1, pullback(word.a, g2))), work)
    assert aggregate(word) == expected
    assert work != scale(0, identity(2))
