# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT

from fractions import Fraction as Q

import pytest

from rma import (
    Operator,
    add,
    aggregate,
    change_basis,
    compose,
    equivalence,
    identity,
    matmul,
    matrix,
    matvec,
    pullback,
    quadratic,
    rational,
    scale,
    transpose,
    vector,
)


def test_exact_input() -> None:
    assert rational(2) == Q(2)
    assert rational(Q(1, 3)) == Q(1, 3)
    assert vector((1, Q(2, 3))) == (Q(1), Q(2, 3))
    for invalid in (True, "1/3", object()):
        with pytest.raises(TypeError):
            rational(invalid)
    for invalid_matrix in ((), ((),), ((1,), (1, 2))):
        with pytest.raises(ValueError):
            matrix(invalid_matrix)
    for invalid_dim in (0, -1, True):
        with pytest.raises(ValueError):
            identity(invalid_dim)


def test_matrix_api() -> None:
    a = matrix(((1, 2, 3), (4, 5, 6)))
    b = transpose(a)
    assert matmul(a, b) == matrix(((14, 32), (32, 77)))
    assert matvec(a, vector((1, 0, -1))) == vector((-2, -2))
    assert add(a, scale(-1, a)) == scale(0, a)
    assert pullback(a, identity(2)) == matmul(b, a)
    assert quadratic(identity(2), vector((3, 4))) == Q(25)
    with pytest.raises(ValueError):
        matmul(a, identity(2))
    with pytest.raises(ValueError):
        matvec(a, vector((1, 2)))
    with pytest.raises(ValueError):
        add(a, identity(2))


def test_operator_validation() -> None:
    with pytest.raises(ValueError):
        Operator(matrix(((1, 2),)))
    with pytest.raises(ValueError):
        Operator(identity(2), (identity(1),))
    with pytest.raises(ValueError):
        Operator(identity(2), (matrix(((1, 1), (0, 1))),))
    with pytest.raises(ValueError):
        Operator(identity(2)).run(vector((1,)))


def test_composition_and_equivalence() -> None:
    i = Operator(identity(2))
    h = matrix(((1, 0), (0, 0)))
    j = matrix(((0, 0), (0, 1)))
    p = Operator(matrix(((0, 1), (1, 0))), (h,))
    q = Operator(identity(2), (h, j))
    r = compose(p, q)
    z, tape = vector((2, 3)), vector((7,))
    assert r.run(z, tape) == q.run(*p.run(z, tape))
    assert compose(i, p) == compose(p, i) == p
    assert compose(compose(p, q), i) == compose(p, compose(q, i))
    assert aggregate(i) == scale(0, identity(2))
    assert equivalence(q, q) == (True, True, True)
    assert equivalence(q, Operator(q.a, (j, h))) == (True, True, False)
    assert equivalence(q, i) == (True, False, False)
    assert equivalence(p, i) == (False, False, False)
    assert len(compose(p, p).run(z, tape)[1]) == len(tape) + 2


def test_basis() -> None:
    p = Operator(identity(3), (identity(3),))
    s = matrix(((1, 2, 0), (0, 1, 0), (0, 0, 1)))
    inv = matrix(((1, -2, 0), (0, 1, 0), (0, 0, 1)))
    z = vector((1, 2, 3))
    end, records = change_basis(p, s, inv).run(z)
    assert p.run(matvec(s, z)) == (matvec(s, end), records)
    with pytest.raises(ValueError):
        change_basis(p, s, s)
