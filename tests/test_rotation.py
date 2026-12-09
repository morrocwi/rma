# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Angle per tick (src/rma/rotation.py) and the Rogers-Ramanujan value (src/rma/rrvalue.py).

B1/B2: exact matrices, the two routes, 200+ rational c with |c| < 1 (c < 0
included). mpmath is a class-A comparator only (dps 80, far finer than the
analytic widths used here).
"""

import math
from fractions import Fraction as F

import mpmath as mp
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

import rma.constants as C
import rma.rotation as R
import rma.rrvalue as N
from rma.contfrac import poly_mul


def mpf(x):
    return mp.mpf(x.numerator) / x.denominator


# ----------------------------------------------------------- exact matrices


def test_r3_cubes_to_identity_and_has_order_3():
    assert R.mat_pow(R.R3, 3) == R.identity(2)
    assert R.mat_pow(R.R3, 1) != R.identity(2) and R.order(R.R3) == 3
    assert R.order(((2, 0), (0, 1))) is None


@pytest.mark.parametrize("n", range(2, 13))
def test_cyclic_shift_has_order_n(n):
    p = R.cyclic_shift(n)
    assert R.mat_pow(p, n) == R.identity(n) and R.order(p) == n


def poly(*factors):
    out = (F(1),)
    for f in factors:
        out = poly_mul(out, f)
    return out


def test_symmetric_part_charpolys():
    t = (0, 1)
    cases = {
        5: poly((-2, 1), (-1, 1, 1), (-1, 1, 1)),
        7: poly((-2, 1), (-1, -2, 1, 1), (-1, -2, 1, 1)),
        8: poly(t, t, (-2, 1), (2, 1), (-2, 0, 1), (-2, 0, 1)),
    }
    for n, want in cases.items():
        assert R.charpoly(R.symmetric_part(R.cyclic_shift(n))) == want


def test_charpoly_small():
    assert R.charpoly(((2, 1), (1, 2))) == (F(3), F(-4), F(1))
    assert R.transpose(((1, 2), (3, 4))) == ((1, 3), (2, 4))


def test_turns_and_radians_interval():
    assert R.turns(1, 5) == F(1, 5)
    for bad in ((1.0, 5), (1, 0), (1, True)):
        with pytest.raises(R.AngleHold):
            R.turns(*bad)
    lo, hi = R.radians_interval(F(1, 4), 30)  # a quarter turn = pi/2
    pi = C.bounds("pi", 30)
    assert (lo, hi) == (pi.lo / 2, pi.hi / 2)
    lo2, hi2 = R.radians_interval(F(-1, 4), 30)  # negative turns: still ordered
    assert lo2 == -hi and hi2 == -lo and lo2 < hi2
    mp.mp.dps = 60
    assert mpf(lo) <= mp.pi / 2 <= mpf(hi)
    mp.mp.dps = 15


# --------------------------------------------------------------- B1 exact


def test_b1_exact_cases():
    want = {F(0): F(1, 4), F(1, 2): F(1, 6), F(-1, 2): F(1, 3), F(1): F(0), F(-1): F(1, 2)}
    for c, t in want.items():
        for fn in (R.angle_counting, R.angle_analytic):
            b = fn(c)
            assert b.lo == b.hi == t and b.width == 0 and b.route == "angle/exact"
        d = R.angle_per_tick(c)
        assert d["intersection"] == (t, t)


def test_b1_hold_cases():
    for c in (F(3, 2), F(-5, 4), 2):
        with pytest.raises(R.AngleHold, match="real roots"):
            R.angle_per_tick(c)
    with pytest.raises(R.AngleHold):
        R.sign_changes(F(3, 2), 10)
    with pytest.raises(R.AngleHold):
        R.sign_changes(F(1, 3), 0)
    with pytest.raises(R.AngleHold, match="v_1 = 0"):
        R.sign_changes(F(0), 5)
    with pytest.raises(R.AngleHold, match="zero term"):
        R.sign_changes(F(1, 2), 5)
    with pytest.raises(R.AngleHold):
        R.turns_squared_analytic(F(1), 5)


def test_b1_damped_form():
    c2 = R.damped_cos2theta(F(7, 5), F(-49, 50))
    assert c2 == 0
    assert R.damped_angle_turns(F(7, 5), F(-49, 50)).lo == F(1, 8)
    assert R.damped_angle_turns(F(-7, 5), F(-49, 50)).lo == F(3, 8)
    assert R.damped_angle_turns(0, F(-1)).lo == F(1, 4)  # cos 2theta = -1
    for a1, a2 in ((1, 1), (1, 0), (3, -1), (2, -1)):
        with pytest.raises(R.AngleHold):
            R.damped_cos2theta(a1, a2)
    # a generic damped pair: bracket contains the comparator
    a1, a2 = F(1, 2), F(-3, 4)
    b = R.damped_angle_turns(a1, a2, 400)
    mp.mp.dps = 50
    r = mp.polyroots([1, -mpf(a1), -mpf(a2)])[0]
    th = abs(mp.arg(r)) / (2 * mp.pi)
    inside = mpf(b.lo) <= th <= mpf(b.hi)
    mp.mp.dps = 15
    assert inside
    b2 = R.damped_angle_turns(-a1, a2, 400)
    assert b2.lo + b.hi == F(1, 2) and b2.hi + b.lo == F(1, 2)


# ------------------------------------------------------------ B2 two routes


def all_c(limit):
    out = set()
    for q in range(2, limit + 1):
        for p in range(-q + 1, q):
            c = F(p, q)
            if c not in (0, F(1, 2), F(-1, 2)):
                out.add(c)
    return sorted(out)


def test_b2_counting_matches_floor_of_angle():
    mp.mp.dps = 60
    for c in (F(3, 5), F(1, 3), F(-2, 7), F(5, 13)):
        for n in (100, 1000):
            th = mp.acos(mpf(c))
            assert R.sign_changes(c, n) == int(mp.floor((n + 1) * th / mp.pi))
    mp.mp.dps = 15


def test_b2_two_routes_200_random_c_including_negative():
    cs = all_c(30)
    assert len(cs) >= 200 and any(c < 0 for c in cs)
    mism = 0
    mp.mp.dps = 80
    for c in cs:
        d = R.angle_per_tick(c, 200, 40)
        r1, r2 = d["counting"], d["analytic"]
        lo, hi = d["intersection"]
        mism += not (lo <= hi)
        mism += not (r1.lo <= r2.lo and r2.hi <= r1.hi)  # inside the counting bracket
        th = mp.acos(mpf(c)) / (2 * mp.pi)  # class-A comparator
        mism += not (mpf(r1.lo) <= th <= mpf(r1.hi))
        mism += not (mpf(r2.lo) <= th <= mpf(r2.hi))
        assert r1.width == F(1, 402) and r2.width < r1.width
        assert d["analytic_inside_counting"]
    mp.mp.dps = 15
    assert mism == 0


@settings(max_examples=100, deadline=None)
@given(st.fractions(min_value=F(-99, 100), max_value=F(99, 100), max_denominator=400),
       st.integers(min_value=10, max_value=120))
def test_b2_property_routes_never_disagree(c, n):
    if c in (0, F(1, 2), F(-1, 2)):
        return
    d = R.angle_per_tick(c, n, 25)
    assert d["intersection"][0] <= d["intersection"][1]
    # the analytic square lies where the counting square lies (a rational check)
    lo2, hi2 = R.turns_squared_analytic(c, 25)
    r1 = d["counting"]
    assert lo2 <= r1.hi**2 and r1.lo**2 <= hi2


def test_angle_per_tick_refuses_disjoint_routes(monkeypatch):
    wrong = C.Bounds(F(0), F(1, 100), F(1, 100), 1, "angle/counting")
    monkeypatch.setattr(R, "angle_counting", lambda c, N=200: wrong)
    with pytest.raises(R.AngleHold, match="do not intersect"):
        R.angle_per_tick(F(1, 3))


def test_sqrt_pair_brackets_roots():
    lo, hi = R._sqrt_pair(F(2), F(2), 40)
    assert lo * lo <= 2 <= hi * hi and hi - lo == F(1, 2**40)


def test_angle_certificate_record_shape():
    rec = R.angle_certificate(F(3, 5))
    assert rec["kind"] == "angle" and rec["label"] == "finite_diagnostic"
    assert rec["c"] == "3/5" and rec["N"] == 200 and rec["K"] == 30
    for key in ("counting", "analytic", "intersection"):
        box = rec[key]
        assert set(box) == {"lo", "hi", "width"}
        assert F(box["hi"]) - F(box["lo"]) == F(box["width"])
    exact = R.angle_certificate(F(1, 2))
    assert exact["counting"] == exact["analytic"] == {
        "lo": "1/6", "hi": "1/6", "width": "0"
    }
    with pytest.raises(R.AngleHold):
        R.angle_certificate(F(3, 2))


# ------------------------------------------------- Rogers-Ramanujan value


def test_path_laplacian_and_records():
    assert N.path_laplacian(3) == ((1, -1, 0), (-1, 2, -1), (0, -1, 1))
    with pytest.raises(ValueError):
        N.path_laplacian(1)
    assert N.record(4, 10) == (1, 1, 2, 5, 14, 42, 132, 428, 1416, 4744)
    assert N.record(5, 10) == (1, 1, 2, 5, 14, 42, 132, 429, 1430, 4861)
    assert N.record(10, 10) == (1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862)


@pytest.mark.parametrize("n", (4, 5, 10))
def test_seed_charpoly_equals_relayed_factorisation(n):
    r = N.seed_record(n)
    assert r["factorisation_matches"] and r["n"] == n
    assert len(r["charpoly"]) == n + 1 and r["charpoly"][-1] == "1"
    assert N.factor_product(n) == tuple(F(x) for x in r["charpoly"])


def test_quartic_identity_and_isolation():
    assert N.quartic_identity()
    s = N.isolate(40)
    assert s["interval"] == (F(9, 32), F(2, 7)) and s["sturm_roots"] == 1
    assert s["sign_change"] and s["identity"]
    lo, hi = s["refined"]
    assert F(9, 32) < lo < hi < F(2, 7) and s["width"] == hi - lo == F(1, 224 * 2**40)
    mp.mp.dps = 50
    r = mp.sqrt((5 + mp.sqrt(5)) / 2) - (1 + mp.sqrt(5)) / 2  # class-A comparator
    inside = mpf(lo) <= r <= mpf(hi)
    quartic0 = r**4 + 2 * r**3 - 6 * r**2 - 2 * r + 1
    mp.mp.dps = 15
    assert inside and abs(quartic0) < mp.mpf(10) ** -45


def test_sturm_counts_other_polynomials():
    p = poly((-1, 1), (-2, 1), (-3, 1))  # (x-1)(x-2)(x-3)
    assert N.roots_in(p, F(0), F(5, 2)) == 2
    assert N.roots_in(p, F(0), F(4)) == 3
    assert N.roots_in(p, F(7, 2), F(5)) == 0
    assert N.roots_in((F(1), F(0), F(1)), F(-5), F(5)) == 0  # x^2 + 1
    assert N.poly_eval(p, F(2)) == 0
    assert N.poly_derivative((F(1), F(2), F(3))) == (F(2), F(6))
    assert N.poly_rem((F(-1), F(0), F(1)), (F(-1), F(1))) == (F(0),)
    assert N.bisect_root((F(-2), F(0), F(1)), F(1), F(2), 30)[0] ** 2 < 2


@settings(max_examples=50, deadline=None)
@given(st.lists(st.integers(min_value=-6, max_value=6), min_size=3, max_size=3,
                unique=True))
def test_sturm_matches_distinct_integer_roots(roots):
    p = poly(*[(-r, 1) for r in roots])
    assert N.roots_in(p, F(-7), F(7)) == 3
    below = sum(1 for r in roots if r <= 0)
    assert N.roots_in(p, F(-7), F(0)) == below


def test_math_constant_not_used_in_src():
    # item 13: the shipped path has no float and no math module (only tests do)
    import inspect

    for mod in (R, N, C):
        src = inspect.getsource(mod)
        assert "float(" not in src and "import math" not in src
        assert "mpmath" not in src and "Decimal" not in src
    assert math.isqrt(4) == 2
