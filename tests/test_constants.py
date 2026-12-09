# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Rational brackets of eight constants (src/rma/constants.py): tests A1-A7.

The mpmath comparator below is class A: it never sets PASS on its own. It is
used only with dps >= 10x the digits the width needs; below that the verdict is
"comparator too coarse".
"""

import importlib.util
import math
import random
from fractions import Fraction as F
from pathlib import Path

import mpmath as mp
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

import rma.constants as C
from rma.contfrac import convergents

ROOT = Path(__file__).resolve().parents[1]
KS = (12, 30, 60)
REFS = {
    "pi": lambda: mp.pi,
    "e": lambda: mp.e,
    "ln2": lambda: mp.log(2),
    "zeta3": lambda: mp.zeta(3),
    "catalan": lambda: mp.catalan,
    "zeta2": lambda: mp.zeta(2),
    "sqrt2": lambda: mp.sqrt(2),
    "phi": lambda: (1 + mp.sqrt(5)) / 2,
}


def digits_needed(width):
    return len(str(width.denominator)) - len(str(width.numerator)) + 1


def mpf(x):
    return mp.mpf(x.numerator) / x.denominator


def comparator_verdict(b, name):
    """Class-A verdict: consistent / inconsistent / comparator too coarse."""
    need = digits_needed(b.width)
    dps = max(50, 10 * need)
    old, mp.mp.dps = mp.mp.dps, dps
    try:
        ref = REFS[name]()
        return "consistent" if mpf(b.lo) <= ref <= mpf(b.hi) else "inconsistent"
    finally:
        mp.mp.dps = old


# ------------------------------------------------------------------ A1, A2


def test_a1_reference_pairs_reproduced():
    e, pi = C.bounds("e", 12), C.bounds("pi", 12)
    assert (e.lo, e.hi) == C.REF_E == (F(25946, 9545), F(23225, 8544))
    assert e.width == F(1, 81552480) == F(1, 9545 * 8544)
    assert (pi.lo, pi.hi) == C.REF_PI
    assert pi.width == pi.hi - pi.lo
    # K convention: the bracket is the pair of convergents c_{K-1}, c_K
    a, b = C.cf_family("e", 12)
    res = convergents(a, b)
    assert {res.convergents[11], res.convergents[12]} == set(C.REF_E)
    a, b = C.cf_family("pi", 12)
    res = convergents(a, b)
    assert {res.convergents[11], res.convergents[12]} == set(C.REF_PI)


@pytest.mark.parametrize("name", C.NAMES)
@pytest.mark.parametrize("K", KS)
@pytest.mark.parametrize("route", (1, 2))
def test_a2_bounds_object(name, K, route):
    b = C.bounds(name, K, route)
    lo, hi, width, k, label = b  # one exact-Fraction tuple API
    assert all(type(x) is F for x in (lo, hi, width))
    assert lo < hi and width == hi - lo and k == K
    assert label.startswith(name + "/") and b.name == name
    assert b.bits == max(lo.denominator.bit_length(), hi.denominator.bit_length())


# --------------------------------------------------------------------- A3


@pytest.mark.parametrize("name", C.NAMES)
@pytest.mark.parametrize("K", KS)
def test_a3_two_routes_intersect(name, K):
    r1, r2, meet = C.both_routes(name, K)
    assert r1.route != r2.route
    assert meet == (max(r1.lo, r2.lo), min(r1.hi, r2.hi)) and meet[0] <= meet[1]
    assert C.intersection(r1, r2) == meet


def test_a3_intersection_none_and_refusal(monkeypatch):
    lo = C.Bounds(F(0), F(1), F(1), 1, "x/a")
    hi = C.Bounds(F(2), F(3), F(1), 1, "x/b")
    assert C.intersection(lo, hi) is None
    monkeypatch.setattr(C, "bounds", lambda name, K, route=1: lo if route == 1 else hi)
    with pytest.raises(C.ConstantsError, match="do not intersect"):
        C.both_routes("pi", 5)


def test_a3_pi_route2_is_not_arctan_one():
    # route 2 is Machin (arctan 1/5, 1/239), a different argument, not arctan 1
    assert C.ROUTE_IDS["pi"][1] == "machin"
    b = C.bounds("pi", 12, 2)
    assert b.width < C.bounds("pi", 12, 1).width


@pytest.mark.parametrize("name", ("catalan", "zeta2"))
@pytest.mark.parametrize("K", (1, 5, 12, 30, 60))
def test_fast_rows_agree_with_slow_rows(name, K):
    fast, slow = C.bounds(name, K, 1), C.bounds(name, K, "legacy")
    assert C.intersection(fast, slow) is not None
    assert fast.width < slow.width or K <= 2
    assert slow.route.endswith("slow")


def test_fast_rows_are_fast():
    assert C.bounds("catalan", 60).width < F(1, 10**30)
    assert C.bounds("zeta2", 60).width < F(1, 10**38)
    assert C.bounds("catalan", 60, "legacy").width > F(1, 10**5)


# --------------------------------------------------------------------- A7


@pytest.mark.parametrize("name", C.NAMES)
@pytest.mark.parametrize("K", KS)
@pytest.mark.parametrize("route", (1, 2))
def test_a7_comparator_inside_every_bracket(name, K, route):
    assert comparator_verdict(C.bounds(name, K, route), name) == "consistent"


@pytest.mark.parametrize("name", ("catalan", "zeta2"))
def test_a7_comparator_inside_legacy(name):
    for K in KS:
        assert comparator_verdict(C.bounds(name, K, "legacy"), name) == "consistent"


def test_a7_float_comparator_is_too_coarse():
    """MEASURED: at width ~1e-24 a float comparator falls outside the bracket."""
    lo2, hi2 = __import__("rma.rotation", fromlist=["x"]).turns_squared_analytic(
        F(3, 5), 29
    )
    assert hi2 - lo2 < F(1, 10**20)
    fl = F(math.acos(0.6) / (2 * math.pi)) ** 2
    assert not (lo2 <= fl <= hi2)  # a float comparator cannot judge this width
    eps = F(1, 10**15)  # float precision, absolute, order of magnitude
    assert (hi2 - lo2) / 10 < eps  # 10x rule: the float is too coarse here
    mp.mp.dps = 80
    exact = (mp.acos(mp.mpf(3) / 5) / (2 * mp.pi)) ** 2
    inside = mpf(lo2) <= exact <= mpf(hi2)
    mp.mp.dps = 15
    assert inside  # an 80-digit comparator is fine enough for this width


# --------------------------------------------------------------------- A4


def det_check(a, b):
    """p_K q_{K-1} - p_{K-1} q_K = (-1)^(K+1) b_1..b_K for every K; returns mismatches."""
    p, q = [F(a[0]), F(a[1]) * a[0] + b[0]], [F(1), F(a[1])]
    prod, bad = F(b[0]), 0
    bad += p[1] * q[0] - p[0] * q[1] != prod
    for k in range(2, len(b) + 1):
        p.append(a[k] * p[-1] + b[k - 1] * p[-2])
        q.append(a[k] * q[-1] + b[k - 1] * q[-2])
        prod *= b[k - 1]
        bad += p[k] * q[k - 1] - p[k - 1] * q[k] != (prod if k % 2 else -prod)
    return bad


@pytest.mark.parametrize(
    "name,legacy",
    [(n, False) for n in C.NAMES if n not in ("catalan", "zeta2")]
    + [("catalan", True), ("zeta2", True)],
)
def test_a4_determinant_every_row_every_k_up_to_60(name, legacy):
    a, b = C.cf_family(name, 60, legacy)
    assert det_check(a, b) == 0
    # also through rma.contfrac (its own two routes and relation)
    res = convergents(a, b)
    prod = F(1)
    for k in range(1, 61):
        prod *= b[k - 1]
        assert res.cross[k - 1] == (prod if k % 2 else -prod)


def test_a4_random_positive_cfs_1000():
    rng = random.Random(20261209)
    bad = 0
    for _ in range(1000):
        depth = rng.randint(1, 40)
        a = [F(rng.randint(0, 9), rng.randint(1, 5))] + [
            F(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(depth)
        ]
        b = [F(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(depth)]
        bad += det_check(a, b)
    assert bad == 0


POS = st.fractions(min_value=F(1, 8), max_value=8)


@settings(max_examples=200, deadline=None)
@given(st.lists(POS, min_size=3, max_size=20), st.lists(POS, min_size=3, max_size=20))
def test_a4_bracket_contains_every_deeper_convergent(a_tail, b):
    n = min(len(a_tail), len(b))
    a, b = [F(0)] + a_tail[:n], b[:n]
    k = n // 2  # the bracket uses the first k levels; deeper ones are the rest
    shallow = C.bracket_cf(a[: k + 1], b[:k])
    deeper = convergents(a, b).convergents[k + 1 :]
    assert all(shallow.lo <= c <= shallow.hi for c in deeper)


# --------------------------------------------------------------------- A6


def test_a6_positivity_hold_names_the_failure():
    with pytest.raises(C.PositivityHold, match="a_2 <= 0"):
        C.bracket_cf([1, 1, 0, 1], [1, 1, 1])
    with pytest.raises(C.PositivityHold, match="b_2 <= 0"):
        C.bracket_cf([1, 1, 1], [1, -1])
    with pytest.raises(C.PositivityHold) as ei:
        C.bracket_cf([1, 1, 1], [0, 1])
    assert "b_1" in ei.value.reason and isinstance(ei.value, C.ConstantsError)


def test_a6_shape_refusals():
    with pytest.raises(C.ConstantsError):
        C.bracket_cf([1], [])
    with pytest.raises(C.ConstantsError):
        C.bracket_cf([1, 1, 1], [1])
    with pytest.raises(C.ConstantsError, match="does not match"):
        C.bracket_cf([1, 1, 1], [1, 1], K=5)
    assert C.bracket_cf([1, 1, 1], [1, 1], K=2).K == 2


def test_a6_unknown_inputs_refused():
    for bad in (("tau", 5), ("pi", 0), ("pi", -3), ("pi", True), ("pi", 2.0)):
        with pytest.raises(C.ConstantsError):
            C.bounds(*bad)
    with pytest.raises(C.ConstantsError):
        C.bounds("pi", 5, 3)
    with pytest.raises(C.ConstantsError, match="legacy"):
        C.bounds("pi", 5, "legacy")
    with pytest.raises(C.ConstantsError):
        C.cf_family("catalan", 3)  # no non-legacy continued fraction family
    with pytest.raises(C.ConstantsError):
        C.cf_family("pi", 0)


def test_a6_family_positive_up_to_60():
    for name in C.NAMES:
        legacy = name in ("catalan", "zeta2")
        a, b = C.cf_family(name, 60, legacy)
        assert all(x > 0 for x in a[1:]) and all(x > 0 for x in b)


# -------------------------------------------------------------- helpers


@settings(max_examples=100, deadline=None)
@given(st.integers(min_value=0, max_value=10**40))
def test_isqrt_matches_math(n):
    assert C.isqrt(n) == math.isqrt(n)


def test_factorial_comb():
    assert C.factorial(0) == 1 and C.factorial(5) == 120
    assert C.comb(10, 3) == math.comb(10, 3)


@settings(max_examples=100, deadline=None)
@given(st.integers(min_value=1, max_value=12), st.integers(min_value=2, max_value=9))
def test_alt_series_bracket(n, base):
    terms = [F(1, base ** (k + 1)) for k in range(n + 6)]
    lo, hi = C._alt(terms[: n + 1])
    for j in range(n, n + 5):
        s = sum(((-1) ** i * terms[i] for i in range(j)), F(0))
        assert lo <= s <= hi


# ---------------------------------------------------------- certificate


def test_certificates_cf_and_series_and_legacy():
    cf = C.certificate("e", 12)
    assert cf["route"] == "cf-euler" and len(cf["a"]) == 13 and len(cf["b"]) == 12
    ser = C.certificate("e", 12, 2)
    assert "a" not in ser and ser["label"] == "finite_diagnostic"
    slow = C.certificate("zeta2", 10, "legacy")
    assert slow["route"].endswith("slow") and "RELAYED" in slow["source"]


def test_every_route_has_its_own_citation():
    values = list(C.IDENTITY_SOURCES.values())
    assert len(values) == len(set(values))
    assert "DLMF 4.25.4" in C.IDENTITY_SOURCES["pi/cf-arctan1"]
    assert "brouncker" not in " ".join(values).lower()
    for key, text in C.IDENTITY_SOURCES.items():
        if "series" in key and "alternating" not in key and "machin" not in key:
            assert "R/M.14.v1" in text, key


def test_catalan_alternating_route_has_its_own_loop():
    for K in (1, 2, 5, 12):
        terms = [F(1, (2 * k + 1) ** 2) for k in range(2 * K + 1)]
        assert C._series_alt_catalan(K) == C._alt(terms)


def test_every_route_has_a_relayed_source():
    for name in C.NAMES:
        for rid in C.ROUTE_IDS[name]:
            assert f"{name}/{rid}" in C.IDENTITY_SOURCES
    for name, rid in C.LEGACY_IDS.items():
        assert f"{name}/{rid}" in C.IDENTITY_SOURCES
    relayed = [v for v in C.IDENTITY_SOURCES.values() if v.startswith("RELAYED")]
    assert len(relayed) >= 14


def test_checker_agrees_with_every_example_record():
    spec = importlib.util.spec_from_file_location(
        "check_constants", ROOT / "checker" / "check_constants.py"
    )
    chk = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(chk)
    for name in C.NAMES:
        for K in (1, 2, 7, 25):
            for route in (1, 2):
                chk.check_record(C.certificate(name, K, route))
