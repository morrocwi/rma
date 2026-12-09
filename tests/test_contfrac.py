# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Tests for rma.contfrac (finite continued fractions and J-fractions).

Every claim is about the finite inputs generated here. Equations are
NOT YET IN TOLEDO / PROPOSAL (see docs/BRIDGE_CF.md).
"""

import importlib.util
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import pytest
from hypothesis import assume, given, settings
from hypothesis import strategies as st

import rma.contfrac as cf

ROOT = Path(__file__).resolve().parents[1]
# Moment record of the 4-node path case. Citation: companion paper, "Algebraic
# Structure from Finite Scalar Histories: Exact Reconstruction and
# Information-Loss Obstructions over the Rationals" (Y. Lahtee); no DOI exists
# yet.
PATH4_RECORDS = (1, 1, 2, 5, 14, 42, 132, 428)

fracs = st.fractions(min_value=-6, max_value=6, max_denominator=7)
nonzero = fracs.filter(lambda x: x != 0)


@st.composite
def cf_inputs(draw):
    n = draw(st.integers(min_value=1, max_value=30))
    a = draw(st.lists(fracs, min_size=n, max_size=n))
    b = draw(st.lists(fracs, min_size=n - 1, max_size=n - 1))
    return a, b


@st.composite
def jf_data(draw):
    n = draw(st.integers(min_value=1, max_value=7))
    alpha = draw(st.lists(fracs, min_size=n, max_size=n))
    beta = draw(st.lists(nonzero, min_size=n - 1, max_size=n - 1))
    return draw(nonzero), alpha, beta


# ---------------------------------------------------------------- Hypothesis


@settings(max_examples=1000, deadline=None)
@given(cf_inputs())
def test_routes_agree(data):
    a, b = data
    try:
        res = cf.convergents(a, b)
    except cf.ContFracZeroDenominator:
        assume(False)
    for k in range(len(a)):
        assert res.convergents[k] == res.p[k] / res.q[k]
        assert res.convergents[k] == cf.convergent_backward(a, b, k)
    for k in range(1, len(a)):
        assert res.diffs[k - 1] == res.convergents[k] - res.convergents[k - 1]
        assert res.diffs_relation[k - 1] == res.diffs[k - 1]


@settings(max_examples=250, deadline=None)
@given(jf_data())
def test_moments_reproduced_from_generated_jfraction(data):
    mu0, alpha, beta = data
    n = len(alpha)
    m = cf.moments_from_jfraction(mu0, alpha, beta, 2 * n)
    jf = cf.jfraction(m)
    assert jf.alpha == tuple(alpha)
    assert jf.beta == tuple(beta)
    assert jf.termination is None and not jf.dangling_beta
    assert cf.check_moments(jf) == ()
    assert all(a == b for _, a, b in cf.hankel_relation(jf))
    # two routes for the monic polynomial
    assert cf.poly_recurrence(alpha, beta, n) == cf.poly_hankel(m, n)


@settings(max_examples=250, deadline=None)
@given(st.lists(st.integers(min_value=-9, max_value=9), min_size=1, max_size=12))
def test_random_integer_records(rec):
    jf = cf.jfraction(rec)
    assert cf.check_moments(jf) == ()
    assert len(cf.hankel_relation(jf)) == len(jf.hankel)
    assert all(a == b for _, a, b in cf.hankel_relation(jf))
    if jf.termination is None:
        assert jf.hankel == tuple(
            cf.hankel_determinant(rec, i) for i in range(1, len(jf.hankel) + 1)
        )
    else:
        assert jf.hankel[-1] == 0


@settings(max_examples=50, deadline=None)
@given(cf_inputs())
def test_convention_three_term_recurrence(data):
    a, b = data
    try:
        res = cf.convergents(a, b)
    except cf.ContFracZeroDenominator:
        assume(False)
    for k in range(2, len(a)):
        assert res.p[k] == a[k] * res.p[k - 1] + b[k - 1] * res.p[k - 2]
        assert res.q[k] == a[k] * res.q[k - 1] + b[k - 1] * res.q[k - 2]


# ------------------------------------------------------------------- CF hand


def test_golden_and_pell_hand_cases():
    r = cf.convergents((1,) * 12, (1,) * 11)
    fib = [1, 1]
    while len(fib) < 14:
        fib.append(fib[-1] + fib[-2])
    assert [c for c in r.convergents] == [Q(fib[k + 1], fib[k]) for k in range(12)]
    pell = cf.convergents((1,) + (2,) * 6, (1,) * 6)
    assert pell.convergents[:4] == (Q(1), Q(3, 2), Q(7, 5), Q(17, 12))


def test_horizon_and_certificate():
    r = cf.convergents((1, 2, 3), (1, 1))
    rows = cf.horizon_rows(r)
    assert rows[0][2] is None and rows[1][2] == r.diffs[0]
    assert r.K == 2
    cert = cf.cf_certificate((1, 2, 3), (1, 1))
    assert cert["K"] == 2 and cert["label"] == "finite_diagnostic"


@pytest.mark.parametrize(
    "bad", [1.0, True, "nan", "inf", None, np.float64(1.0), Q(1, 2).__float__()]
)
def test_bad_entries_refused(bad):
    with pytest.raises(cf.ContFracTypeError) as e:
        cf.convergents([1, bad], [1])
    assert e.value.reason


def test_bad_shapes_refused():
    with pytest.raises(cf.ContFracTypeError):
        cf.convergents("12", [])
    with pytest.raises(cf.ContFracValueError):
        cf.convergents([], [])
    with pytest.raises(cf.ContFracValueError):
        cf.convergents([1, 2], [1, 1])
    with pytest.raises(cf.ContFracValueError):
        cf.convergents([1, 2, 3], [1])
    with pytest.raises(cf.ContFracValueError):
        cf.convergent_backward([1, 2], [1], 5)
    with pytest.raises(cf.ContFracValueError):
        cf.convergent_backward([1, 2], [1], True)


def test_zero_denominator_refused():
    with pytest.raises(cf.ContFracZeroDenominator, match="q_1"):
        cf.convergents([1, 0], [1])
    with pytest.raises(cf.ContFracZeroDenominator):
        cf.convergent_backward([1, 1, 0], [1, 1], 2)
    with pytest.raises(ArithmeticError):
        cf.rr_cf(-1, 3)
    assert issubclass(cf.ContFracZeroDenominator, cf.ContFracError)


def test_internal_disagreement_guards(monkeypatch):
    real = cf.convergent_backward
    monkeypatch.setattr(cf, "convergent_backward", lambda a, b, k: real(a, b, k) + 1)
    with pytest.raises(cf.ContFracError, match="routes disagree"):
        cf.convergents((1, 2), (1,))
    monkeypatch.setattr(cf, "convergent_backward", real)
    real_m = cf.convergents_matrix

    def bad_dets(a, b):
        p, q, d = real_m(a, b)
        return p, q, tuple(x + 1 for x in d)

    monkeypatch.setattr(cf, "convergents_matrix", bad_dets)
    with pytest.raises(cf.ContFracError, match="determinant relation"):
        cf.convergents((1, 2), (1,))


# --------------------------------------------------------------- determinants


def test_determinant_and_hankel_edges():
    assert cf.determinant([[0, 1], [1, 0]]) == -1
    assert cf.determinant([[1, 2], [2, 4]]) == 0
    assert cf.determinant([[2, 0], [0, 3]]) == 6
    with pytest.raises(cf.ContFracValueError):
        cf.determinant([[1, 2], [3]])
    assert cf.hankel_determinant([1, 1, 2], 0) == 1
    with pytest.raises(cf.ContFracValueError):
        cf.hankel_determinant([1, 1, 2], 3)
    with pytest.raises(cf.ContFracValueError):
        cf.hankel_determinant([1, 1, 2], True)


# ------------------------------------------------------------------ J-fraction


def test_path4_record():
    jf = cf.jfraction(PATH4_RECORDS)
    assert jf.alpha == (1, 2, 2, 1) and jf.beta == (1, 1, 1)
    assert jf.hankel == (1, 1, 1, 1) and jf.mu0 == 1
    assert jf.termination is None and not jf.dangling_beta
    assert cf.check_moments(jf) == ()
    assert cf.fixed_count(jf) == 8
    p_rec = cf.poly_recurrence(jf.alpha, jf.beta, 4)
    p_han = cf.poly_hankel(PATH4_RECORDS, 4)
    assert p_rec == p_han == tuple(Q(x) for x in (0, -4, 10, -6, 1))
    prod = cf.poly_mul(cf.poly_mul((0, 1), (-2, 1)), (2, -4, 1))
    assert prod == p_rec
    mat = jf.jacobi()
    assert mat[0] == (1, 1, 0, 0) and mat[1] == (1, 2, 1, 0)
    cont = cf.declared_continuation(jf, [0], 2)
    assert cont["values"] == ["1416", "4744"]
    assert cont["label"] == "declared_truncation" and cont["alpha_pad"] == "0"
    # 1416 + beta_4 under a different declared beta_4
    other = cf.declared_continuation(jf, [3], 1)
    assert other["values"] == ["1419"]


def test_catalan_agreement_up_to_m6():
    cat = [1, 1, 2, 5, 14, 42, 132, 429]
    assert list(PATH4_RECORDS[:7]) == cat[:7] and PATH4_RECORDS[7] != cat[7]
    assert cf.jfraction(cat).alpha[3] == 2


def test_odd_record_dangling_and_short():
    jf = cf.jfraction(PATH4_RECORDS[:7])
    assert jf.dangling_beta and jf.alpha == (1, 2, 2) and jf.beta == (1, 1, 1)
    one = cf.jfraction([3])
    assert one.alpha == () and one.beta == () and one.hankel == (3,)
    assert not one.dangling_beta
    with pytest.raises(cf.ContFracValueError):
        cf.jfraction([])


def test_degenerate_records():
    d = cf.jfraction((1, 1, 1, 1, 1))
    assert d.termination == cf.Termination(1, "H_2 = 0 (sigma_1,1 = 0)")
    assert d.alpha == (1,) and d.beta == () and d.hankel == (1, 0)
    assert cf.check_moments(d) == () and cf.fixed_count(d) == 3
    z = cf.jfraction((0, 5, 7))
    assert z.termination.level == 0 and z.hankel == (0,) and z.alpha == ()
    assert cf.fixed_count(z) == 1 and cf.check_moments(z) == ()
    assert cf.hankel_relation(z) == ((1, 0, 0),)
    h3 = cf.jfraction((1, 0, 1, 0, 1, 1, 0))
    assert h3.termination is not None and h3.termination.level == 2
    neg = cf.jfraction((1, 0, -1, 0, 1))
    assert neg.beta == (-1,) and neg.alpha == (0, 0)
    assert cf.check_moments(neg) == ()


def test_jacobi_matrix_refusals():
    assert cf.jacobi_matrix([1, 2], [3]) == ((1, 1), (3, 2))
    assert cf.jacobi_matrix([1, 2], [3, 4])[1] == (3, 2)
    with pytest.raises(cf.ContFracValueError):
        cf.jacobi_matrix([], [])
    with pytest.raises(cf.ContFracValueError):
        cf.jacobi_matrix([1, 2], [])


def test_moments_and_polynomial_refusals():
    with pytest.raises(cf.ContFracValueError):
        cf.moments_from_jfraction(1, [1], [], -1)
    with pytest.raises(cf.ContFracValueError):
        cf.moments_from_jfraction(1, [1], [], True)
    with pytest.raises(cf.ContFracTypeError):
        cf.moments_from_jfraction(1.5, [1], [], 2)
    with pytest.raises(cf.ContFracValueError):
        cf.poly_recurrence([1], [], 3)
    with pytest.raises(cf.ContFracValueError):
        cf.poly_recurrence([1], [], -1)
    assert cf.poly_recurrence([1, 2], [3], 0) == (1,)
    with pytest.raises(cf.ContFracValueError):
        cf.poly_hankel([1, 1], 2)
    with pytest.raises(cf.ContFracValueError):
        cf.poly_hankel([1, 1], 0)
    with pytest.raises(cf.ContFracZeroDenominator):
        cf.poly_hankel([1, 1, 1, 1], 2)


def test_certificates_shape():
    c = cf.jfraction_certificate(PATH4_RECORDS)
    assert c["alpha"] == ["1", "2", "2", "1"] and c["fixed"] == 8
    assert c["series"] == [str(x) for x in PATH4_RECORDS] and "continuation" not in c
    c2 = cf.jfraction_certificate(
        PATH4_RECORDS, cf.declared_continuation(cf.jfraction(PATH4_RECORDS), [0], 1)
    )
    assert c2["continuation"]["values"] == ["1416"]


# ---------------------------------------------------------- Rogers-Ramanujan


def test_rr_finite_part_values():
    r = cf.rr_cf(Q(1, 2), 4)
    assert [r.convergents[k + 1] for k in range(1, 5)] == [
        Q(2, 3), Q(5, 7), Q(22, 31), Q(93, 131)
    ]
    assert cf.rr_cf(0, 0).convergents[-1] == 1
    assert cf.rr_prefactor_hold() == {
        "prefactor": "q^(1/5)", "status": "HOLD", "value": None
    }
    with pytest.raises(cf.ContFracValueError):
        cf.rr_cf(Q(1, 2), -1)
    with pytest.raises(cf.ContFracValueError):
        cf.rr_cf(Q(1, 2), True)


@pytest.mark.parametrize("k", range(1, 10))
def test_rr_series_first_difference(k):
    res = cf.rr_series_compare(k, 60)
    assert res["first_difference"] == (k + 1) * (k + 2) // 2


def test_rr_series_edges():
    assert cf.rr_series_compare(3, 5)["first_difference"] is None
    res = cf.rr_series_compare(5, 3)  # K above deg: tail shift beyond deg
    assert res["deg"] == 3 and len(res["finite_series"]) == 4
    for bad in ((-1, 5), (True, 5), (1, 0), (1, True)):
        with pytest.raises(cf.ContFracValueError):
            cf.rr_series_compare(*bad)
    with pytest.raises(cf.ContFracValueError):
        cf._s_inv([Q(2)], 3)


# ------------------------------------------------------------------ examples


def test_examples_are_reproduced_byte_for_byte(tmp_path):
    spec = importlib.util.spec_from_file_location(
        "contfrac_examples", ROOT / "examples" / "contfrac_examples.py"
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.main(["x"]) == 0  # stdout only, writes no file
    assert mod.main(["x", str(tmp_path)]) == 0
    for name in ("contfrac_examples.txt", "contfrac_certificates.json"):
        got = (tmp_path / name).read_bytes()
        assert got == (ROOT / "examples" / "out" / name).read_bytes()
    assert mod.catalan(5) == [1, 1, 2, 5, 14]
    assert mod.motzkin(6) == [1, 1, 2, 4, 9, 21]
    assert mod.bell(6) == [1, 1, 2, 5, 15, 52]
    assert mod.factorial(5) == [1, 1, 2, 6, 24]
