# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""The independent checker (checker/check_contfrac.py): acceptance and forgery.

The checker imports nothing from `rma`; this test file is the only place the
two meet. Every mutant below must be REJECTED.
"""

import copy
import importlib.util
import json
from pathlib import Path

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

import rma.contfrac as cf

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "check_contfrac", ROOT / "checker" / "check_contfrac.py"
)
chk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(chk)

# Moment record of the 4-node path case. Citation: companion paper, "Algebraic
# Structure from Finite Scalar Histories: Exact Reconstruction and
# Information-Loss Obstructions over the Rationals" (Y. Lahtee); no DOI exists
# yet.
PATH4_RECORDS = (1, 1, 2, 5, 14, 42, 132, 428)
CAUGHT = (chk.Bad, KeyError, TypeError, ValueError, ZeroDivisionError)


def good_jf():
    cont = cf.declared_continuation(cf.jfraction(PATH4_RECORDS), [0], 2)
    return cf.jfraction_certificate(PATH4_RECORDS, cont)


def good_cf():
    return cf.cf_certificate((1, 2, 3, 4), (1, 1, 2))


def doc_of(*recs):
    return {"records": [copy.deepcopy(r) for r in recs]}


def test_checker_accepts_own_certificates():
    docs = [
        doc_of(good_jf(), good_cf()),
        doc_of(cf.jfraction_certificate((1, 1, 1, 1, 1))),  # termination
        doc_of(cf.jfraction_certificate((0, 5, 7))),
        doc_of(cf.jfraction_certificate(PATH4_RECORDS[:7])),  # dangling
        doc_of(cf.jfraction_certificate([3])),
        doc_of(cf.jfraction_certificate((1, 0, -1, 0, 1))),  # negative beta
    ]
    for d in docs:
        assert chk.check_doc(d) == len(d["records"])


@settings(max_examples=100, deadline=None)
@given(st.lists(st.integers(min_value=-9, max_value=9), min_size=1, max_size=12))
def test_checker_accepts_random_record_certificates(rec):
    assert chk.check_doc(doc_of(cf.jfraction_certificate(rec))) == 1


def test_checker_main(tmp_path, capsys):
    ok = tmp_path / "ok.json"
    ok.write_text(json.dumps(doc_of(good_jf(), good_cf())))
    assert chk.main(["x", str(ok)]) == 0
    assert "OK: 2 records" in capsys.readouterr().out
    bad = doc_of(good_jf())
    bad["records"][0]["alpha"][0] = "2"
    p = tmp_path / "bad.json"
    p.write_text(json.dumps(bad))
    assert chk.main(["x", str(p)]) == 1
    assert capsys.readouterr().out.startswith("REJECT")


def _set(path_keys, value):
    def f(r):
        t = r
        for k in path_keys[:-1]:
            t = t[k]
        t[path_keys[-1]] = value
    return f


def _inc(key, i, delta):
    from fractions import Fraction as Q

    def f(r):
        r[key][i] = str(Q(r[key][i]) + delta)
    return f


def _swap(key, i, j):
    def f(r):
        r[key][i], r[key][j] = r[key][j], r[key][i]
    return f


def _neg(key, i):
    def f(r):
        v = r[key][i]
        r[key][i] = v[1:] if v.startswith("-") else "-" + v
    return f


def _drop(key):
    def f(r):
        r[key].pop()
    return f


def _add(key, val):
    def f(r):
        r[key].append(val)
    return f


def _extend_record(r):
    # the declared continuation 1416, 4744 relabelled as part of the record
    r["moments"] += ["1416", "4744"]


def _label_record(r):
    r["continuation"]["label"] = "record"


def _first_index(r):
    r["continuation"]["first_index"] = 7


JF_MUTANTS = {
    "alpha +1": _inc("alpha", 0, 1),
    "alpha -1 (last)": _inc("alpha", 3, -1),
    "beta +1": _inc("beta", 1, 1),
    "beta sign flip": _neg("beta", 0),
    "swap alpha levels": _swap("alpha", 0, 1),
    "drop last alpha": _drop("alpha"),
    "drop last beta": _drop("beta"),
    "add alpha level": _add("alpha", "1"),
    "add beta level": _add("beta", "1"),
    "wrong mu0": _set(["mu0"], "2"),
    "one moment changed": _inc("moments", 5, 1),
    "series changed, alpha/beta not": _inc("series", 6, 1),
    "series truncated": _drop("series"),
    "float entry": _set(["alpha", 0], 1.0),
    "str nan entry": _set(["alpha", 0], "nan"),
    "str inf entry": _set(["beta", 0], "inf"),
    "decimal string": _set(["mu0"], "1.0"),
    "zero denominator string": _set(["alpha", 1], "1/0"),
    "truncated alpha list": _set(["alpha"], ["1", "2"]),
    "truncated beta list": _set(["beta"], ["1"]),
    "hankel edited": _inc("hankel", 2, 1),
    "hankel dropped": _drop("hankel"),
    "fixed count edited": _set(["fixed"], 7),
    "termination flag set": _set(["termination"], 2),
    "dangling flag flipped": _set(["dangling_beta"], True),
    "1416/4744 relabelled as record": _extend_record,
    "continuation label changed": _label_record,
    "continuation first_index changed": _first_index,
    "continuation value changed": _set(["continuation", "values", 0], "1417"),
    "continuation alpha pad changed": _set(["continuation", "alpha_pad"], "1"),
    "continuation beta changed": _set(["continuation", "declared_beta"], ["1"]),
    "wrong kind": _set(["kind"], "other"),
    "moments missing": lambda r: r.pop("moments"),
}

CF_MUTANTS = {
    "K label changed": _set(["K"], 2),
    "convergent numerator edited": _inc("p", 2, 1),
    "denominator edited": _inc("q", 2, 1),
    "convergent edited": _inc("convergents", 3, 1),
    "diff edited": _inc("diffs", 0, 1),
    "bits edited": _set(["bits", 1], 99),
    "b edited": _inc("b", 0, 1),
    "a edited": _inc("a", 1, 1),
    "a truncated": _drop("a"),
    "b truncated": _drop("b"),
    "float in a": _set(["a", 0], 1.5),
    "p truncated": _drop("p"),
    "zero tail forged": _set(["a"], ["1", "0", "0", "4"]),
}


def _all_cases():
    for name, m in JF_MUTANTS.items():
        yield f"jf: {name}", good_jf, m
    for name, m in CF_MUTANTS.items():
        yield f"cf: {name}", good_cf, m


CASES = list(_all_cases())


def test_at_least_ten_mutants():
    assert len(CASES) >= 10


@pytest.mark.parametrize("name,base,mut", CASES, ids=[c[0] for c in CASES])
def test_forgery_rejected(name, base, mut):
    rec = copy.deepcopy(base())
    mut(rec)
    with pytest.raises(CAUGHT):
        chk.check_doc({"records": [rec]})


def test_forgery_score():
    rejected = 0
    for _, base, mut in CASES:
        rec = copy.deepcopy(base())
        mut(rec)
        try:
            chk.check_doc({"records": [rec]})
        except CAUGHT:
            rejected += 1
    assert rejected == len(CASES)


@pytest.mark.parametrize(
    "doc", [None, [], {}, {"records": []}, {"records": [3]}, {"records": "x"}]
)
def test_document_shape_rejected(doc):
    with pytest.raises(CAUGHT):
        chk.check_doc(doc)
