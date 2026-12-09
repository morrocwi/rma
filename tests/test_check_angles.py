# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""The independent angle checker (checker/check_angles.py): acceptance and forgery.

The checker imports nothing from `rma`; this file is where the two meet. Every
mutant below must be REJECTED.
"""

import copy
import importlib.util
import json
from fractions import Fraction as F
from pathlib import Path

import pytest

import rma.rotation as R

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "check_angles", ROOT / "checker" / "check_angles.py"
)
chk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(chk)
CAUGHT = (chk.Bad, KeyError, TypeError, ValueError, ZeroDivisionError)


def good():
    return R.angle_certificate(F(3, 5))


def good_exact():
    return R.angle_certificate(F(-1, 2))


def good_short():
    return R.angle_certificate(F(-2, 7), 40, 10)


def _set(path, value):
    def f(r):
        d = r
        for p in path[:-1]:
            d = d[p]
        d[path[-1]] = value
    return f


def _inc(path, delta):
    def f(r):
        d = r
        for p in path[:-1]:
            d = d[p]
        d[path[-1]] = str(F(d[path[-1]]) + delta)
    return f


MUTANTS = {
    "counting lo +1/1000": (good, _inc(("counting", "lo"), F(1, 1000))),
    "counting hi -1/1000": (good, _inc(("counting", "hi"), F(-1, 1000))),
    "counting shifted one cell": (
        good, lambda r: r["counting"].update(lo=str(F(r["counting"]["lo"]) + F(1, 402)),
                                             hi=str(F(r["counting"]["hi"]) + F(1, 402)))),
    "analytic lo +1": (good, _inc(("analytic", "lo"), F(1, 10**12))),
    "analytic hi -1": (good, _inc(("analytic", "hi"), F(-1, 10**12))),
    "intersection widened": (good, _inc(("intersection", "hi"), F(1, 10**6))),
    "intersection narrowed": (good, _inc(("intersection", "lo"), F(1, 10**9))),
    "width edited": (good, _inc(("counting", "width"), F(1, 10**9))),
    "c changed": (good, _set(("c",), "2/5")),
    "c sign flipped": (good, _set(("c",), "-3/5")),
    "c above one": (good, _set(("c",), "3/2")),
    "N shifted": (good, _set(("N",), 199)),
    "K shifted": (good, _set(("K",), 29)),
    "K as float": (good, _set(("K",), 30.0)),
    "N as bool": (good, _set(("N",), True)),
    "label upgraded": (good, _set(("label",), "Th_coqc")),
    "kind wrong": (good, _set(("kind",), "constant")),
    "float lo": (good, _set(("counting", "lo"), 0.2)),
    "decimal string hi": (good, _set(("analytic", "hi"), "0.2")),
    "zero denominator": (good, _set(("counting", "hi"), "1/0")),
    "box key missing": (good, lambda r: r["analytic"].pop("width")),
    "box extra key": (good, lambda r: r["analytic"].update(extra="1")),
    "box dropped": (good, lambda r: r.pop("intersection")),
    "record extra key": (good, lambda r: r.update(extra="1")),
    "record extra key on exact case": (good_exact, lambda r: r.update(note="x")),
    "record extra key shadowing": (good, lambda r: r.update(Label="finite_diagnostic")),
    "exact case edited": (good_exact, _set(("analytic", "lo"), "1/4")),
    "exact case widened": (good_exact, _inc(("counting", "hi"), F(1, 1000))),
    "short run edited": (good_short, _inc(("analytic", "hi"), F(-1, 10**6))),
}


@pytest.mark.parametrize("name", MUTANTS)
def test_forgery_rejected(name):
    base, mut = MUTANTS[name]
    rec = copy.deepcopy(base())
    mut(rec)
    with pytest.raises(CAUGHT):
        chk.check_doc({"records": [rec]})


def test_at_least_ten_mutants_all_rejected():
    assert len(MUTANTS) >= 10
    rejected = 0
    for base, mut in MUTANTS.values():
        rec = copy.deepcopy(base())
        mut(rec)
        try:
            chk.check_doc({"records": [rec]})
        except CAUGHT:
            rejected += 1
    assert rejected == len(MUTANTS)


def test_checker_accepts_many_values_and_main(tmp_path, capsys):
    cs = [F(p, q) for q in range(2, 14) for p in range(-q + 1, q) if F(p, q) != 0]
    recs = [R.angle_certificate(c, 60, 12) for c in sorted(set(cs))]
    recs += [R.angle_certificate(c) for c in (F(0), F(1), F(-1), F(1, 2), F(-1, 2))]
    assert chk.check_doc({"records": recs}) == len(recs)
    ok = tmp_path / "ok.json"
    ok.write_text(json.dumps({"records": [good(), good_exact()]}))
    assert chk.main(["x", str(ok)]) == 0
    assert "OK: 2 angle records" in capsys.readouterr().out
    bad = {"records": [good()]}
    bad["records"][0]["counting"]["lo"] = "1"
    p = tmp_path / "bad.json"
    p.write_text(json.dumps(bad))
    assert chk.main(["x", str(p)]) == 1
    assert capsys.readouterr().out.startswith("REJECT")


def test_shipped_example_file_is_accepted():
    doc = json.loads((ROOT / "examples" / "out" / "angles.json").read_text())
    assert chk.check_doc(doc) == len(doc["records"]) == 9


@pytest.mark.parametrize(
    "doc", [None, [], {}, {"records": []}, {"records": [3]}, {"records": "x"}]
)
def test_document_shape_rejected(doc):
    with pytest.raises(CAUGHT):
        chk.check_doc(doc)


def test_checker_refuses_zero_terms_and_bad_shape():
    with pytest.raises(chk.Bad, match="v_1 = 0"):
        chk.counting(F(0), 5)
    with pytest.raises(chk.Bad, match="zero term"):
        chk.counting(F(1, 2), 5)
    with pytest.raises(chk.Bad, match="positivity"):
        chk.cf_bracket([1, 0, 1], [1, 1])
    with pytest.raises(chk.Bad, match="shape"):
        chk.cf_bracket([1, 1], [])
