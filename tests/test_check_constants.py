# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""The independent checker (checker/check_constants.py): acceptance and forgery.

The checker imports nothing from `rma`; this file is where the two meet. Every
mutant below must be REJECTED. Also: overclaim grep (B6) on the new docs and
byte-for-byte reproduction of the example outputs.
"""

import contextlib
import copy
import importlib.util
import io
import json
import re
from fractions import Fraction as F
from pathlib import Path

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

import rma.constants as C

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "check_constants", ROOT / "checker" / "check_constants.py"
)
chk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(chk)
CAUGHT = (chk.Bad, KeyError, TypeError, ValueError, ZeroDivisionError)


def good_cf():
    return C.certificate("e", 12)


def good_series():
    return C.certificate("zeta3", 9, 2)


def good_fast():
    return C.certificate("catalan", 6)


def good_slow():
    return C.certificate("zeta2", 8, "legacy")


def doc_of(*recs):
    return {"records": [copy.deepcopy(r) for r in recs]}


def test_checker_accepts_all_routes_and_main(tmp_path, capsys):
    recs = [C.certificate(n, K, r) for n in C.NAMES for K in (1, 3, 12) for r in (1, 2)]
    recs += [good_slow(), C.certificate("catalan", 4, "legacy")]
    assert chk.check_doc(doc_of(*recs)) == len(recs)
    ok = tmp_path / "ok.json"
    ok.write_text(json.dumps(doc_of(good_cf(), good_series())))
    assert chk.main(["x", str(ok)]) == 0
    assert "OK: 2 constants records" in capsys.readouterr().out
    bad = doc_of(good_cf())
    bad["records"][0]["lo"] = "1"
    p = tmp_path / "bad.json"
    p.write_text(json.dumps(bad))
    assert chk.main(["x", str(p)]) == 1
    assert capsys.readouterr().out.startswith("REJECT")


def test_shipped_example_file_is_accepted():
    doc = json.loads((ROOT / "examples" / "out" / "constants.json").read_text())
    assert chk.check_doc(doc) == len(doc["records"]) == 54
    assert doc["determinant_mismatches"] == 0 and doc["determinant_checks"] == 480


@settings(max_examples=60, deadline=None)
@given(st.sampled_from(C.NAMES), st.integers(min_value=1, max_value=40),
       st.sampled_from((1, 2)))
def test_checker_accepts_random_certificates(name, K, route):
    assert chk.check_doc(doc_of(C.certificate(name, K, route))) == 1


def _set(key, value):
    def f(r):
        r[key] = value
    return f


def _inc(key, delta):
    def f(r):
        r[key] = str(F(r[key]) + delta)
    return f


def _edit_list(key, i, delta):
    def f(r):
        r[key][i] = str(F(r[key][i]) + delta)
    return f


def _drop(key):
    def f(r):
        r[key].pop()
    return f


def _swap_ends(r):
    r["lo"], r["hi"] = r["hi"], r["lo"]


MUTANTS = {
    "lo +1/10^6": (good_cf, _inc("lo", F(1, 10**6))),
    "hi -1/10^6": (good_cf, _inc("hi", F(-1, 10**6))),
    "lo/hi swapped": (good_cf, _swap_ends),
    "lo == hi": (good_cf, lambda r: r.update(hi=r["lo"], width="0")),
    "width edited": (good_cf, _inc("width", F(1, 10**9))),
    "width zero": (good_cf, _set("width", "0")),
    "K shifted": (good_cf, _set("K", 11)),
    "K as float": (good_cf, _set("K", 12.0)),
    "K as bool": (good_cf, _set("K", True)),
    "route swapped to other family": (good_cf, _set("route", "series-inv-factorial")),
    "name changed": (good_cf, _set("name", "pi")),
    "unknown route": (good_cf, _set("route", "cf-gauss")),
    "label upgraded": (good_cf, _set("label", "Th_coqc")),
    "kind wrong": (good_cf, _set("kind", "cf")),
    "bits edited": (good_cf, _set("bits", 1)),
    "bits as string": (good_cf, _set("bits", "30")),
    "float lo": (good_cf, _set("lo", 2.718)),
    "decimal string hi": (good_cf, _set("hi", "2.7183")),
    "nan string": (good_cf, _set("lo", "nan")),
    "zero denominator": (good_cf, _set("hi", "1/0")),
    "a entry edited": (good_cf, _edit_list("a", 3, 1)),
    "b entry edited": (good_cf, _edit_list("b", 2, 1)),
    "a truncated": (good_cf, _drop("a")),
    "b truncated": (good_cf, _drop("b")),
    "a missing": (good_cf, lambda r: r.pop("a")),
    "a not a list": (good_cf, _set("a", "1,2,3")),
    "source loses RELAYED": (good_cf, _set("source", "classical identity")),
    "source missing": (good_cf, lambda r: r.pop("source")),
    "series: lo +1": (good_series, _inc("lo", F(1, 10**9))),
    "series: K shifted": (good_series, _set("K", 10)),
    "series: wrong name": (good_series, _set("name", "e")),
    "fast catalan hi lowered": (good_fast, _inc("hi", F(-1, 10**12))),
    "fast catalan route as slow": (good_fast, _set("route", "cf-euler-transform-slow")),
    "slow row a edited": (good_slow, _edit_list("a", 2, 1)),
    "slow row narrowed": (good_slow, _inc("hi", F(-1, 10**5))),
}


@pytest.mark.parametrize("name", MUTANTS)
def test_forgery_rejected(name):
    base, mut = MUTANTS[name]
    rec = copy.deepcopy(base())
    mut(rec)
    with pytest.raises(CAUGHT):
        chk.check_doc({"records": [rec]})


def test_at_least_fifteen_mutants_all_rejected():
    assert len(MUTANTS) >= 15
    rejected = 0
    for base, mut in MUTANTS.values():
        rec = copy.deepcopy(base())
        mut(rec)
        try:
            chk.check_doc({"records": [rec]})
        except CAUGHT:
            rejected += 1
    assert rejected == len(MUTANTS)


@pytest.mark.parametrize(
    "doc", [None, [], {}, {"records": []}, {"records": [3]}, {"records": "x"}]
)
def test_document_shape_rejected(doc):
    with pytest.raises(CAUGHT):
        chk.check_doc(doc)


def test_checker_refuses_failed_positivity_and_shape():
    with pytest.raises(chk.Bad, match="positivity"):
        chk.cf_bracket([1, 0, 1], [1, 1])
    with pytest.raises(chk.Bad, match="shape"):
        chk.cf_bracket([1, 1], [])
    with pytest.raises(chk.Bad, match="shape"):
        chk.cf_bracket([1, 1, 1], [1])


@settings(max_examples=60, deadline=None)
@given(st.sampled_from(C.NAMES), st.integers(min_value=2, max_value=30),
       st.sampled_from((1, 2)), st.integers(min_value=1, max_value=7))
def test_property_any_edit_of_lo_hi_width_is_caught(name, K, route, delta):
    rec = C.certificate(name, K, route)
    rec["lo"] = str(F(rec["lo"]) + F(delta, 10 ** (len(rec["lo"]) + 3)))
    with pytest.raises(CAUGHT):
        chk.check_doc(doc_of(rec))


# ----------------------------------------------------- B6 overclaim, examples

FORBIDDEN = (
    "proves irrational", "new formula", "discovers", "derives π", "derives pi",
    "computes π", "exact π", "π equals", "real physics confirmed",
    "derives frequency", "frequency of nature", "converges", "converge to",
    "as K → ∞", "limit",
)
NEW_FILES = (
    "docs/BRIDGE_CF.md", "src/rma/constants.py", "src/rma/rotation.py",
    "src/rma/rrvalue.py", "checker/check_constants.py", "checker/check_angles.py",
    "examples/constants_examples.py", "examples/out/constants_examples.txt",
)


@pytest.mark.parametrize("rel", NEW_FILES)
def test_b6_overclaim_grep(rel):
    text = (ROOT / rel).read_text(encoding="utf-8").lower()
    for phrase in FORBIDDEN:
        assert phrase.lower() not in text, f"{rel}: {phrase!r}"


def test_docs_say_representation_not_derivation():
    text = (ROOT / "docs" / "BRIDGE_CF.md").read_text(encoding="utf-8")
    assert "representation using Ramanujan's known closed form, not a derivation" in text
    assert "NOT YET IN TOLEDO / PROPOSAL" in text
    assert re.search(r"\| *constant *\| *route1 *\| *route2 *\| *K *\| *width *\| *status", text)
    assert "finite_diagnostic" in text and "RELAYED" in text


def test_examples_are_reproduced_byte_for_byte(tmp_path):
    spec2 = importlib.util.spec_from_file_location(
        "constants_examples", ROOT / "examples" / "constants_examples.py"
    )
    mod = importlib.util.module_from_spec(spec2)
    spec2.loader.exec_module(mod)
    assert mod.main(["x", str(tmp_path)]) == 0
    for name in ("constants_examples.txt", "constants.json", "angles.json"):
        assert (tmp_path / name).read_bytes() == (ROOT / "examples" / "out" / name).read_bytes()
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        assert mod.main(["x"]) == 0
    assert out.getvalue() == (ROOT / "examples" / "out" / "constants_examples.txt").read_text()


def test_sci_formatting():
    spec2 = importlib.util.spec_from_file_location(
        "constants_examples2", ROOT / "examples" / "constants_examples.py"
    )
    mod = importlib.util.module_from_spec(spec2)
    spec2.loader.exec_module(mod)
    assert mod.sci(0) == "0" and mod.sci(F(1, 81552480)) == "1.22e-8"
    assert mod.sci(F(5, 2)) == "2.50e0" and mod.sci(F(1, 10)) == "1.00e-1"
