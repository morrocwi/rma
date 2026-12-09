# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Mutation test for the independent checker: every corrupted certificate
(exactly one entry changed) must be rejected. Imports only the checker."""

import copy
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "checker"))

import check_certificates as ck  # noqa: E402


def _f(x):
    return f"{x.numerator}/{x.denominator}"


def mutations(bundle, per_kind=25):
    """Yield (kind, corrupted certificate, config) with exactly one change."""
    certs = bundle["certs"]
    cfgs = bundle["configs"]
    refused = [c for c in certs if c["kind"] == "state" and c["verdict"] == "refused"]
    withd = [c for c in certs if c["kind"] == "state" and "D" in c]
    quad_ok = [c for c in certs if c["kind"] == "quadratic" and c["verdict"] == "certified"]
    quad_no = [c for c in certs if c["kind"] == "quadratic" and c["verdict"] == "refused"]
    for c in refused[:per_kind]:  # 1: kernel entry on an observed column
        cfg = cfgs[c["config"]]
        p = ck.dense(ck.rows_of(cfg, c["placement"]), cfg["d"])
        col = next(j for j in range(cfg["d"]) if any(r[j] for r in p))
        m = copy.deepcopy(c)
        m["kernel"][0][col] = _f(Q(m["kernel"][0][col]) + 1)
        yield "kernel-entry", m, cfg
    for c in withd:  # 2: D entry where P column i and P row j are nonzero
        cfg = cfgs[c["config"]]
        p = ck.dense(ck.rows_of(cfg, c["placement"]), cfg["d"])
        j = next(r for r in range(len(p)) if any(p[r]))
        i = next(k for k in range(cfg["d"]) if p[j][k])
        m = copy.deepcopy(c)
        m["D"][i][j] = _f(Q(m["D"][i][j]) + 1)
        yield "D-entry", m, cfg
    for c in refused[:per_kind] + withd:  # 3: wrong rank claim
        m = copy.deepcopy(c)
        m["rank"] += 1
        yield "rank-claim", m, cfgs[c["config"]]
    for c in quad_ok[:per_kind]:  # 4: H entry hitting a nonzero row of N
        cfg = cfgs[c["config"]]
        p = ck.dense(ck.rows_of(cfg, c["placement"]), cfg["d"])
        dm = ck.mat(c["D"])
        dp = ck.mul(dm, p)
        j = next(r for r in range(cfg["d"])
                 if any((Q(r == k) - dp[r][k]) for k in range(cfg["d"])))
        m = copy.deepcopy(c)
        m["H"][0][j] = _f(Q(m["H"][0][j]) + 1)
        yield "H-entry", m, cfg
    for c in quad_no[:per_kind]:  # 5: witness column entry
        m = copy.deepcopy(c)
        m["witness"][0] = _f(Q(m["witness"][0]) + 1)
        yield "witness-entry", m, cfgs[c["config"]]
    for c in refused[:per_kind]:  # 6: verdict flip
        m = copy.deepcopy(c)
        m["verdict"] = "determined"
        yield "verdict-flip", m, cfgs[c["config"]]
    for c in refused[:per_kind]:  # 8: kernel vector truncated by two entries
        m = copy.deepcopy(c)
        m["kernel"][0] = m["kernel"][0][:-2]
        yield "kernel-length", m, cfgs[c["config"]]
    for c in quad_ok[:per_kind]:  # 9: H with a short row, and H with a missing row
        m = copy.deepcopy(c)
        m["H"][0] = m["H"][0][:-1]
        yield "H-row-length", m, cfgs[c["config"]]
        m = copy.deepcopy(c)
        m["H"] = m["H"][:-1]
        yield "H-row-count", m, cfgs[c["config"]]
    for c in quad_no[:per_kind]:  # 10: witness truncated / extended
        m = copy.deepcopy(c)
        m["witness"] = m["witness"][:-1]
        yield "witness-length", m, cfgs[c["config"]]
    c = withd[0]  # 7: one entry of one stored P row (config corruption)
    cfg = copy.deepcopy(cfgs[c["config"]])
    cfg["blocks"][c["placement"][0]][0][0][1] = "7/3"
    yield "P-row-entry", c, cfg
    d = cfgs[c["config"]]["d"]
    first = c["placement"][0]
    for name, idx in (("index-above-d", d), ("index-far-above-d", d + 5),
                      ("index-negative", -1), ("index-bool", True),
                      ("index-float", 0.0), ("index-string", "0")):
        cfg = copy.deepcopy(cfgs[c["config"]])  # 11: bad P column index
        cfg["blocks"][first][0][0][0] = idx
        yield name, c, cfg
    cfg = copy.deepcopy(cfgs[c["config"]])  # 12: repeated column in one row
    cfg["blocks"][first][0].append(list(cfg["blocks"][first][0][0]))
    yield "index-repeat-in-row", c, cfg
    for name, pl in (("placement-repeat", c["placement"] + c["placement"][:1]),
                     ("placement-out-of-range", [len(cfgs[c["config"]]["blocks"])]),
                     ("placement-negative", [-1]), ("placement-bool", [True]),
                     ("placement-float", [0.0])):  # 13: bad placement list
        m = copy.deepcopy(c)
        m["placement"] = pl
        yield name, m, cfgs[c["config"]]
    for name, dd in (("d-plus-one", d + 1), ("d-minus-one", d - 1),
                     ("d-bool", True), ("d-float", float(d))):  # 14: declared d wrong
        cfg = copy.deepcopy(cfgs[c["config"]])
        cfg["d"] = dd
        yield name, c, cfg
    m = copy.deepcopy(c)  # 15: D with an extra row / a short row
    m["D"] = m["D"] + [m["D"][0]]
    yield "D-row-count", m, cfgs[c["config"]]
    m = copy.deepcopy(c)
    m["D"][0] = m["D"][0][:-1]
    yield "D-row-length", m, cfgs[c["config"]]
    c = refused[0]  # 16: auditor forgery: rank-deficient refusal relabelled
    cfg = copy.deepcopy(cfgs[c["config"]])  # "determined" by padding P with
    cfg["zero_rows"] += [[[cfg["d"], "1"]], [[cfg["d"] + 1, "1"]]]  # outside columns
    m = copy.deepcopy(c)
    m["verdict"], m["rank"] = "determined", cfg["d"]
    m.pop("kernel", None)
    yield "forgery-determined-outside-columns", m, cfg
    cfg = copy.deepcopy(cfgs[c["config"]])
    cfg["zero_rows"] += [[[-1, "1"]], [[-2, "1"]]]
    yield "forgery-determined-negative-columns", m, cfg


def bundle_mutations(bundle):
    """Yield (kind, small bundle) where a duplicated id may hide a bad cert."""
    cfgs = bundle["configs"]
    good = next(c for c in bundle["certs"] if c["kind"] == "state")
    bad = copy.deepcopy(good)
    bad["rank"] += 1
    yield "duplicate-id-bad-first", {"configs": cfgs, "certs": [bad, good]}
    yield "duplicate-id-bad-last", {"configs": cfgs, "certs": [good, bad]}
    yield "duplicate-id-identical", {"configs": cfgs, "certs": [good, copy.deepcopy(good)]}


def run(bundle):
    out = {}
    for kind, cert, cfg in mutations(bundle):
        bad = bool(ck.check_cert(cfg, cert))
        tot, rej = out.get(kind, (0, 0))
        out[kind] = (tot + 1, rej + bad)
    for kind, small in bundle_mutations(bundle):
        bad = any(ck.check_bundle(small).values())
        tot, rej = out.get(kind, (0, 0))
        out[kind] = (tot + 1, rej + bad)
    return out


if __name__ == "__main__":
    res = run(json.load(open(ROOT / "results" / "case14_certificates.json")))
    total = sum(t for t, _ in res.values())
    rejected = sum(r for _, r in res.values())
    text = json.dumps({"by_kind": {k: {"mutated": t, "rejected": r}
                                   for k, (t, r) in res.items()},
                       "mutated": total, "rejected": rejected}, indent=1)
    print(text)
    (ROOT / "results" / "mutation_test.json").write_text(text + "\n")
    sys.exit(0 if total == rejected else 1)
