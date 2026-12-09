# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Independent certificate checker. Imports nothing from `rma`.

Usage: python checker/check_certificates.py results/case14_certificates.json
(make it first with `make results`). Exact fractions only: rank of P, PDP = P,
N = I - DP = 0 (determined), Pw = 0 and independent kernel (refused), HN = 0 or
the stated nonzero HN column (quadratic). Kernel, H, D, witness must match the
declared d; indices must be ints in range, no repeats; ids unique. It trusts
the stored rows and H (KNOWN_RISKS N3).
"""

import json
import sys
from fractions import Fraction as Q


def rows_of(cfg, placement):
    d, nb = cfg["d"], len(cfg["blocks"])
    if type(d) is not int or d < 1 or (not isinstance(placement, list) or len(set(placement)) != len(placement)
            or not all(type(i) is int and 0 <= i < nb for i in placement)):
        raise ValueError("declared d or placement index")
    out = []
    for i in sorted(placement):
        out += cfg["blocks"][i]
    out += cfg["zero_rows"]
    for r in out:
        cols = [c for c, _ in r]
        if len(set(cols)) != len(cols) or not all(type(c) is int and 0 <= c < d for c in cols):
            raise ValueError("P column index")
    return [{c: Q(v) for c, v in r} for r in out]


def rank(rows):
    piv = {}
    for row in rows:
        row = dict(row)
        while True:
            hit = next((c for c in row if c in piv), None)
            if hit is None:
                break
            f = row[hit]
            for c, v in piv[hit].items():
                nv = row.pop(c, 0) - f * v
                if nv:
                    row[c] = nv
        if row:
            c0 = min(row)
            piv[c0] = {c: v / row[c0] for c, v in row.items()}
    return len(piv)


def dense(rows, d):
    return [[r.get(c, Q(0)) for c in range(d)] for r in rows]


def mul(a, b):
    cols = list(zip(*b)) if b else []
    return [[sum((x * y for x, y in zip(r, c)), Q(0)) for c in cols] for r in a]


def mat(m):
    return [[Q(x) for x in r] for r in m]


def check_dd(cfg, cert, p, d, errs):
    dm = mat(cert["D"])
    if len(dm) != d or any(len(r) != len(p) for r in dm):
        errs.append("D shape")
        return None
    dp = mul(dm, p)
    if mul(p, dp) != p:
        errs.append("PDP != P")
    return [[Q(i == j) - dp[i][j] for j in range(d)] for i in range(d)]


def check_cert(cfg, cert):
    try:
        return _check(cfg, cert)
    except (ValueError, TypeError, KeyError, IndexError, ZeroDivisionError) as e:
        return [f"malformed: {e!r}"]


def _check(cfg, cert):
    errs = []
    rows = rows_of(cfg, cert["placement"])
    d, r = cfg["d"], rank(rows)
    if cert["rank"] != r:
        errs.append(f"rank claimed {cert['rank']} actual {r}")
    p, kind, verdict = dense(rows, d), cert["kind"], cert["verdict"]
    if kind == "state" and verdict == "determined":
        if r != d:
            errs.append("claimed determined but rank < d")
        n = check_dd(cfg, cert, p, d, errs) if "D" in cert else None
        if n is not None and any(any(x) for x in n):
            errs.append("N != 0")
    elif kind == "state" and verdict == "refused":
        ker = mat(cert["kernel"])
        if r == d or len(ker) != d - r:
            errs.append("kernel count != d - rank")
        if any(len(w) != d for w in ker):
            errs.append("kernel vector length")
        else:
            if any(any(sum((a * b for a, b in zip(row, w)), Q(0)) for row in p) for w in ker):
                errs.append("P w != 0")
            if rank([{i: x for i, x in enumerate(w) if x} for w in ker]) != len(ker):
                errs.append("kernel not independent")
    elif kind == "quadratic" and verdict in ("certified", "refused"):
        n, h = check_dd(cfg, cert, p, d, errs), mat(cert["H"])
        if len(h) != d or any(len(r_) != d for r_ in h):
            errs.append("H shape")
        elif n is not None and verdict == "certified":
            if any(any(x) for x in mul(h, n)):
                errs.append("H N != 0")
        elif n is not None:
            j, wit = cert["witness_col"], mat([cert["witness"]])[0]
            if len(wit) != d:
                errs.append("witness length")
            elif type(j) is not int or not 0 <= j < d:
                errs.append("witness column index")
            else:
                col = [mul(h, n)[i][j] for i in range(d)]
                if col != wit or not any(col):
                    errs.append("witness column wrong or zero")
    else:
        errs.append("unknown kind or verdict")
    return errs


def check_bundle(bundle):
    """Return {cert id: errors}; a repeated id flags every copy (key id#k)."""
    out, seen = {}, {}
    for c in bundle["certs"]:
        k = seen[c["id"]] = seen.get(c["id"], 0) + 1
        errs = check_cert(bundle["configs"][c["config"]], c)
        key = c["id"] if k == 1 else f"{c['id']}#{k}"
        out[key] = errs + (["duplicate certificate id"] if k > 1 else [])
        if k == 2:
            out[c["id"]].append("duplicate certificate id")
    return out


if __name__ == "__main__":
    result = check_bundle(json.load(open(sys.argv[1])))
    bad = {k: v for k, v in result.items() if v}
    print(f"checked {len(result)} certificates, {len(bad)} failed")
    for k, v in bad.items():
        print(k, v)
    sys.exit(1 if bad else 0)
