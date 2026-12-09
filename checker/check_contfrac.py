# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Independent checker for continued-fraction and J-fraction records.

Imports nothing from `rma`. Usage: python checker/check_contfrac.py FILE.json
FILE is {"records": [...]}; each record has kind "cf" or "jfraction".
It recomputes from the INPUT (a, b / moments), never from stored outputs:
  cf:        backward evaluation, the three-term recurrence for p, q, direct
             differences, the determinant relation, denominator bits.
  jfraction: Hankel determinants (Gauss over Q) -> alpha, beta by determinant
             ratios (a different route from the Chebyshev algorithm), the
             relation H_n = mu0^n prod beta_i^(n-i), the series by Motzkin
             path weights, and any declared continuation.
Every stored list has its length checked before it is compared (no short zip).
"""

import json
import re
import sys
from fractions import Fraction as Q


class Bad(Exception):
    pass


def q(s):
    if type(s) is not str or not re.fullmatch(r"-?\d+(/[1-9]\d*)?", s):
        raise Bad(f"not an exact rational string: {s!r}")
    return Q(s)


def qlist(rec, key, n=None):
    v = rec.get(key)
    if not isinstance(v, list):
        raise Bad(f"{key} missing or not a list")
    if n is not None and len(v) != n:
        raise Bad(f"{key} has length {len(v)}, expected {n}")
    return [q(x) for x in v]


def same(name, got, want):
    if len(got) != len(want) or any(x != y for x, y in zip(got, want)):
        raise Bad(f"{name} does not match recomputation")


def det(rows):
    m = [list(r) for r in rows]
    n, d = len(m), Q(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            return Q(0)
        if p != c:
            m[c], m[p], d = m[p], m[c], -d
        d *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return d


def hk(m, n, s=0):
    return det([[m[i + j + s] for j in range(n)] for i in range(n)])


def check_cf(r):
    a, b = qlist(r, "a"), qlist(r, "b")
    k_ = len(a) - 1
    if k_ < 0 or len(b) != k_ or r.get("K") != k_:
        raise Bad("shape: need len(b) == len(a) - 1 == K")
    c, p, qq = qlist(r, "convergents", k_ + 1), qlist(r, "p", k_ + 1), qlist(r, "q", k_ + 1)
    d, bits = qlist(r, "diffs", k_), r.get("bits")
    if not isinstance(bits, list) or len(bits) != k_ + 1:
        raise Bad("bits has the wrong length")
    want = []
    for k in range(k_ + 1):
        t = a[k]
        for j in range(k, 0, -1):
            if t == 0:
                raise Bad("zero tail")
            t = a[j - 1] + b[j - 1] / t
        want.append(t)
    same("convergents", c, want)
    pw, qw, pp, qp = [a[0]], [Q(1)], Q(1), Q(0)
    for k in range(1, k_ + 1):
        pw.append(a[k] * pw[-1] + b[k - 1] * (pw[-2] if k > 1 else pp))
        qw.append(a[k] * qw[-1] + b[k - 1] * (qw[-2] if k > 1 else qp))
        if qw[-1] == 0:
            raise Bad("q_k = 0")
    same("p", p, pw)
    same("q", qq, qw)
    same("diffs", d, [want[k] - want[k - 1] for k in range(1, k_ + 1)])
    prod = Q(1)
    for k in range(1, k_ + 1):
        prod *= b[k - 1]
        if pw[k] * qw[k - 1] - pw[k - 1] * qw[k] != (1 if k % 2 else -1) * prod:
            raise Bad("determinant relation fails")
    if bits != [x.denominator.bit_length() for x in want]:
        raise Bad("bits do not match")


def series(mu, al, be, count):
    size = max(len(al), len(be) + 1)
    w, out = [Q(1)] + [Q(0)] * (size - 1), []
    for _ in range(count):
        out.append(mu * w[0])
        w = [(al[i] * w[i] if i < len(al) else 0)
             + (w[i + 1] if i + 1 < size else 0)
             + (be[i - 1] * w[i - 1] if i else 0) for i in range(size)]
    return out


def check_jf(r):
    m = qlist(r, "moments")
    n = len(m)
    if n < 1 or q(r.get("mu0")) != m[0]:
        raise Bad("moments empty or mu0 differs from m_0")
    h = [Q(1)] + [hk(m, i) for i in range(1, (n + 1) // 2 + 1)]
    # s_k = alpha_0 + .. + alpha_{k-1} = D_k / H_k, D_k = H_k with its last
    # column (m_{i+k-1}) replaced by (m_{i+k}).
    hs = [None] + [
        det([[m[i + (j if j < k - 1 else k)] for j in range(k)] for i in range(k)])
        for k in range(1, n // 2 + 1)
    ]
    al, be, hl, term, k = [], [], [], None, 0
    while 2 * k <= n - 1:
        hl.append(h[k + 1])
        if h[k + 1] == 0:
            term = k
            break
        if k:
            be.append(h[k + 1] * h[k - 1] / h[k] ** 2)
        if 2 * k + 2 > n:
            break
        al.append(hs[k + 1] / h[k + 1] - (hs[k] / h[k] if k else 0))
        k += 1
    dangling = term is None and len(be) == len(al) and len(al) > 0
    if r.get("termination") != term or r.get("dangling_beta") != dangling:
        raise Bad("termination or dangling flag differs")
    same("alpha", qlist(r, "alpha", len(al)), al)
    same("beta", qlist(r, "beta", len(be)), be)
    same("hankel", qlist(r, "hankel", len(hl)), hl)
    be0 = be + ([Q(0)] if term else [])
    for i, hv in enumerate(hl, 1):
        want = m[0] ** i
        for j in range(1, i):
            want *= be0[j - 1] ** (i - j)
        if hv != want:
            raise Bad(f"Hankel relation fails at n={i}")
    fixed = n if term is None else 2 * term + 1
    if r.get("fixed") != fixed:
        raise Bad("fixed count differs")
    ser = series(m[0], al, be, fixed)
    same("series", qlist(r, "series", fixed), ser)
    same("series vs moments", ser, m[:fixed])
    c = r.get("continuation")
    if c is not None:
        if c.get("label") != "declared_truncation" or c.get("first_index") != n:
            raise Bad("continuation must be declared_truncation at first_index = N")
        if c.get("alpha_pad") != "0":
            raise Bad("alpha pad must be declared as 0")
        db = qlist(c, "declared_beta")
        vals = c.get("values")
        if not isinstance(vals, list):
            raise Bad("continuation values missing")
        got = series(m[0], al, be + db, n + len(vals))[n:]
        same("continuation", [q(x) for x in vals], got)


def check_record(r):
    kind = r.get("kind") if isinstance(r, dict) else None
    if kind == "cf":
        check_cf(r)
    elif kind == "jfraction":
        check_jf(r)
    else:
        raise Bad(f"unknown kind {kind!r}")


def check_doc(doc):
    recs = doc.get("records") if isinstance(doc, dict) else None
    if not isinstance(recs, list) or not recs:
        raise Bad("records missing")
    for r in recs:
        check_record(r)
    return len(recs)


def main(argv):
    with open(argv[1], encoding="utf-8") as f:
        doc = json.load(f)
    try:
        print(f"OK: {check_doc(doc)} records re-checked")
    except (Bad, KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        print(f"REJECT: {e}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
