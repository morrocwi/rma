# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Worked examples for the finite continued-fraction bridge (docs/BRIDGE_CF.md).

Usage: python examples/contfrac_examples.py [OUTDIR]  (OUTDIR = examples/out)
All numbers are exact. Every equation used here is NOT YET IN TOLEDO / PROPOSAL.
The published J-fraction forms below were read at the cited page or theorem and
are comparators only; they decide nothing. The Catalan form is derived, not
quoted.
"""

import contextlib
import json
import sys
from fractions import Fraction
from pathlib import Path

from rma.contfrac import (
    cf_certificate,
    check_moments,
    convergents,
    declared_continuation,
    hankel_relation,
    horizon_rows,
    jfraction,
    jfraction_certificate,
    poly_hankel,
    poly_mul,
    poly_recurrence,
    rr_cf,
    rr_prefactor_hold,
    rr_series_compare,
)

# Moment record of the 4-node path case. Citation: companion paper, "Algebraic
# Structure from Finite Scalar Histories: Exact Reconstruction and
# Information-Loss Obstructions over the Rationals" (Y. Lahtee); no DOI exists
# yet.
PATH4_RECORDS = (1, 1, 2, 5, 14, 42, 132, 428)
LEVELS = 16  # moments used for the literature comparison


def catalan(n):
    out, c = [], 1
    for k in range(n):
        out.append(c)
        c = c * 2 * (2 * k + 1) // (k + 2)
    return out


def motzkin(n):
    out = [1, 1]
    for k in range(2, n):
        out.append(((2 * k + 1) * out[k - 1] + (3 * k - 3) * out[k - 2]) // (k + 2))
    return out[:n]


def bell(n):
    out, row = [1], [1]
    for _ in range(n - 1):
        nxt = [row[-1]]
        for x in row:
            nxt.append(nxt[-1] + x)
        row = nxt
        out.append(row[0])
    return out


def factorial(n):
    out, f = [], 1
    for k in range(n):
        out.append(f)
        f *= k + 1
    return out


# name, moments, alpha_k, beta_k (published or derived forms), source
LITERATURE = (
    ("Catalan", catalan(LEVELS), lambda k: 1 if k == 0 else 2, lambda k: 1,
     "derived (even contraction of the S-fraction, Flajolet 1980 Prop. 5); "
     "OEIS A000108"),
    ("Motzkin", motzkin(LEVELS), lambda k: 1, lambda k: 1,
     "Flajolet 1980, Discrete Math. 32:125-161, Prop. 5, p. 135; OEIS A001006"),
    ("Bell", bell(LEVELS), lambda k: k + 1, lambda k: k,
     "Flajolet 1980, Thm. 2(ia), p. 140; OEIS A000110"),
    ("n!", factorial(LEVELS), lambda k: 2 * k + 1, lambda k: k * k,
     "Flajolet 1980, Thm. 3B, p. 145; OEIS A000142"),
)


def txt(x):
    return str(Fraction(x))


def show_path4_records(certs):
    print("== Worked moment record: finite_diagnostic ==")
    print("record:", ", ".join(map(str, PATH4_RECORDS)), f"(N = {len(PATH4_RECORDS)})")
    jf = jfraction(PATH4_RECORDS)
    print("alpha:", tuple(map(txt, jf.alpha)), " beta:", tuple(map(txt, jf.beta)))
    print("mu0:", txt(jf.mu0), " Hankel H_1..H_4:", tuple(map(txt, jf.hankel)))
    print("moments reproduced:", "all" if not check_moments(jf) else "NO")
    print("rows (n, Hankel by Gauss, mu0^n prod beta^(n-i)):",
          [(n, txt(a), txt(b)) for n, a, b in hankel_relation(jf)])
    p_rec = poly_recurrence(jf.alpha, jf.beta, 4)
    p_han = poly_hankel(jf.moments, 4)
    print("P_4 by three-term recurrence (low degree first):", tuple(map(txt, p_rec)))
    print("P_4 by Hankel-determinant formula             :", tuple(map(txt, p_han)))
    prod = poly_mul(poly_mul((0, 1), (-2, 1)), (2, -4, 1))
    print("x*(x-2)*(x^2-4x+2) by exact multiplication    :", tuple(map(txt, prod)))
    print("two routes equal:", p_rec == p_han, " factorisation equal:", prod == p_rec)
    print("x^2-4x+2 is kept as a factor; no root is evaluated.")
    cont = declared_continuation(jf, [0], 2)
    print("Values under the declared truncation beta_4 = 0 (alpha pad 0):",
          f"m_8 = {cont['values'][0]}, m_9 = {cont['values'][1]};",
          "m_8 = 1416 + beta_4. These are NOT fixed by the record.")
    print("The record agrees with the Catalan numbers for m_0..m_6 and differs at"
          " m_7 (428, not 429): alpha_3 = 1 here, 2 for Catalan.")
    certs.append(jfraction_certificate(PATH4_RECORDS, cont))


def show_literature(certs):
    print("\n== Published J-fraction forms (A3 cross-check; comparator only) ==")
    for name, mom, fa, fb, src in LITERATURE:
        jf = jfraction(mom)
        a_ok = all(a == fa(k) for k, a in enumerate(jf.alpha))
        b_ok = all(b == fb(k) for k, b in enumerate(jf.beta, 1))
        print(f"{name}: levels alpha_0..alpha_{len(jf.alpha) - 1}, "
              f"beta_1..beta_{len(jf.beta)} from N = {len(mom)} moments")
        print(f"  alpha = {tuple(map(txt, jf.alpha))}")
        print(f"  beta  = {tuple(map(txt, jf.beta))}")
        print(f"  equal to the cited form: alpha {a_ok}, beta {b_ok}; "
              f"mu0 = {txt(jf.mu0)}; H_1..H_6 = "
              f"{tuple(map(txt, jf.hankel[:6]))}")
        print(f"  source: {src}")
        certs.append(jfraction_certificate(mom))
    print("Convention: Catalan with alpha_0 = 1 is the J-fraction of the moments"
          " C_0, C_1, ...; the S-fraction (beta alone) is a different contraction.")


def show_rr(certs):
    print("\n== Rogers-Ramanujan finite part at rational q (finite_diagnostic) ==")
    print("Finite part F_K(q) = 1/(1 + q/(1 + q^2/(... + q^K/1))), exact.")
    print("Prefactor:", rr_prefactor_hold())
    for qv in (Fraction(1, 2), Fraction(1, 3), Fraction(-1, 5)):
        res = rr_cf(qv, 30)
        print(f"q = {qv}:  K, bits of denominator of F_K, bits of numerator of"
              " F_K - F_{K-1}; F_K shown for K <= 4")
        for k in range(1, 31):
            c = res.convergents[k + 1]  # F_K is convergent K+1 of the record
            d = res.diffs[k]
            shown = f" F_K = {c}" if k <= 4 else ""
            print(f"  K={k:2d} {c.denominator.bit_length():4d} "
                  f"{abs(d.numerator).bit_length():4d}{shown}")
        certs.append(cf_certificate(res.a, res.b))
    print("Zero denominator is refused (typed error), e.g. q = -1:")
    try:
        rr_cf(-1, 3)
    except ArithmeticError as err:
        print("  refused:", err)
    print("Formal q-series: first power where F_K differs from truncated H/G"
          " (degree 60):")
    for k in range(1, 10):
        cmp = rr_series_compare(k, 60)
        print(f"  K={k}: first difference at q^{cmp['first_difference']}; "
              f"(K+1)(K+2)/2 = {(k + 1) * (k + 2) // 2}")
    print("H and G are truncated comparators here; nothing is claimed beyond"
          " degree 60.")


def report(certs):
    show_path4_records(certs)
    show_literature(certs)
    show_rr(certs)
    print("\n== Finite horizon, [1; 1, 1, 1, 1, 1, 1] (b_k = 1) ==")
    for k, c, d, bits in horizon_rows(convergents((1,) * 7, (1,) * 6)):
        print(f"  K={k} c_K={c} diff={'-' if d is None else d} bits={bits}")


def main(argv):
    """With an output directory, write the text and the certificates there."""
    certs = []
    if len(argv) < 2:
        report(certs)
        return 0
    out = Path(argv[1])
    out.mkdir(parents=True, exist_ok=True)
    with open(out / "contfrac_examples.txt", "w", encoding="utf-8") as f:
        with contextlib.redirect_stdout(f):
            report(certs)
    with open(out / "contfrac_certificates.json", "w", encoding="utf-8") as f:
        json.dump({"records": certs}, f, indent=1, sort_keys=True)
        f.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
