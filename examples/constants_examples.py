# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Rational brackets of eight constants, angle per tick, a Rogers-Ramanujan value (v1.2).

Usage: python examples/constants_examples.py [OUTDIR]  (OUTDIR = examples/out)
Writes constants_examples.txt, constants.json (checked by
checker/check_constants.py) and angles.json (checked by
checker/check_angles.py). All numbers are exact `Fraction`; "sci" prints an
exact value as 3 significant digits by integer arithmetic. Every equation is
NOT YET IN TOLEDO / PROPOSAL. Identities that tie a route to a named constant
are RELAYED comparator links (src/rma/constants.py IDENTITY_SOURCES).
"""

import contextlib
import json
import sys
from fractions import Fraction
from pathlib import Path

from rma import constants as C
from rma import rotation, rrvalue

KS = (12, 30, 60)
ANGLE_C = (Fraction(3, 5), Fraction(1, 3), Fraction(-2, 7), Fraction(5, 13),
           Fraction(0), Fraction(1, 2), Fraction(-1, 2), Fraction(1), Fraction(-1))
LEGACY = ("catalan", "zeta2")
K_CONVENTION = (
    "K = number of partial numerators b_1..b_K of the record (a_0..a_K, b_1..b_K); "
    "bracket = [c_{K-1}, c_K] sorted. For pi the leading numerator 4 counts. "
    "For a series route K = number of terms (see docs/BRIDGE_CF.md section 11)."
)


def sci(x):
    x = Fraction(x)
    if x == 0:
        return "0"
    e = len(str(x.numerator)) - len(str(x.denominator))
    if x < Fraction(10) ** e:
        e -= 1
    m = x / Fraction(10) ** e
    d = int(m * 100 // 1)
    return f"{d // 100}.{d % 100:02d}e{e}"


def det_mismatches(max_k=60):
    """Count failures of p_K q_{K-1} - p_{K-1} q_K = (-1)^(K+1) b_1..b_K."""
    bad = total = 0
    for name, legacy in [(n, False) for n in C.NAMES if n not in LEGACY] + [
        (n, True) for n in LEGACY
    ]:
        a, b = C.cf_family(name, max_k, legacy)
        p, q, prod = [a[0], a[1] * a[0] + b[0]], [Fraction(1), a[1]], b[0]
        for k in range(1, max_k + 1):
            if k >= 2:
                p.append(a[k] * p[-1] + b[k - 1] * p[-2])
                q.append(a[k] * q[-1] + b[k - 1] * q[-2])
                prod *= b[k - 1]
            total += 1
            want = prod if k % 2 else -prod
            bad += p[k] * q[k - 1] - p[k - 1] * q[k] != want
    return bad, total


def build_records():
    recs = []
    for name in C.NAMES:
        for K in KS:
            for route in (1, 2):
                recs.append(C.certificate(name, K, route))
            if name in LEGACY:
                recs.append(C.certificate(name, K, "legacy"))
    return recs


def build_angle_records():
    return [rotation.angle_certificate(c) for c in ANGLE_C]


def report(mism):
    print("== Rational constant brackets (finite_diagnostic) ==")
    print("K convention:", K_CONVENTION)
    e, pi = C.bounds("e", C.REF_K), C.bounds("pi", C.REF_K)
    print(f"A1 e  K=12: [{e.lo}, {e.hi}] width {e.width}; equals the reference pair:",
          (e.lo, e.hi) == C.REF_E)
    print(f"A1 pi K=12: [{pi.lo}, {pi.hi}] width {sci(pi.width)}; equals the reference"
          " pair:", (pi.lo, pi.hi) == C.REF_PI)
    print("\nconstant  K   route1 width   route2 width   routes intersect  route ids")
    for name in C.NAMES:
        for K in KS:
            r1, r2, _ = C.both_routes(name, K)
            print(f"{name:8s} {K:3d}  {sci(r1.width):>12s}  {sci(r2.width):>12s}"
                  f"        True        {r1.route} | {r2.route}")
    print("\nSlow legacy rows (kept for the agreement test):")
    for name in LEGACY:
        for K in KS:
            lg = C.bounds(name, K, "legacy")
            fast = C.bounds(name, K, 1)
            meet = C.intersection(lg, fast) is not None
            print(f"{name:8s} {K:3d}  legacy width {sci(lg.width):>10s}  "
                  f"fast width {sci(fast.width):>10s}  intersect {meet}")
    bad, total = mism
    print(f"\nA4 determinant relation, 8 continued-fraction rows x K=1..60: {total} checks, "
          f"{bad} mismatches.")
    print("Identities linking each route to its named constant are RELAYED; "
          "the checker and the comparator only read the brackets.")


def report_rotation():
    print("\n== Angle per tick (finite_diagnostic; NOT YET IN TOLEDO / PROPOSAL) ==")
    print("R3 =", rotation.R3, " order:", rotation.order(rotation.R3),
          " R3^3 =", rotation.mat_pow(rotation.R3, 3))
    for n in (5, 7, 8):
        p = rotation.cyclic_shift(n)
        cp = rotation.charpoly(rotation.symmetric_part(p))
        print(f"P_{n}^{n} = I: {rotation.mat_pow(p, n) == rotation.identity(n)};"
              f" charpoly of P+P^T (low degree first): {tuple(map(str, cp))}")
    print("angle stored in turns k/n; radians only as an interval via the pi bracket:")
    lo, hi = rotation.radians_interval(rotation.turns(1, 5), 30)
    print(f"  1/5 turn = [{sci(lo)}, {sci(hi)}] rad (width {sci(hi - lo)})")
    print("theta/(2 pi) from c = cos(theta): counting route (N=200) and analytic route"
          " (arctan J-fraction, K=30):")
    for c in (Fraction(3, 5), Fraction(1, 3), Fraction(-2, 7), Fraction(5, 13),
              Fraction(0), Fraction(1, 2), Fraction(-1, 2)):
        d = rotation.angle_per_tick(c)
        r1, r2 = d["counting"], d["analytic"]
        print(f"  c={str(c):6s} counting [{r1.lo}, {r1.hi}]  analytic width "
              f"{sci(r2.width)}  analytic inside counting: {d['analytic_inside_counting']}")
    print("damped x^2 - (7/5)x + 49/50: cos 2theta =",
          rotation.damped_cos2theta(Fraction(7, 5), Fraction(-49, 50)),
          " theta/(2 pi) =", rotation.damped_angle_turns(
              Fraction(7, 5), Fraction(-49, 50)).lo)
    try:
        rotation.angle_per_tick(Fraction(3, 2))
    except rotation.AngleHold as err:
        print("  c = 3/2 refused (typed HOLD):", err.reason)


def report_rr():
    print("\n== Finite algebraic reconstruction of a Rogers-Ramanujan special value"
          " (finite_diagnostic) ==")
    print("A representation using Ramanujan's known closed form, not a derivation.")
    for n in (4, 5, 10):
        r = rrvalue.seed_record(n)
        print(f"n={n}: T_0..T_9 = {r['T']}")
        print(f"  charpoly (low degree first) = {tuple(r['charpoly'])};"
              f" equals the declared factorisation: {r['factorisation_matches']}")
    s = rrvalue.isolate(40)
    print("quartic x^4+2x^3-6x^2-2x+1 =", tuple(map(str, rrvalue.QUARTIC)),
          "(low degree first); elimination identity:", s["identity"])
    print(f"roots in (9/32, 2/7] by exact Sturm count: {s['sturm_roots']}; "
          f"sign change at the ends: {s['sign_change']}")
    lo, hi = s["refined"]
    print(f"bisection, 40 steps: [{lo}, {hi}] width {s['width']}")


def main(argv):
    mism = det_mismatches()
    recs = build_records()
    doc = {
        "label": "finite_diagnostic",
        "K_convention": K_CONVENTION,
        "determinant_checks": mism[1],
        "determinant_mismatches": mism[0],
        "records": recs,
    }
    if len(argv) < 2:
        report(mism)
        report_rotation()
        report_rr()
        return 0
    out = Path(argv[1])
    out.mkdir(parents=True, exist_ok=True)
    with open(out / "constants_examples.txt", "w", encoding="utf-8") as f:
        with contextlib.redirect_stdout(f):
            report(mism)
            report_rotation()
            report_rr()
    with open(out / "constants.json", "w", encoding="utf-8") as f:
        json.dump(doc, f, indent=1, sort_keys=True)
        f.write("\n")
    with open(out / "angles.json", "w", encoding="utf-8") as f:
        json.dump({"label": "finite_diagnostic", "records": build_angle_records()},
                  f, indent=1, sort_keys=True)
        f.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
