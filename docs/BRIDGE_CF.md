<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Bridge: finite continued fractions and J-fractions (rma 1.2.0)

Additive module `rma.contfrac`, independent checker
`checker/check_contfrac.py`, worked examples `examples/contfrac_examples.py`
with exact outputs in `examples/out/`. Base: commit 60af11d (the v1.1-dev
head). No statement, proof or earlier API changed: no frozen statement
changed (`docs/STATEMENTS.md` is unedited; `docs/STATEMENTS_ERRATA.md` gains
an appended row v7, a lineage note), and the existing `coq/*.v` files,
`coq_mathcomp/` and `lean/` are untouched. The
`coq/` directory gained new files only (`RMA_CF_Bracket.v`, `Assumptions_CF.v`,
`ASSUMPTIONS_CF.txt`, `mutants_cf/`) and new targets in its Makefile.

## 1. Tier and scope

Claim tier: **finite_diagnostic**, except the Coq statements of section 15
(Th_coqc, integer entries only). Every other sentence below is about a named
finite input (one moment record, one list of partial quotients, one rational
q, one depth K). Where a relation is shown it was checked on the stated
inputs, by property tests and by an independent checker, and nothing more is
claimed. Section 15 lists exactly which universal statements are compiled in
Coq; everything else here stays at the finite tier.

The arithmetic is exact `fractions.Fraction`. No decimal approximation, no
root, no numerical library is on the shipped path (runtime dependencies stay
empty). Every table reports a finite depth K together with exact differences
and denominator bit lengths.

## 2. Convention (stated once)

A finite continued fraction with `a = (a_0, ..., a_K)` and
`b = (b_1, ..., b_K)`:

    c_K = a_0 + b_1/(a_1 + b_2/(a_2 + ... + b_K/a_K))          [E1]

With M_k = [[a_k, b_k], [1, 0]] the numerators and denominators satisfy
`(p_k, p_{k-1}) = M_k (p_{k-1}, p_{k-2})` (the same for q), equivalently the
three-term relation `p_k = a_k p_{k-1} + b_k p_{k-2}` (index shift as in the
code: b is stored 0-based). Two routes are computed and must agree: the
matrix product, and nested evaluation from the inside out. The difference of
neighbouring convergents is computed by direct subtraction and, separately,
by `c_k - c_{k-1} = (-1)^{k+1} b_1...b_k / (q_k q_{k-1})`          [E2]

A moment record `m_0, ..., m_{N-1}` is turned into J-fraction data
`(mu0, alpha, beta)` by the Chebyshev/Stieltjes recurrence over Q          [E3]
and the series is read back as path weights of the rational tridiagonal
matrix T (diagonal alpha, superdiagonal 1, subdiagonal beta):
`m_j = mu0 (T^j)_{00}`          [E4]. The Hankel determinants of the record are
compared with `H_n = mu0^n prod_{i<n} beta_i^{n-i}`          [E5]. The monic
polynomials follow `P_{k+1} = (x - alpha_k) P_k - beta_k P_{k-1}`          [E6]
and, by a second route, the Hankel-determinant formula          [E7]. The
Rogers-Ramanujan finite part is `F_K(q) = 1/(1 + q/(1 + q^2/(... + q^K/1)))`
at a rational q          [E8].

**Naming map (Coq against this document).** In `coq/RMA_CF_Bracket.v` the
names `a` and `b` are the other way round: Coq `a_k` (partial numerators) is
the `b_k` of this section and of `rma.contfrac`; Coq `b_k` (partial
denominators, `b 0` the leading term) is the `a_k` here. The Coq product
`prod a_k` is therefore `b_1 ... b_K` in this document. The Coq companion step
`[[b_k, 1], [a_k, 0]]` and the step `[[a_k, b_k], [1, 0]]` above give the same
convergents.

**Every equation E1 to E8 is NOT YET IN TOLEDO / PROPOSAL.** None is cited as a
Toledo theorem. The parent used for the companion step `[[a, b], [1, 0]]` is
RMA C1, ordered composition (this repository, `docs/STATEMENTS.md`); the
angle section also uses RMA C7.1. RMA C9 is not used as a parent: its C9.1
cites a code that is retired. This module does not restate the parents and
defines no renamed twin of them.

## 3. Toledo lookup log

Lookup run on origin/main (1352 canonical entries, registry proposals, and a
text search that included the Coq sources), re-run for this release. Terms:
continued fraction, convergent, J-fraction, Stieltjes, Chebyshev algorithm,
Hankel, orthogonal polynomial, Rogers-Ramanujan, arctan, arccos, sign-change
count.

| Term | Live Toledo hit | Use here |
|---|---|---|
| continued fraction | EQ-015/P.23.v1, a quasi-normal-mode continued-fraction entry | statement read; **not** a parent. EQ-015/P.* is never cited as a parent |
| convergent, J-fraction, Stieltjes, Chebyshev algorithm, Hankel, orthogonal polynomial, Rogers-Ramanujan | none | NOT YET IN TOLEDO / PROPOSAL |
| arctan, arccos, sign-change rotation count | none | NOT YET IN TOLEDO / PROPOSAL |
| rotation of order 1, 2, 3, 4, 6 | q_formal/M.11.v1 | comparator only, never a parent |
| geometric tail of a series | R/M.14.v1 | parent of every tail bound (section 11) |
| retained-damping ledger of RMA C9 | MQ08-stepper/M.02.v1 (Toledo proposal, not canonical) | the C9 ledger is an occurrence of this proposal code, no new code |

Keyword hits were not treated as matches; each statement was read before it
was cited or set aside.

### Toledo lineage (PROPOSAL)

Draft codes for the new objects (draft, not reserved: no proposal file holds
them yet). **Every row is NOT YET IN TOLEDO / PROPOSAL**; no row is a
registered theorem and none is cited as one.

| Draft code | Object | Parents | Tier | Coq file |
|---|---|---|---|---|
| R/M.38 | continued-fraction readout = ordered product of companion steps, with the determinant identity | RMA C1 | Th_coqc (T1, integer entries) | `coq/RMA_CF_Bracket.v` |
| R/M.39 | bracketing of every deeper convergent by two adjacent ones | R/M.38 | Th_coqc (T1, integer entries) | `coq/RMA_CF_Bracket.v` |
| R/M.40 | Hankel determinants and J-fraction, `mu0^n prod beta` | RMA C1 | finite_diagnostic | none |
| R/M.41 | rational bracket of a named constant by two routes | R/M.39, R/M.14.v1 | finite_diagnostic | none |
| q_formal/M.33 | n-tick rotation in turns | EQ-001/P.11.v1; comparator q_formal/M.11.v1 | finite_diagnostic | none |
| R/M.42 | angle per tick from the sign-change count | R/M.41 | finite_diagnostic | none |

Two further objects are **occurrences of existing codes**, not new objects:

* the retained-damping ledger of RMA C9 is an occurrence of
  MQ08-stepper/M.02.v1, which is a Toledo proposal (not canonical);
* the Catalan fast-series tail is an occurrence of R/M.14.v1 with rho = 1/3.

Three ratio lemmas behind the tail bounds are NEW DERIVATION / PROPOSAL (none
is a Toledo theorem):

* Catalan: the term ratio `t_{n+1}/t_n < 1/4` (and the closed form of the
  tail ratio);
* zeta2: the term ratio `k^2/(4k^2+6k+2) < 1/4`;
* e: the shifted-tail ratio `t'(j+1)/t'(j) <= 1/(K+2)` of `t'(j) = 1/(K+1+j)!`.

The arctan J-fraction in t^2 (angle section) has no row of its own; it is
subsumed in R/M.42.

Also read and set aside, not used: R/M.22.v1 (vacuous at x = 1); a companion-product
proposal (the constant-coefficient case, whose lineage carries a retired code);
the terms pi, e and rotation number (no relevant hit).
Registry state: origin/main as of 2026-12-03.

Gate lines. Genesis (core text): the bracket and readout objects
instantiate A.4 (the Exact Domain Gate: commuting-square admissibility of a
domain quotient, q∘F = F♯∘q; equal q-images give equal readouts); PositivityHold/HOLD instantiates A.13 Gate 2
(Three-Valued Admissibility); the angle object follows the complexification
gate EQ-001/P.11.v1. IDM:
the objects live in the finite discrete setting of sections 3 and 4.4 of the
information-discrete-math text, with no continuum process used as a reference.

## 4. Declared choices

| Construct | Declared as | Effect |
|---|---|---|
| Matrix `[[a_k, b_k], [1, 0]]`, b stored 0-based | convention | convergents change if flipped |
| Depth K, last beta set to zero | truncation, a choice | continuation values change |
| Rational tridiagonal T, no roots of beta | refuses the symmetric form | a root would leave Q |
| Negative beta | allowed over Q | returned as is |
| Zero Hankel determinant | stops with a termination record (level, witness) | the algorithm never divides by it |
| Roots of x^2-4x+2 | carried as the factor, never evaluated | none |
| Prefactor q^(1/5) of the Rogers-Ramanujan quotient | HOLD record, value `None` | none |
| Truncated H(q)/G(q) series | comparator, exact, degree 60 | never decides a result |
| Published J-fractions | comparator, read at the cited page or theorem (section 7) | never decides a result |

## 5. Worked bridge: a moment record

Input `1, 1, 2, 5, 14, 42, 132, 428` (N = 8). Output, exact
(`examples/out/contfrac_examples.txt`):

    alpha: ('1', '2', '2', '1')  beta: ('1', '1', '1')
    mu0: 1  Hankel H_1..H_4: ('1', '1', '1', '1')
    moments reproduced: all

* The record fixes alpha_0..alpha_3 and beta_1..beta_3 only.
* P_4 = x^4 - 6x^3 + 10x^2 - 4x, coefficients (0, -4, 10, -6, 1) low degree
  first, by the three-term recurrence and by the Hankel-determinant formula;
  both equal the product x(x-2)(x^2-4x+2) by exact polynomial
  multiplication. The factor x^2-4x+2 is kept as a factor.
* The terms 1416 and 4744 appear **only under the declared truncation
  beta_4 = 0 (alpha padded with 0)**: m_8 = 1416 + beta_4. They are values of
  the truncated J-fraction. The record does not fix them.
* The record agrees with the Catalan numbers for m_0..m_6 and differs at m_7
  (428, not 429): alpha_3 = 1 here, 2 for Catalan. It is a different record
  and is not called Catalan.

## 6. Rogers-Ramanujan finite part

For rational q (here 1/2, 1/3, -1/5) and K = 1..30 the examples print the
exact finite part F_K(q) for K <= 4, the denominator bit length of F_K and the
bit length of the numerator of F_K - F_{K-1}. A zero denominator (q = -1) is
refused with a typed error. The prefactor q^(1/5) is a HOLD record with no
value.

Formal q-series comparison against truncated H(q)/G(q) (degree 60): for
K = 1..9 the first power where the two series differ is `(K+1)(K+2)/2`
(3, 6, 10, 15, 21, 28, 36, 45, 55), measured on these nine K. Nothing is
claimed for other K or beyond degree 60.

## 7. Literature cross-check: read sources

The J-fraction forms below were read at the cited page or theorem
(Flajolet, "Combinatorial aspects of continued fractions", Discrete Math.
32 (1980) 125-161). They are comparators and decide nothing. The Catalan form
is **derived**, not quoted: the J-fraction of the Catalan moments is the even
contraction of the S-fraction given by the same paper.

| Sequence | J-fraction form | Source |
|---|---|---|
| Catalan | alpha_0 = 1, alpha_k = 2 (k >= 1), beta_k = 1 | derived (even contraction of the S-fraction, Flajolet 1980 Prop. 5); OEIS A000108 |
| Motzkin | alpha_k = 1, beta_k = 1 | Flajolet 1980 Prop. 5, p. 135; OEIS A001006 |
| Bell | alpha_k = k+1, beta_k = k | Flajolet 1980 Thm. 2(ia), p. 140; OEIS A000110 |
| n! | alpha_k = 2k+1, beta_k = k^2 | Flajolet 1980 Thm. 3B, p. 145; OEIS A000142 |

Measured here from N = 16 moments each (8 alpha levels, 7 beta levels): our
exact output equals the cited form on every computed level (the first eight
moments also match by a second route), and the Hankel
determinants H_1..H_6 are: Catalan and Motzkin 1,1,1,1,1,1; Bell
1,1,2,12,288,34560; n! 1,1,4,144,82944,1194393600. Convention note: the
J-fraction of the moments C_0, C_1, ... has alpha_0 = 1; the S-fraction
(beta alone) is a different contraction. The sequence values are short
integer lists computed by the example script; OEIS is cited as the source of
the identification, no table is copied.

## 8. The independent checker and forgery tests

`checker/check_contfrac.py` imports nothing from `rma`. From the input record
(a, b or the moments) it recomputes: backward evaluation, the three-term
numerators and denominators, direct differences and the determinant relation;
Hankel determinants by Gauss over Q, alpha and beta from determinant ratios
(a different route from the Chebyshev recurrence), the relation E5, and the
series by path weights. Lengths are checked before any comparison, so a
truncated vector is rejected, and stored fields are never trusted.

`tests/test_check_contfrac.py` carries 46 mutants (alpha, beta, signs, swaps,
dropped or added levels, wrong mu0, a changed moment, a changed series, float
and string entries, truncated lists, edited Hankel values, an edited
convergent numerator, a changed K, 1416 relabelled as part of the record,
a relabelled continuation and more). Every mutant is rejected; the test
asserts the score equals the number of mutants.

## 9. Reproduce

    make -C <clone> cf          # examples, certificate check, tests
    make -C <clone> all         # full tree

The example outputs in `examples/out/` are byte-compared by the test suite.

## 10. What is not claimed

Nothing about any record other than those named. The module does not decide
whether a sequence is a moment sequence of some measure. The truncated series
H and G are comparators to a finite degree only. The literature forms in
section 7 are comparators and decide nothing.

Sections 11 to 14 add the constants catalog, the angle per tick and a finite
algebraic reconstruction of a Rogers-Ramanujan special value (same tier, same
rules). Every equation in them is **NOT YET IN TOLEDO / PROPOSAL**.

## 11. Constants: rational brackets (`rma.constants`)

One exact API: `bounds(name, K, route=1) -> (lo, hi, width, K, route)`, with
`lo`, `hi`, `width` exact `Fraction`. Names: pi, e, ln2, zeta3, catalan,
zeta2, sqrt2, phi. `route` 1 and 2 are two routes per constant; the
independence and shared pieces are listed below the route table (zeta3 is
the same series twice; Machin pi is shared by two constants).
`route="legacy"` is the slow continued-fraction row that the fast form of
catalan and zeta2 replaced.

**K convention (stated once).** A continued-fraction record is
`(a_0..a_K, b_1..b_K)` as in section 2; K counts the partial numerators and the
bracket is `[c_{K-1}, c_K]` sorted. For pi the leading numerator 4 counts, so
pi at K = 12 is 4/(c'_10, c'_11) of 4/pi = 1 + 1^2/(3 + 2^2/(5 + ...)) with 11
partial numerators in the fraction itself. For a series route K is the number
of terms; the tail bound is exact and rational. e at K = 12 is
`[25946/9545, 23225/8544]` (c_11, c_12) with width exactly `1/81552480`; pi at
K = 12 is `[1013549056/322622685, 54743776/17425485]`; both reproduce the reference
pairs of an independent exact computation of the convergents, 0 mismatches.

**Hypothesis guard.** A bracket is made only when every `a_k > 0` and
`b_k > 0` for `k >= 1`. Otherwise `PositivityHold` names the failed entry
and no bracket exists (refused, never silent).

Routes. Identities are **RELAYED** class-A comparator links to the
conventional constant (never a Toledo result); the citation of each route is
in `IDENTITY_SOURCES` and in the table. Equation numbers marked DLMF were read
in the online DLMF. Every series tail bound is an occurrence of R/M.14.v1
(geometric majorant tail) with the stated rho; for e the tail is the shifted
series t'(j) = 1/(K+1+j)! with rho = 1/(K+2), giving at most 1/(K! K).

| constant | route 1 | route 2 | citation |
|---|---|---|---|
| pi | `cf-arctan1`: 4/pi = 1 + 1^2/(3 + 2^2/(5 + ...)), the arctan continued fraction at z = 1, K as above | `machin`: alternating-series bounds for arctan(1/5), arctan(1/239) (arctan(1) is not used) | DLMF 4.25.4 at z = 1; Machin 1706 |
| e | regular continued fraction | sum 1/k!, tail at most 1/(K! K) (R/M.14.v1, rho = 1/(K+2)) | Euler, *De fractionibus continuis dissertatio* (E71, written 1737, published 1744; relayed, its page does not show the expansion); partial quotients 2,1,2,1,1,4,1,1,6,... as OEIS A003417; Taylor series of exp |
| ln2 | continued fraction for ln(1+z) at z = 1 | sum 1/(k 2^k), tail at most 2^-K/(K+1) (R/M.14.v1, rho = 1/2) | DLMF 4.9.1 at z = 1 (route 1); DLMF 4.6.1 at z = -1/2 (route 2) |
| zeta3 | Apery partial sums written as a continued fraction | Apery alternating sum with its alternating tail | DLMF 25.6.9 |
| catalan | fast series (pi/8) ln(2+sqrt3) + (3/8) sum 1/((2n+1)^2 C(2n,n)); rational tail (3/2) t_K (R/M.14.v1, rho = 1/3); pi by Machin; ln(2+sqrt3) by its atanh series (R/M.14.v1, rho = 1/3) and an integer square-root bracket | alternating sum of (-1)^k/(2k+1)^2 with 2K+1 terms, its own partial-sum loop | classical series attributed to Ramanujan (Berndt, *Ramanujan's Notebooks* Part I, 1985, p. 289; relayed via a secondary source), identity checked here against a comparator only; the definition series for route 2 |
| zeta2 | 3 sum 1/(k^2 C(2k,k)), rational tail 4 t_{K+1} (R/M.14.v1, rho = 1/4) | pi^2/6 with the Machin pi bracket | DLMF 25.6.8; DLMF 25.6.1 |
| sqrt2 | continued fraction [1; 2, 2, ...] | dyadic integer-root bracket with the exact check lo^2 < 2 < hi^2 | classical (Pell); exact check |
| phi | continued fraction [1; 1, 1, ...] | dyadic bracket of (1 + root 5)/2 with the exact check lo^2 - lo - 1 < 0 < hi^2 - hi - 1 | classical (Fibonacci); exact check |

**Two routes per constant; independence stated, not hidden.**

* zeta3: the continued-fraction convergents equal the Apery partial sums at
  every one of 20 levels measured, so both routes evaluate the **same
  series** (the same series twice). The two routes are not independent, and
  the intersection of the two brackets is not a cross-check of the series.
* zeta2 route 2 and catalan route 1 both use the Machin bracket of pi. For
  those two constants the pi continued fraction (route 1 of pi) is not
  exercised; the Catalan alternating route (route 2) and the zeta2 central
  binomial route (route 1) do not use pi.
* The two Catalan routes have separate code: route 2 is its own
  partial-sum loop and shares no helper with route 1.

The two slow rows (catalan 7.06e-5 and zeta2 5.55e-4 at K = 60) were Euler
transforms of slowly summing series; the fast forms give 1.32e-31 and
2.80e-39 at K = 60. A test checks that the fast and slow brackets intersect at
K in 1, 5, 12, 30, 60.

| constant | route1 | route2 | K | width | status |
|---|---|---|---|---|---|
| pi | cf-arctan1 | machin | 60 | 4.13e-45 / 3.51e-86 | finite_diagnostic; deeper convergents Th_coqc (integer entries) |
| e | cf-euler | series 1/k! | 60 | 1.44e-62 / 2.00e-84 | finite_diagnostic; deeper convergents Th_coqc (integer entries) |
| ln2 | cf-euler | series 1/(k 2^k) | 60 | 8.68e-46 / 1.42e-20 | finite_diagnostic; deeper convergents Th_coqc (integer entries) |
| zeta3 | cf-apery-transformed | apery alternating | 60 | 1.19e-40 / 2.87e-41 | finite_diagnostic (rational entries, not in Coq) |
| catalan | series-fast | alternating | 60 | 1.32e-31 / 1.72e-5 | finite_diagnostic (series routes, not in Coq) |
| zeta2 | series-central-binomial | machin pi^2/6 | 60 | 2.80e-39 / 3.68e-86 | finite_diagnostic (series routes, not in Coq) |
| sqrt2 | cf-pell | quadratic dyadic | 60 | 3.86e-46 / 7.52e-37 | finite_diagnostic; deeper convergents Th_coqc (integer entries) |
| phi | cf-fibonacci | quadratic dyadic | 60 | 2.57e-25 / 3.76e-37 | finite_diagnostic; deeper convergents Th_coqc (integer entries) |

The width column is route 1 / route 2 (exact values at K = 12, 30, 60 are in
`examples/out/constants.json`). Every pair of routes intersects at K = 12, 30,
60 (and at K = 1, 2, 7, 25 in the tests). What is allowed to be said today: a
rational bracket of the record at depth K, with its exact width. For the
rows marked "deeper convergents Th_coqc", Coq `cf_bracket` proves for all
integer entries with positive partial numerators and denominators that every
deeper convergent lies between c_{K-1} and c_K (section 15); that is a
statement about the record, not about the constant. The rows with rational
entries (zeta3, the catalan and zeta2 legacy rows) and the series routes are
outside the Coq theorem and stay finite_diagnostic at the shipped K. The
constant itself lies in the bracket only through the borrowed class-A identity.

**Comparator (class A, never sets PASS).** mpmath at 10 times the digits the
width needs lies inside every bracket (8 constants x K in 12, 30, 60 x both
routes, plus the slow rows). A float comparator cannot judge a width below
about 1e-15: at width 1e-24 the float value falls outside the exact bracket;
the verdict there is "comparator too coarse", not PASS or FAIL.

**Determinant relation (A4).** For the 8 continued-fraction rows (six
primary, two slow) and every K <= 60: `p_K q_{K-1} - p_{K-1} q_K =
(-1)^(K+1) b_1...b_K`, 480 checks, 0 mismatches; also 1,000 random positive
fractions of depth 1 to 40, 0 mismatches, and each stored record is re-checked
by the independent checker.

**Checker.** `checker/check_constants.py` imports nothing from `rma` and no
numerical library. It regenerates every family and series from (name, route,
K) with its own code and re-evaluates it; `tests/test_check_constants.py`
carries 35 forgery mutants, all rejected (lo, hi, width, K, route, name,
label, bits, a, b, floats, decimal strings, truncated lists, lost RELAYED).

## 12. Angle per tick (`rma.rotation`)

Parent: RMA C7.1 (this repository); draft codes q_formal/M.33 and R/M.42
(section 3). **NOT YET IN TOLEDO / PROPOSAL.** Exact
integer matrices: `R3 = [[0,-1],[1,-1]]` has `R3^3 = I` (order 3); the cyclic
shift `P_n` has `P_n^n = I`. Characteristic polynomials of `P + P^T`, exact:
n = 5: (t-2)(t^2+t-1)^2; n = 7: (t-2)(t^3+t^2-2t-1)^2; n = 8:
t^2 (t-2)(t+2)(t^2-2)^2. Angles are stored in turns, `k/n` as an exact
`Fraction`; radians appear only as an interval through the pi bracket of
section 11.

For `c = cos(theta)`, `|c| < 1`, the two routes give `theta/(2 pi)` in cycles
per tick as brackets:

* counting route (no pi, no arccos): the integer recurrence
  `v_{n+1} = 2p v_n - q^2 v_{n-1}`, `v_0 = 1`, `v_1 = 2p` for `c = p/q`; its
  sign-change count s over n = 0..N gives `[s/(2(N+1)), (s+1)/(2(N+1))]`, width
  `1/(2(N+1))`;
* analytic route: `t^2 = (1-c)/(1+c)` and the arctan fraction
  `1/(1 + t^2/(3 + 4t^2/(5 + 9t^2/(7 + ...))))` in `t^2` only, with the pi
  bracket; endpoints are rational (integer square-root bracket for the last
  root).

Exact cases: c = 0, 1/2, -1/2, 1, -1 give 1/4, 1/6, 1/3, 0, 1/2 turns
(the exact angles are a hard-coded table of these five values; q_formal/M.11.v1
is cited as a comparator only, never as a parent). `|c| > 1` is a typed HOLD (real roots, no angle). The damped form
`x^2 - a_1 x - a_2`, `a_2 < 0`, uses `cos 2 theta = a_1^2/(2(-a_2)) - 1` with
a declared half-angle step (theta in [0, pi/2] when `a_1 >= 0`, else its
supplement); real roots are a HOLD. Measured: 552 rational c with `|c| < 1`
(denominators up to 30, negative c included): 0 mismatches, the analytic
bracket lies inside the counting bracket (N = 200, K = 40) and both contain
the class-A comparator value. The symbols above are a finite diagnostic; the
classical links (U_n(c) = sin((n+1) theta)/sin theta, tan^2(theta/2), Gauss's
arctan fraction, Niven) are class-A comparator references and RELAYED.

**Checker for angle records.** `rma.rotation.angle_certificate(c)` emits one
record per c (both brackets and their intersection, exact strings);
`checker/check_angles.py` imports nothing from `rma` and recomputes the
counting route by the integer recurrence and the analytic route with its own
arctan fraction and pi bracket, never trusting the stored values.
`examples/out/angles.json` (9 records) is accepted, and
`tests/test_check_angles.py` carries 26 forgery mutants (bracket ends,
width, intersection, c, N, K, label, kind, floats, decimal strings, missing
or extra keys, exact-case edits), all rejected. The damped form has no
checker record and is a finite diagnostic only.

## 13. Finite algebraic reconstruction of a Rogers-Ramanujan special value (`rma.rrvalue`)

The factorisations below are declared in the module and compared with the
exact characteristic polynomials; the module recomputes everything with
exact integers and fractions. Path-graph Laplacian `L_n`,
records `T_k = e_1^T L^k e_1`: n = 4 gives 1, 1, 2, 5, 14, 42, 132, 428, 1416,
4744 and charpoly `t (t-2)(t^2-4t+2)`; n = 5 gives ..., 429, 1430, 4861 and
`t (t^2-5t+5)(t^2-3t+1)`; n = 10 gives ..., 429, 1430, 4862 and
`t (t-2)(t^2-5t+5)(t^2-3t+1)(t^4-8t^3+19t^2-12t+1)`; each product equals the
exact charpoly. (The values 1416 and 4744 here are records of the 4-vertex
matrix, not a continuation of the section 5 record. The 4-vertex matrix is
the same tridiagonal as the truncated J-matrix of section 5, which is why
the numbers recur; they are not an independent confirmation of it.)

`r = sqrt((5+sqrt5)/2) - phi` is a root of `x^4 + 2x^3 - 6x^2 - 2x + 1`: the
elimination `(1-x^2)^2 - 2x(1-x^2) - 4x^2` equals the quartic as polynomials
(checked exactly). An exact Sturm count shows that the quartic has exactly one
root in `(9/32, 2/7]`, with a sign change at the ends, and bisection refines it
(40 steps, width `1/(224 * 2^40)`). The comparator value (mpmath, class A)
lies in it.

This is a
**representation using Ramanujan's known closed form, not a derivation.** The Rogers-Ramanujan value at e^{-2 pi} enters as an input from
its known closed form. pi and e are never eigenvalues of a finite rational
matrix; they are reached only through the brackets of section 11.

## 14. Toledo and what stays RELAYED

Toledo lookup: see section 3 (no object for continued fraction, convergent,
J-fraction, arccos, a pi construction or a sign-change rotation count). The
parents are RMA C1 and RMA C7.1, with R/M.14.v1 for tail bounds, and
q_formal/M.11.v1 as a comparator. Every equation of sections 11 to 13 is
therefore NOT YET IN TOLEDO / PROPOSAL; the draft codes are in the lineage
table of section 3.

RELAYED (class-A links, never our results): each route-to-constant identity
in `IDENTITY_SOURCES` (DLMF 4.25.4, Euler 1737, Machin, DLMF 25.6.x, the
Ramanujan-type series for catalan), and the classical facts used in section
12. What is MEASURED here: exact widths, intersections, 480 determinant
checks, the comparator containment, the Sturm count. The `sqrt` hits in
`constants.py` and `rotation.py` are names (`sqrt2`) and exact integer
square-root brackets; no floating root is used.

## 15. Coq status

Status: **NEW DERIVATION / PROPOSAL. NOT YET IN TOLEDO.** Parent: RMA C1
(ordered composition); draft codes R/M.38 and R/M.39 (section 3). Files:
`coq/RMA_CF_Bracket.v` (proofs), `coq/Assumptions_CF.v` (gate),
`coq/ASSUMPTIONS_CF.txt` (its output), `coq/mutants_cf/` (14 mutants).
Built with Coq 8.20.1, standard library only. `make coq` compiles them and
prints the assumptions (28 of 28 "Closed under the global context");
`make coq-cf` also runs `coqchk`; `make mutants-cf` shows 14/14 killed.
Sections 1 to 14 stay at the finite tier; this section states what Coq adds.

Naming: Coq `a_k` / `b_k` are this document's `b_k` / `a_k` (section 2, naming
map). Entries are integers (Z) in Coq.

Tier **Th_coqc** (T1 = proved for all inputs satisfying the stated hypothesis;
T2 = finite `vm_compute` check on named inputs):

| Theorem | Statement | Tier |
|---|---|---|
| `cf_recurrence` | P, Q recurrence and first terms | T1 |
| `cf_product_matrix` | ordered product of companion steps = [[P_K,P_{K-1}],[Q_K,Q_{K-1}]] | T1 |
| `cf_product_det`, `detprod_closed` | determinant of the product | T1 |
| `cf_det_identity` | P_K Q_{K-1} - P_{K-1} Q_K = (-1)^{K+1} prod a_k (Coq a_k = docs b_k) | T1 |
| `cf_Q_pos`, `cf_det_abs` | positivity of Q_K and the size of the determinant | T1 |
| `cf_even_increasing`, `cf_odd_decreasing`, `cf_even_below_odd` | alternation of convergents | T1 |
| `cf_bracket`, `cf_bracket_prev` | interval spanned by C_K, C_{K+1} contains every deeper convergent | T1 (universal) |
| `cf_conv_diff`, `cf_width` | exact difference and width of adjacent convergents | T1 |
| `e_pos`, `pi_pos` | the named sequences satisfy the positivity hypothesis | T1 |
| `e_C11`, `e_C12`, `e_order`, `e_width_exact`, `e_finite_check` | endpoint values for e family | T2 |
| `pi_C11`, `pi_C12`, `pi_order`, `pi_width_exact`, `pi_finite_check` | endpoint values for 4/pi family | T2 |
| `e_bracket_all`, `pi_bracket_all` | for all M >= 11 the convergent lies between C_12 and C_11 | T1 (via `cf_bracket`) |

**Claimed (Th_coqc).** For every integer record with positive partial
numerators and denominators (`pos_cf`), every deeper convergent C_M, M >= K,
lies in the closed interval spanned by C_K and C_{K+1} (`cf_bracket`, and
`cf_bracket_prev` in the (K-1, K) form). This covers every deeper convergent
of every such record, and in particular all deeper convergents of the e and
4/pi families (`e_bracket_all`, `pi_bracket_all`) and of the other
integer-entry rows of section 11.

**Not claimed.** Nothing about e or pi themselves as real numbers: the
development has no reals, no passage to infinity and no infinite continued
fraction. That the real e or pi lies in the bracket needs the borrowed
class-A identity (Euler 1737; DLMF 4.25.4), which stays RELAYED here. The
theorem is for integer entries; the rational-entry rows (zeta3, the
catalan and zeta2 legacy rows) and the series routes are not covered. The
statement text is not yet registered in Toledo.
