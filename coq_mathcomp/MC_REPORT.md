<!--
SPDX-License-Identifier: MIT
-->

# RMA MathComp cross-check report

This is a second, independent formalization of the RMA statement list
(docs/STATEMENTS.md, read together with docs/STATEMENTS_ERRATA.md). It uses the
MathComp standard matrix library instead of the first checker's hand-rolled
matrices. The first checker's files (coq/) were read only for the inventory IDs.
None of their proofs or definitions were copied. The bridge file loads their two
base files unchanged.

Check level: A3 (external harness: an independent standard library).

## 1. Toolchain

- The Rocq Prover 9.1.1, compiled with OCaml 4.14.2.
- rocq-mathcomp-boot / -order / -algebra 2.5.0, rocq-stdlib 9.1.0.
- MathComp modules used: ssreflect (all_boot), order, algebra (ssralg, ssrnum, rat,
  matrix, mxalgebra for `\rank`, bigop).
- Scalars are `rat` everywhere. No reals, no limits, no completed infinity.
- Scalar identities use the Stdlib `ring`/`field` engine. It is registered on `rat`
  with a `field_theory` record that is proved from MathComp lemmas (RMA_MC_Tac.v).
  This adds no axiom.
- Build: `make assumptions COQC="opam exec --switch=<switch> -- coqc"`. The build
  copies coq/RMA_M00_Base.v and coq/RMA_M00_Rank.v unchanged into `_first/`,
  compiles them with this toolchain, then compiles 8 files.
- There is no `Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`
  or `Conjecture` anywhere in coq_mathcomp/*.v.
- `make assumptions` runs `Print Assumptions` on every `Theorem`. Result:
  **62/62 Closed under the global context** (ASSUMPTIONS.txt). MathComp added no
  axiom.

## 2. Model (declared choices)

| construct | choice | class |
|---|---|---|
| Mat(r,c), Vec(d) | `'M[rat]_(r,c)`, `'cV[rat]_d` | translation of D01 |
| matrix equality | Leibniz equality of MathComp matrices; `rat` is a canonical reduced representation, so this is rational equality | translation of D01 |
| Tape | `seq rat`. D03 defines the Tape as ordered rational lists. Form lists are `seq 'M[rat]_d` | follows STATEMENTS |
| composition | `star p q = P (B *m A) (Hl ++ map (pull A) Kl)`; `fold` = `foldl star unit` | D05 |
| Sym(d) carrier | every operator input carries `wf p` (all forms symmetric, D04); every forms input carries `sym` | carrier kept |
| d >= 1 (D01) | stated as `(0 < d)%N` on every generic theorem, even where unused | carrier kept |
| C4 carrier n >= 1 | in `C4carrier` on every C4 theorem; the empty-word extension is the separate `mc_C4_1_empty` | carrier kept |
| D06 word | steps indexed 1..n by functions `As`, `Hs`; `Upre`, `Jf` as in D06 | D06 |
| scalar_step(k,lambda) | `P (sA k l) [:: sH k l]` from C9; STATEMENTS uses the name without a separate definition | declared choice, same as the first checker |
| C5.6 Statement C | separate theorem `mc_C5_6C`; "C = I_d" forces s = d | shape |
| C6.4 lifted width | s is written `(d * d.+1)./2` | D07/C6 |
| C10 contexts | a caller-declared type `Ctx`; `execute` is total recursion over the finite list | C10 carrier |
| C11.3 decoder | any Rocq function on the encoded pair | C11.3 |
| C12/C13 tables | `'I_N`, `'I_C`, `'I_R`, `'I_M` finite types; N, C, R >= 1 in `C12carrier` | C12 carrier |

## 3. Per-item table

| ID | mc theorem | class | Closed? |
|---|---|---|---|
| C1.1 | mc_C1_1 | EXACT | yes |
| C1.2 | mc_C1_2 | EXACT | yes |
| C1.3 | mc_C1_3 | EXACT | yes |
| C1.4 | mc_C1_4 | EXACT | yes |
| C1.5 | mc_C1_5 | EXACT | yes |
| C1.6 | mc_C1_6 | EXACT | yes |
| C2.1 | mc_C2_1 | EXACT | yes |
| C2.2 | mc_C2_2 | EXACT | yes |
| C2.3 | mc_C2_3 | EXACT | yes |
| C2.4 | mc_C2_4 | EXACT | yes |
| C2.5 | mc_C2_5 | EXACT | yes |
| C2.6 | mc_C2_6 | EXACT | yes |
| C3.1 | mc_C3_1 | EXACT | yes |
| C3.2 | mc_C3_2 | EXACT | yes |
| C3.3 | mc_C3_3 | EXACT | yes |
| C4.1 | mc_C4_1 (+ mc_C4_1_empty) | EXACT | yes |
| C4.2 | mc_C4_2 | EXACT | yes |
| C4.3 | mc_C4_3 | EXACT | yes |
| C4.4 | mc_C4_4 | EXACT | yes |
| C5.1 | mc_C5_1 | EXACT | yes |
| C5.2 | mc_C5_2 | EXACT (both conclusions, as in the errata) | yes |
| C5.3 | mc_C5_3 | EXACT | yes |
| C5.4 | mc_C5_4 | EXACT | yes |
| C5.5 | mc_C5_5 | EXACT | yes |
| C5.6 | mc_C5_6 (A, B) + mc_C5_6C (C) | EXACT | yes |
| C5.7 | mc_C5_7 | EXACT | yes |
| C6.1 | none | NOT-PORTED | - |
| C6.2 | none | NOT-PORTED | - |
| C6.3 | none | NOT-PORTED | - |
| C6.4 | mc_C6_4 | EXACT | yes |
| C6.4 aux | mc_C6_4_aux | EXACT (U*V = I_r -> r <= t, via MathComp `\rank`) | yes |
| C6.5 | none | NOT-PORTED (needs C6.3) | - |
| C7.1 | mc_C7_1 | EXACT | yes |
| C7.2 | none | NOT-PORTED | - |
| C7.3 | none | NOT-PORTED | - |
| C7.4 | none | NOT-PORTED | - |
| C7.5 | none | NOT-PORTED | - |
| C7.6 | none | NOT-PORTED | - |
| C9.1 | mc_C9_1 | EXACT | yes |
| C9.2 | mc_C9_2 | EXACT | yes |
| C9.3 | mc_C9_3 | EXACT | yes |
| C9.4 | mc_C9_4 | EXACT | yes |
| C9.5 | mc_C9_5 | EXACT | yes |
| C9.6 | mc_C9_6 (positivity + certificate) | EXACT | yes |
| C9.7 | mc_C9_7 | EXACT | yes |
| C10.1 | mc_C10_1 | EXACT | yes |
| C10.2 | mc_C10_2 | EXACT | yes |
| C10.3 | mc_C10_3 | EXACT | yes |
| C10.4 | mc_C10_4 | EXACT | yes |
| C11.1 | mc_C11_1 | EXACT | yes |
| C11.2 | mc_C11_2 | EXACT | yes |
| C11.3 | mc_C11_3 | EXACT | yes |
| C12.1 | mc_C12_1 | EXACT | yes |
| C12.2 | mc_C12_2 | EXACT | yes |
| C12.3 | mc_C12_3 | EXACT | yes |
| C13.1 | mc_C13_1 | EXACT | yes |
| C13.2 | mc_C13_2 | EXACT | yes |
| C13.3 | mc_C13_3 | EXACT | yes |

Totals over the 57 inventory groups:

| class | count |
|---|---|
| EXACT | 48 |
| STRENGTHENED-HYP | 0 |
| FALSE | 0 |
| ILL-POSED | 0 |
| NOT-PORTED | 9: C6.1, C6.2, C6.3, C6.5, C7.2, C7.3, C7.4, C7.5, C7.6 |

The C6.4 auxiliary rank bound is also ported (EXACT). The time box ran out before
the 9 NOT-PORTED items. Each needs either the lifted-coordinate machinery of C6
(index list J(d), `lift`, `row`) or the rotation prefix induction of C7. They
have no second-checker verdict, neither a pass nor a fail.

## 4. Bridge results (RMA_MC_Bridge.v)

The first checker's representation (`mat := nat -> nat -> Q`, Stdlib `Q`) is
translated by `Q2rat : Q -> rat` and `toM r c : mat -> 'M[rat]_(r,c)`. It is
translated back by `rat2Q` and `fromM`, with `Q2rat_rat2Q` and `toM_fromM`.

| operation | theorem | statement | Closed? |
|---|---|---|---|
| scalar +, *, -, 0, 1 | Q2rat_add, Q2rat_mul, Q2rat_opp, Q2rat_0, Q2rat_1 | ring morphism | yes |
| rational equality | Q2rat_eq | `Qeq x y <-> Q2rat x = Q2rat y` | yes |
| finite sum | bridge_sum | `sum n f` maps to `\sum_(i < n)` | yes |
| product | bridge_mmul | `toM (mmul c A B) = toM A *m toM B` | yes |
| matrix-vector | bridge_mv | `toV (mv c A z) = toM A *m toV z` | yes |
| identity | bridge_iden | `toM Iden = 1%:M` | yes |
| zero | bridge_zero | `toM Ozero = 0` | yes |
| addition | bridge_madd | `toM (madd A B) = toM A + toM B` | yes |
| scaling | bridge_mscale | `toM (mscale a A) = Q2rat a *: toM A` | yes |
| transpose | bridge_tr | `toM (tr A) = (toM A)^T` | yes |
| equality | bridge_meq | `meq r c A B <-> toM A = toM B` | yes |
| quadratic form | bridge_quad | `quad d H z` maps to `(z^T *m H *m z) 0 0` | yes |
| rank | bridge_rank | `rank_is m s W r <-> \rank (toM W) = r` | yes |

Verdict: **the hand-rolled base equals the MathComp standard on every operation
checked. No definition differs.** No commutation needed an extra hypothesis.
The first checker's factorization rank (`rank_is`) is exactly MathComp's
`\rank`. The first checker's base files compiled under Rocq 9.1.1 with only the
`From Coq` deprecation warning, so the bridge ran on their real definitions,
not on a restatement.

## 5. Disagreements with the first checker (coq/CHECK_REPORT.md)

1. **C4.3.** The first checker classed it STRENGTHENED-HYP because it added
   `n >= 1`. Here it is EXACT: `n >= 1` is the common C4 carrier ("Let n>=1"), and
   it is included in every C4 theorem. This matches the v0.3.1 custodian ruling
   in STATEMENTS_ERRATA.md.
2. **Carrier conditions.** The first checker dropped carrier conditions its
   proofs did not use, such as d >= 1 and Sym membership. Here they are kept on every
   theorem. This is a difference of statement shape, not a mathematical
   disagreement: the first checker's forms are at least as strong.
3. **No mathematical disagreement on the 48 ported items.** No item was found
   FALSE, ILL-POSED or in need of an extra hypothesis.
4. **Not cross-checked:** C6.1, C6.2, C6.3, C6.5, C7.2-C7.6 (section 3).
5. **Toolchain.** The first checker reports Coq 8.20.1 / OCaml 5.4.0. This check
   uses Rocq 9.1.1 / OCaml 4.14.2. `make -C coq` still builds 7 files and reports
   59/59 closed with the first checker's own toolchain after the SPDX header
   edits.

Side note: coq/CHECK_REPORT.md lists sha256 prefixes of coq/*.v. Those prefixes
are now stale, because the SPDX license line in each header changed from
LicenseRef-Research to MIT. No proof text changed.
