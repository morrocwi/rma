# RMA formal check report

Checker: independent Coq formalization of the RMA statement list
(docs/STATEMENTS.md, sha256 prefix e10e6f247dd41b04, 3001 lines).
The maker proposed the statements. Every proof here was written by the checker;
no maker proof sketch was trusted. Author: Yaoharee Lahtee.
Checked: 2026-12-08 17:37 +07.

## 1. Toolchain

- The Coq Proof Assistant 8.20.1, compiled with OCaml 5.4.0.
- Standard library only: QArith, Qfield, Lia, Lists, Bool, Arith, Setoid, Morphisms.
- No Reals. All scalars are `Q`. Indices and dimensions are `nat`.
- `lia` is used for `nat` index arithmetic only. `lra` is not used.
- `vm_compute` decides closed rational computations: C2.6, C7.1 constants, C7.6, C8.6, C11.
  This relies on the kernel's virtual machine, which is part of Coq's trusted base.
- No classical logic, no functional extensionality, no `Axiom`, `Parameter`,
  module-level `Hypothesis`/`Variable`, `Admitted`, `admit`, `Conjecture` or `Abort`.
  A grep over all `.v` sources confirms this.
- Build: `make coq` (7 files, in dependency order). Output has **0 warnings and 0 errors**.
- `make assumptions` runs `Print Assumptions` on every `Theorem rma_c*`.
  **59/59 report "Closed under the global context"**. The output is in `ASSUMPTIONS.txt`.

Files (sha256 prefix, recomputed with sha256sum after the SPDX header changed to MIT; no proof text changed):

| file | content | sha256 |
|---|---|---|
| RMA_M00_Base.v | carrier D01-D07: finite sums, matrices, quadratic forms, operators, words, seeds | 960f8e8256a2fd95 |
| RMA_M00_Rank.v | finite rank: kernel lemma, `rank_bound`, `rank_is`, `rank_lower_cert` | 313dfa09cae0637e |
| RMA_M01_Scalar.v | C9 | 6bdd7c37c387bffd |
| RMA_M02_Compose.v | C1, C2, C3, C4 | 4c72185e1dd2fd7c |
| RMA_M03_Adaptive.v | C10, C12 | 754a9b79d6944b8b |
| RMA_M04_Readout.v | C5, C6, C11, C13 | 58ef38051ea92252 |
| RMA_M05_Rotation.v | C7, C8.6 | 051b71f2f7eeb681 |

## 2. Modelling conventions (declared choices)

- A matrix is `nat -> nat -> Q`, a vector is `nat -> Q`. Equality is `meq r c` or `veq n`:
  entrywise rational equality on the declared shape. This follows D01: equality is rational
  equality, not equality of one numerator/denominator representation.
- Rank (C6.4, C7.5, C7.6) is `rank_is m s W r`. It means W factors as F*E through dimension r,
  and every factorization through dimension t has r <= t. This is the minimum linear
  factorization dimension, which is the row-space dimension. The finite bound
  `U*V = I_r -> r <= t` is proved by elimination (`rank_bound`). It is not assumed.
- Carrier typing conditions are dropped when the proof does not use them, for example
  d >= 1, or the Sym membership of a form that is never transposed. The compiled theorem
  is then at least as strong as the stated one. Every hypothesis listed under
  "Hypotheses:" in the statement is kept.
- The C11.3 encoded value uses canonical `Qred` representatives. Leibniz equality of
  encodings is then rational equality, and "any decoder D" ranges over all Coq functions
  on the encoded value.
- C7: steps are indexed 1..n by a function `lam`. `A(q)` and `H(lambda,q)` are stated
  literally. Lemma `c7_k2_instance` proves that they are the k=2 instances of the C9
  generator. The C7.5 indicators use `lam_i > 0`, decided with `Qle_bool`.
- No limit, continuum or completed infinity appears. Every quantity is a finite object over Q.

## 3. Per-item table

"parent valid?": "yes" means every cited Parent exists in toledo/registry/CANONICAL.json.
"PARTIAL" means at least one cited parent is not a registry code, or is a registry entry
that is not current or verified.

| ID | Coq theorem | file | fidelity | assumptions Closed? | parent valid? |
|---|---|---|---|---|---|
| C1.1 | `rma_c1_1_compose_run` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: EQ-009/E.01.v1 ok; IDM A2 not a Toledo code |
| C1.2 | `rma_c1_2_assoc` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: IDM A2 not a Toledo code |
| C1.3 | `rma_c1_3_identity` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: IDM A2 not a Toledo code |
| C1.4 | `rma_c1_4_append_noninverse` | RMA_M02_Compose.v | EXACT | yes | yes: EQ-009/E.01.v1 ok |
| C1.5 | `rma_c1_5_word_fold` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: IDM A2 not a Toledo code |
| C1.6 | `rma_c1_6_symmetry` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: IDM A1 not a Toledo code |
| C2.1 | `rma_c2_1_equivalence_chain` | RMA_M02_Compose.v | EXACT | yes | yes: weld/M.03.v1 ok |
| C2.2 | `rma_c2_2_aggregate_compose` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: IDM A2 not a Toledo code |
| C2.3 | `rma_c2_3_congruence` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: weld/M.03.v1 ok; IDM A2 not a Toledo code |
| C2.4 | `rma_c2_4_form_witness` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A3 not a Toledo code |
| C2.5 | `rma_c2_5_operator_witness` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A3 not a Toledo code |
| C2.6 | `rma_c2_6_strictness` | RMA_M02_Compose.v | EXACT | yes | yes: weld/M.03.v1, weld/E.06.v1 ok |
| C3.1 | `rma_c3_1_coordinate_action` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: weld/M.02.v1 ok; IDM A1 not a Toledo code |
| C3.2 | `rma_c3_2_coordinate_compose` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: weld/M.02.v1 ok; IDM A2 not a Toledo code |
| C3.3 | `rma_c3_3_coordinate_roundtrip` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: IDM A1 not a Toledo code |
| C4.1 | `rma_c4_1_fixed_ledger` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: IDM A2 not a Toledo code |
| C4.2 | `rma_c4_2_endpoint_aggregate` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: weld/M.03.v1 ok; IDM A2 not a Toledo code |
| C4.3 | `rma_c4_3_variable_ledger` | RMA_M02_Compose.v | STRENGTHENED-HYP | yes | PARTIAL: IDM A2 not a Toledo code |
| C4.4 | `rma_c4_4_evaluated_ledger` | RMA_M02_Compose.v | EXACT | yes | PARTIAL: IDM A2 not a Toledo code |
| C5.1 | `rma_c5_1_residual_certificate` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A1 not a Toledo code |
| C5.2 | `rma_c5_2_quadratic_decoder` | RMA_M04_Readout.v | EXACT | yes | yes: weld/E.06.v1 ok |
| C5.3 | `rma_c5_3_finite_necessity` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A3 not a Toledo code |
| C5.4 | `rma_c5_4_noncollapse_witness` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A3 not a Toledo code |
| C5.5 | `rma_c5_5_ordered_decoder` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A2 not a Toledo code |
| C5.6 | `rma_c5_6_endpoint_decoder` | RMA_M04_Readout.v | EXACT | yes | yes: weld/E.06.v1, weld/M.02.v1 ok |
| C5.7 | `rma_c5_7_row_factor` | RMA_M04_Readout.v | EXACT | yes | yes: weld/E.06.v1 ok |
| C6.1 | `rma_c6_1_quadratic_lift` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: IDM A1, A2 not Toledo codes |
| C6.2 | `rma_c6_2_linear_decode` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A2 not a Toledo code |
| C6.3 | `rma_c6_3_coefficient_witness` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: IDM A3 not a Toledo code |
| C6.4 | `rma_c6_4_minimum_dimension` (+ `rma_c6_4_aux_rank_bound`) | RMA_M04_Readout.v (+ RMA_M00_Rank.v) | EXACT | yes | PARTIAL: IDM A1 not a Toledo code |
| C6.5 | `rma_c6_5_finite_seed_minimum` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A3 not a Toledo code |
| C7.1 | `rma_c7_1_two_tick` | RMA_M05_Rotation.v | EXACT | yes | PARTIAL: EQ-001/P.11.v1 exists but status unverified, tier untagged; RMA-C9 internal |
| C7.2 | `rma_c7_2_prefix_parity` | RMA_M05_Rotation.v | EXACT | yes | PARTIAL: EQ-001/P.11.v1 unverified/untagged; IDM A2 not a Toledo code |
| C7.3 | `rma_c7_3_diagonal_history` | RMA_M05_Rotation.v | EXACT | yes | PARTIAL: IDM A2 not a Toledo code |
| C7.4 | `rma_c7_4_two_queries` | RMA_M05_Rotation.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; RMA-C6.1 internal |
| C7.5 | `rma_c7_5_parity_rank` | RMA_M05_Rotation.v | EXACT | yes | PARTIAL: RMA-C7.2/C7.3 internal; IDM A1 not a Toledo code |
| C7.6 | `rma_c7_6_mixed_rank_witness` | RMA_M05_Rotation.v | EXACT | yes | PARTIAL: RMA-C9/C1.5/C6.1 internal |
| C9.1 | `rma_c9_1_scalar_residual` | RMA_M01_Scalar.v | EXACT | yes | yes: weld/M.01.v1, MQ08-stepper/P.01.v1 ok (P.01 tier untagged) |
| C9.2 | `rma_c9_2_scalar_unique` | RMA_M01_Scalar.v | EXACT | yes | PARTIAL: weld/M.01.v1 ok; IDM A3 not a Toledo code |
| C9.3 | `rma_c9_3_quadratic_append` | RMA_M01_Scalar.v | EXACT | yes | yes: EQ-009/E.01.v1 ok |
| C9.4 | `rma_c9_4_tape_balance` | RMA_M01_Scalar.v | EXACT | yes | PARTIAL: EQ-009/E.01.v1 ok; IDM A2 not a Toledo code |
| C9.5 | `rma_c9_5_matrix_balance` | RMA_M01_Scalar.v | EXACT | yes | PARTIAL: RMA-C9.3/C9.4 internal; IDM A3 not a Toledo code |
| C9.6 | `rma_c9_6_positive_metric` | RMA_M01_Scalar.v | EXACT | yes | PARTIAL: IDM A1 not a Toledo code |
| C9.7 | `rma_c9_7_scalar_inverse` | RMA_M01_Scalar.v | EXACT | yes | PARTIAL: IDM A1 not a Toledo code |
| C10.1 | `rma_c10_1_replay` | RMA_M03_Adaptive.v | EXACT | yes | PARTIAL: weld/M.01.v1 ok; IDM A2 not a Toledo code |
| C10.2 | `rma_c10_2_tape_prefix` | RMA_M03_Adaptive.v | EXACT | yes | PARTIAL: EQ-009/E.01.v1 ok; IDM A2 not a Toledo code |
| C10.3 | `rma_c10_3_execution_append` | RMA_M03_Adaptive.v | EXACT | yes | PARTIAL: weld/M.01.v1 ok; IDM A2 not a Toledo code |
| C10.4 | `rma_c10_4_history_sensitive` | RMA_M03_Adaptive.v | EXACT | yes | yes: weld/M.01.v1, weld/E.06.v1 ok |
| C11.1 | `rma_c11_1_collision_aggregate` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: weld/M.03.v1 ok; RMA-C4.1/C9.5 internal |
| C11.2 | `rma_c11_2_collision_order` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: EQ-009/E.01.v1, weld/E.06.v1 ok; RMA-C2.1 internal |
| C11.3 | `rma_c11_3_collision_decoder` | RMA_M04_Readout.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A3 not a Toledo code |
| C12.1 | `rma_c12_1_quotient_step` | RMA_M03_Adaptive.v | EXACT | yes | yes: weld/M.02.v1, weld/M.03.v1, weld/E.06.v1 ok |
| C12.2 | `rma_c12_2_quotient_horizon` | RMA_M03_Adaptive.v | EXACT | yes | yes: weld/M.02.v1, weld/M.03.v1 ok |
| C12.3 | `rma_c12_3_quotient_refusal` | RMA_M03_Adaptive.v | EXACT | yes | PARTIAL: weld/E.06.v1 ok; IDM A3 not a Toledo code |
| C13.1 | `rma_c13_1_append_admission` | RMA_M04_Readout.v | EXACT | yes | yes: EQ-009/E.01.v1, weld/E.06.v1 ok |
| C13.2 | `rma_c13_2_ordered_replay` | RMA_M04_Readout.v | EXACT | yes | yes: weld/M.02.v1, weld/E.06.v1, EQ-009/E.01.v1 ok |
| C13.3 | `rma_c13_3_append_refusal` | RMA_M04_Readout.v | EXACT | yes | yes: weld/E.06.v1, EQ-009/E.01.v1 ok |
| C6.6 | none | - | OPEN | no | IDM A3 not a Toledo code |
| C10.5 | none | - | OPEN | no | weld/M.02.v1, weld/E.06.v1 ok |
| C8.1-C8.5 | none (instances of C9.x, C1.1, C1.2, C3.1, C4.1) | - | N/A: execution record | n/a | no Parent line |
| C8.6 | `rma_c8_6_rotation_fixtures` | RMA_M05_Rotation.v | EXACT (finite fixture) | yes | no Parent line |
| C8.7 | none | - | ILL-POSED | n/a | no Parent line |
| C8.8 | none | - | N/A: execution record | n/a | IDM A3 not a Toledo code |

## 4. Totals

Inventory: 57 proposition groups (section 18). C6.6 and C10.5 are declared open. C8 is
an execution record.

| class | count | items |
|---|---|---|
| EXACT | 56 of 57 inventory | all inventory items except C4.3 |
| STRENGTHENED-HYP | 1 | C4.3 |
| FALSE | 0 | none |
| ILL-POSED | 1 (outside inventory) | C8.7 |
| OPEN | 2 (outside inventory, declared by the maker) | C6.6, C10.5 |
| N/A execution record | C8.1-C8.5, C8.8 | instances of compiled general theorems, or not a proposition |
| extra compiled | 2 | `rma_c6_4_aux_rank_bound`, the obligation C6.4 requires; `rma_c8_6_rotation_fixtures` |

Compiled theorems: 59. Assumption-closed: 59/59. Warnings: 0.

Strengths beyond the statement:
- C7.6 Statement C (rank(W)=3) is proved **unconditionally**. The certificate is an
  explicit inverse W^-1 with W^-1*W = I_3, plus the factorization W = I*W.
  The "if the bridge is established" condition is discharged.
- C7.5 is proved in full: `rank_is` holds with the exact parity count, and the count is at most 2.
  The "Formal boundary" note in C7.5 is therefore discharged.
- C7.1 holds for every rational q, not only for q = (1-lambda)/(1+lambda).
- C12.3 and C13.3 refuse every quotient transition or append function, for all g.
- C6.4: the required auxiliary obligation U*V = I_r -> r <= t is proved with no premise.

Lineage:
- Contamination set (EQ-001/P.35, 61, 62, 67, 70-78; weld/S.*; weld/P.01-06; CMC/P.06;
  CMC/P.16; CMC/M.19; EQ-015/P.*): **no occurrence** anywhere in STATEMENTS.md.
- Toledo codes cited: weld/M.01.v1 (current, Th_coqc), weld/M.02.v1, weld/M.03.v1,
  weld/E.06.v1, EQ-009/E.01.v1 (current, Definition), MQ08-stepper/P.01.v1 (current, tier untagged),
  EQ-001/P.11.v1 (**status unverified, tier untagged**). All exist.
- Not registry codes: `IDM A1 READOUT`, `IDM A2 FOLD`, `IDM A3 DECISION`. CANONICAL.json
  holds IDM entries only under codes such as `IDM-0001` and `IDM:<name>`.
  Internal parents `RMA-Cx.y` are not registered either (they are PROPOSAL objects).

## 5. Fixes the maker must make

1. **C4.3 (STRENGTHENED-HYP).** Add the hypothesis `n >= 1`. With n = 0 (a zero-length
   word, which D01 permits), the statement reads `O_d = G_1 - G_0`, which is false in general.
   The compiled theorem assumes `1 <= n`.
2. **C8.7 (ILL-POSED).** The 27 query-reconstruction cases, the 2 sufficiency controls and
   the 2 adaptive controls are named only by count. Give their inputs and expected outcomes
   so each case can be stated as a finite proposition. Otherwise C8.7 cannot be checked.
3. **C8.1-C8.5, C8.8 (N/A).** These are execution records, not propositions. No formal fix is
   needed. C8.1-C8.5 are finite instances of compiled general theorems: C9.1-C9.6 (domain
   0<k<4 and 0<=lambda<1 holds for K and Lambda), C1.1, C1.2, C3.1 and C4.1. If the maker wants
   formal fixture claims, state each as a quantified finite proposition. C8.6 was compiled as
   an example.
4. **C7.5 and C7.6 tier text.** Remove the "requires finite rank machinery" boundary and the
   "Statement C remains conditional" note. Both are now discharged
   (`rma_c7_5_parity_rank`, `rma_c7_6_mixed_rank_witness`).
5. **Lineage, all items citing IDM A1/A2/A3.** Cite registered codes (`IDM-xxxx` or
   `IDM:<name>` entries in CANONICAL.json), or register the three axioms in Toledo first.
6. **C7.1 and C7.2 parent EQ-001/P.11.v1.** This entry is status `unverified`, tier `untagged`.
   Cite a current parent, or record why an unverified parent is acceptable.
7. **C6.6 and C10.5.** These remain OPEN as declared. Nothing was compiled for them.

## Lineage note (2026-12-08)

The parent-check column above was produced against the registry before the 2026-12-08 contamination review. weld/M.01.v1 has since been RETIRED as a parent for RMA (classification BORROWED-LOADBEARING); the 'ok' marks for weld/M.01.v1 in rows C9.1, C9.2, C10.1, C10.3 and C10.4 record that the code existed then, not that it is an active parent now. Active parents are those in docs/STATEMENTS_ERRATA.md. No theorem, statement or proof is affected: parents are lineage metadata, not proof hypotheses.

Naming note: RMA_C105.v defines an inductive constructor named `Admitted` (the admission-decision outcome of C10.5g). It is a data constructor, not the Coq `Admitted.` command. A scan for incomplete proofs should match `Admitted\.` at the end of a proof and `admit\.`; both return 0 hits.

## Kernel computation note (2026-12-08)

The list of `vm_compute` uses above (C2.6, C7.1, C7.6, C8.6, C11) is
incomplete. A grep over `coq/*.v` also finds `vm_compute` in
RMA_M03_Adaptive.v (C10.4, `rma_c10_4_history_sensitive`, 3 lines),
RMA_M02_Compose.v (2), RMA_M04_Readout.v (6) and RMA_M05_Rotation.v (6), and
in the addenda files RMA_C66.v (12), RMA_C105.v (53), RMA_M05.v (5),
RMA_M05_Sat.v (1) and RMA_M06.v (2; C15.7). `native_compute` is not used.
All are kernel-checked: `Print Assumptions` is "Closed under the global context"
for every theorem and `coqchk` reports no axioms.
