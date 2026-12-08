# RMA core subset: Lean 4 + Mathlib cross-check report

Checker: an independent third formalization, on a different kernel and library
from the Coq checks. The statements were read from `docs/STATEMENTS_v0.3.1.md`
(the corrected contract) and `docs/STATEMENTS_ERRATA.md`. For each chosen ID the
proposition text matches the frozen `docs/STATEMENTS.md`. The only exceptions
are C7.1, where v0.3.1 widens q to every rational, and the C5.2 wording fixed
by the errata. The Coq sources were read only for the ID list and theorem
names. No Coq proof was ported. Every Lean proof was written here.

Checked: 2026-12-08 18:06 +07.

## 1. Toolchain

- Lean 4.36.0 (`leanprover/lean4:v4.36.0`), Lake 5.0.0.
- Mathlib tag `v4.36.0`, which resolves to commit `fc4f59e5` (verified in the
  local lake manifest). The prebuilt cache was used.
- Imports, all targeted: `Mathlib.LinearAlgebra.Matrix.{Rank,Notation,Hermitian}`
  and `Mathlib.Tactic.{Ring,Linarith,FieldSimp,FinCases,Positivity}`.
- Import closure (measured with an environment scan over the 3567 imported modules):
  0 `Mathlib.Topology` modules, 0 `Mathlib.Analysis` modules, 0 `Data.Real` modules,
  and the constant `Real` is absent.
  17 `Mathlib.Order.Filter` modules and `Cardinal` are present. They come in
  transitively through Mathlib's module-rank infrastructure. No RMA definition
  or proof names them. See the declared choices in section 5.
- Scalars are `ℚ`. Matrices are `Matrix (Fin m) (Fin n) ℚ` and vectors are
  `Fin d → ℚ`. The Tape is `List ℚ`. `quad` is the literal finite double sum of D03.
- Forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, ℝ) appear
  nowhere in the source (grep).
- Command: `lake env lean RMA/Core.lean` gives exit 0, **0 errors and 0 warnings**.
  The only output is the 20 `#print axioms` lines.
- `lake build` (target `RMA.Core`): "Build completed successfully (3822 jobs)".
  It prints 8 Lake advisories, one per Mathlib import, of the form "imports ... from
  package `mathlib`, which is designed for use with the module system". These come
  from Lake, not from the Lean elaborator. They are not proof warnings.

## 2. Chosen core subset (17 IDs and 1 auxiliary obligation), with reasons

| ID | why chosen |
|---|---|
| C1.1, C1.2, C1.3 | the composition law: action, associativity, two-sided identity (the brief's "C2.x composition law" is C1.x in the contract) |
| C1.4 | Tape concatenation and length witnesses: append-only noninvertibility |
| C1.6 | the symmetry preservation that the operator carrier relies on |
| C2.6 | the order-sensitivity (non-commutativity) witness: same endpoint and aggregate, different ordered forms |
| C9.1, C9.2 | scalar residual and unique successor |
| C9.3, C9.4 | quadratic append and scalar Tape balance |
| C9.6 | the positivity certificate for quad(G,z), via the exact rational sum of squares |
| C5.1, C5.2, C5.7 | the section certificate P*D*P=P, its kernel residual, the decode identity and the row-factor form |
| C6.4 aux, C6.4 | the rank bound U*V=I_r implies r<=t, and the minimum-dimension certificate that uses it |
| C7.1, C7.2 | the two-tick rotation identity and the alternating-prefix structure |

Every theorem keeps its section carrier and common hypotheses explicitly:
d>=1 (D01), Sym(d) membership of the operator forms (D04), and the C9 scalar domain
0<k<4 with 0<=lambda<1. For C6 it also keeps d>=1 and s=d(d+1)/2.
Unused carrier hypotheses are kept on purpose. Only the unused-variable linter is
switched off. No hypothesis was added beyond the contract.

## 3. Per-ID table

Axioms: every line is exactly `[propext, Classical.choice, Quot.sound]`.
**Classical.choice is flagged on all 20 declarations.** It enters through
Mathlib's foundations (the `ℚ` field and order instances, `Finset` sums,
`linarith` and `field_simp` certificates, and `Matrix.rank` / `RankCondition`).
No RMA proof step calls choice or excluded middle directly.

| ID | Lean theorem | class | axioms | Mathlib match | verdict |
|---|---|---|---|---|---|
| C1.1 | `rma_c1_1_compose_run` | EXACT | std 3 (choice flagged) | `Matrix.mulVec_mulVec`, `Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`, `List.map_append`; `QuadraticForm.toMatrix'_comp` is the matrix form of the pullback | EXTENDS: Mathlib has the pullback identity. The delta is the append-bearing action `run` on (endpoint, Tape) |
| C1.2 | `rma_c1_2_assoc` | EXACT | std 3 (choice flagged) | `Matrix.mul_assoc`, `Matrix.transpose_mul`, `List.append_assoc`, `List.map_map`. `SemidirectProduct` exists for groups only | EXTENDS: the delta is the monoid of (matrix, ordered form list) with congruence pullback. No monoid-level semidirect product in Mathlib |
| C1.3 | `rma_c1_3_identity` | EXACT | std 3 (choice flagged) | `Matrix.mul_one`, `Matrix.one_mul`, `List.append_nil`, `List.map_id` | EXTENDS: same structure as C1.2 |
| C1.4 | `rma_c1_4_append_noninverse` | EXACT | std 3 (choice flagged) | `List.length_append`, `List.length_map` | KNOWN: a direct corollary of list length additivity |
| C1.6 | `rma_c1_6_symmetry` | EXACT | std 3 (choice flagged) | `Matrix.isHermitian_conjTranspose_mul_mul` with trivial star on ℚ (bridge `example` compiled) | KNOWN |
| C2.6 | `rma_c2_6_strictness` | EXACT | std 3 (choice flagged) | none | NOT-FOUND: a concrete d=2 witness for RMA's own predicates E0/E1/E2 |
| C9.1 | `rma_c9_1_scalar_residual` | EXACT | std 3 (choice flagged) | none (field identity) | NOT-FOUND |
| C9.2 | `rma_c9_2_scalar_unique` | EXACT | std 3 (choice flagged) | `mul_eq_zero` only | NOT-FOUND |
| C9.3 | `rma_c9_3_quadratic_append` | EXACT | std 3 (choice flagged) | none | NOT-FOUND |
| C9.4 | `rma_c9_4_tape_balance` | EXACT | std 3 (choice flagged) | none | NOT-FOUND |
| C9.6 | `rma_c9_6_positive_metric` | EXACT | std 3 (choice flagged) | `Matrix.PosDef`, `Matrix.posDef_iff_dotProduct_mulVec` (general definitions, no 2x2 certificate) | EXTENDS: the delta is the explicit rational SOS certificate (k/4)(x+y)^2+((4-k)/4)(x-y)^2 |
| C5.1 | `rma_c5_1_residual_certificate` | EXACT | std 3 (choice flagged) | `IsIdempotentElem.one_sub` and `one_sub_mul_self` (D*P is idempotent under PDP=P); no inner/generalized-inverse API in Mathlib (`NonsingularInverse.lean` excludes pseudoinverses) | EXTENDS: the delta is the inner-inverse (P*D*P=P) residual certificate |
| C5.2 | `rma_c5_2_quadratic_decoder` | EXACT | std 3 (choice flagged) | `QuadraticForm.toMatrix'_comp` (pullback only) | EXTENDS: the delta is the sufficiency decoder under H*N=0 |
| C5.7 | `rma_c5_7_row_factor` | EXACT | std 3 (choice flagged) | none (ring rearrangement) | NOT-FOUND |
| C6.4 aux | `rma_c6_4_aux_rank_bound` and `rma_c6_4_aux_rank_bound_surj` | EXACT | std 3 (choice flagged) | `Matrix.rank_mul_le_left`, `Matrix.rank_one`, `Matrix.rank_le_card_width`; independently `le_of_fin_surjective` (`RankCondition`) | KNOWN: this is precisely `RankCondition ℚ` applied to `mulVecLin U` |
| C6.4 | `rma_c6_4_minimum_dimension` | EXACT | std 3 (choice flagged) | `Matrix.rank_mul_le` | EXTENDS: the delta is the certificate format W=LB, B=RW, BJ=I, which proves minimality against any factorization W=FE |
| C7.1 | `rma_c7_1_two_tick` and `rma_c7_1_special` | EXACT | std 3 (choice flagged) | `Matrix.mul_fin_two`, `Matrix.one_fin_two` (tools only) | NOT-FOUND |
| C7.2 | `rma_c7_2_prefix_parity` | EXACT | std 3 (choice flagged) | none | NOT-FOUND |

Totals by class over the 17 IDs: EXACT 17, STRENGTHENED-HYP 0, FALSE 0, ILL-POSED 0.
The C6.4 auxiliary obligation is also EXACT and is counted under C6.4.
NOT-PORTED: every other contract ID (C1.5, C2.1-C2.5, C3, C4, C5.3-C5.6, C6.1-C6.3,
C6.5, C7.3-C7.6, C8, C9.5, C9.7, C10-C13), because they are outside the core subset.
This is a scope choice, not a failure.

Mathlib verdicts: KNOWN 3 (C1.4, C1.6, C6.4 aux), EXTENDS 7 (C1.1, C1.2, C1.3,
C5.1, C5.2, C6.4, C9.6), NOT-FOUND 8 (C2.6, C5.7, C7.1, C7.2, C9.1, C9.2, C9.3, C9.4).
The C6.4 aux row is counted separately from C6.4, so the verdict total is 18.
Search method: grep over the Mathlib sources at the pinned rev, by name and
statement shape. A compiled bridge `example` backs C1.6 and the C1.1 pullback,
and a second compiled proof backs C6.4 aux.

## 4. Comparison with the Coq checker (`coq/CHECK_REPORT.md`)

- Class: for all 17 chosen IDs, Coq reports EXACT and Lean reports EXACT.
  **No class disagreement.**
- Carrier handling differs. Coq drops carrier typing conditions that its proofs
  do not use (d>=1, Sym membership). Its theorem is then at least as strong.
  Lean keeps every carrier and common hypothesis verbatim, as this cross-check
  requires. Both readings give EXACT, because the conclusions are unchanged.
- Coq checked against frozen `STATEMENTS.md`, and Lean against `STATEMENTS_v0.3.1.md`.
  For C7.1, Lean proves the v0.3.1 form (any q in ℚ). That form contains the frozen
  lambda-restricted form. This agrees with the errata note that the Coq checker
  already reported the stronger result.
- Axioms differ by kernel. Coq reports "Closed under the global context" (no axioms).
  Lean reports the standard three, with Classical.choice coming in through Mathlib.
  This difference is in the libraries, not in the propositions.
- C6.4 aux: Coq proves it by elimination in its own `RMA_M00_Rank.v`. Lean takes it
  from Mathlib (`RankCondition` / `Matrix.rank`), so Mathlib already knows this obligation.
- Label note: the cross-check brief called the composition law "C2.x". In the
  contract it is C1.1-C1.4, and C2 is the equivalence hierarchy.

## 5. Declared choices (axiom guard)

| construct | axiom it carries | class | status |
|---|---|---|---|
| `Classical.choice` in Mathlib foundations | choice | C (discuss) | declared, library-level; not used by any RMA step |
| `Matrix.rank` via `Module.finrank` / `Cardinal` (C6.4 aux, first proof) | cardinal arithmetic (completed infinity in the library) | B (translate) | a second proof, `rma_c6_4_aux_rank_bound_surj`, avoids `Matrix.rank` and uses `RankCondition ℚ` only. Both are recorded |
| `Order.Filter` modules in the import closure | filters (limit language) | D (never a criterion) | imported transitively, never named; no topology or analysis module is imported |
| matrix equality as `funext` equality on `Fin m → Fin n → ℚ` | none beyond ℚ equality | B | matches D01 (entrywise rational equality) |

## 6. Reproduce

```
cd lean
lake exe cache get      # prebuilt Mathlib for the pinned tag
lake env lean RMA/Core.lean
```
Expected output: 20 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`,
with no errors and no warnings.
