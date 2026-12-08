# RMA formal check report: addendum C6.6

Checker: independent Coq formalization of docs/STATEMENTS_C6_6.md
(sha256 prefix 890ccf65fa0d8df5, 695 lines,
byte-identical to the file the maker supplied). The maker proposed the statements.
Every definition and proof here was written by the checker. No maker proof sketch and
no maker Python result was used as evidence. Author: Yaoharee Lahtee.
Checked: 2026-12-08 18:40 +07.

## 1. Toolchain

- The Coq Proof Assistant 8.20.1, compiled with OCaml 5.4.0.
- Standard library only: QArith, Qfield, Lia, Lists, Bool, Arith, Setoid, Morphisms.
- No Reals. All scalars are `Q`. Indices and dimensions are `nat`.
- The base carrier is imported, not redefined: `RMA_M00_Base` (vec, mat, sum, mmul, mv,
  tr, Iden, Ozero, meq, veq, e), `RMA_M00_Rank` (`rank_bound`), `RMA_M04_Readout`
  (`Nres`, `pdp`, `PN_zero`, `HN_HDP`, `row`, `lift`, `sdim`, `Wof`, C6.1-C6.5).
- `vm_compute` decides the closed rational instances of C6.6i (witness) and C6.6l.
- No `Axiom`, `Parameter`, `Hypothesis`, `Variable`, `Conjecture`, `Admitted`, `admit`,
  `Abort`, `Program` or `Function`; no classical logic and no functional extensionality.
  A grep over RMA_C66.v confirms this.
- Build: `make -C coq` (8 files in dependency order). Output: **0 errors, 0 warnings**.
- `make -C coq assumptions_c66` runs `Print Assumptions` on every `Theorem rma_c6_6*`:
  **28/28 report "Closed under the global context"**. Output: `ASSUMPTIONS_C66.txt`.
  The original `make -C coq assumptions` still reports 59/59 closed; `ASSUMPTIONS.txt`
  is unchanged.

| file | content | sha256 prefix |
|---|---|---|
| RMA_C66.v | D66.2, greedy, constructor, section, validator, row span, query_basis, C6.6a-l | 9a3abe81def3a8df |

## 2. Modelling conventions (declared choices)

- The algorithm is formalized exactly as D66.2: `find_pivot` scans rows k..p-1 in
  ascending order on the finite list `seq k (p-k)`; the swap, the division by the
  selected pivot v and the clearing pass over `seq 0 p` (reading a = M[j,c] before the
  update, skipping j = k and zero entries) are applied to M and to the shadow E;
  `eliminate` is a Fixpoint on fuel with the initial call `eliminate p n 0`; the final
  refusal scan is `find` over `seq 0 p`; the solution recurses on the pivot list
  (`assign`). Every recursion is structural on fuel or on a finite list. No recursion
  depends on rational magnitudes.
- The state also records the list of elementary operations actually applied (`elog`).
  Like E, it is proof-only. It never selects a pivot or produces a result.
- The C6.6e witnesses L_i and Jstar_i are built by a separate proof-only function
  `greedy_w` that runs the same control flow and applies exactly the stated updates.
  `greedy_w_sel` proves it selects the same indices as `greedy`.
- The constructor returns `option cert`. `None` models an arithmetic failure
  (ArithmeticError in the source). Solver calls are logged as (p, n, A, t) records for
  the C6.6g counts.
- `query_basis` is formalized separately over the form list, with rows `row d H` (the
  C6.1 lexicographic doubled coefficient row, which is what the C6.6k hypothesis
  requires of the flattening). Its correspondence with `form_certificate` is proved, not
  assumed. The bridge is `solve_ext`: rationally equal inputs on the declared shape give
  the same branch and rationally equal outputs.
- Matrices are functions read on a declared finite shape. "Row updates have finite
  width n+1" (C6.6b) is formalized as input extensionality: `solve_ext`/`eliminate_ext`
  show that the result depends only on the p x (n+1) entries of [A|t].
- Unused carrier conditions (d >= 1, symmetry of forms in C6.6j) are dropped where the
  proof does not need them, so the compiled theorem is at least as strong as stated.
- No limit, continuum or completed infinity appears. Every object is finite over Q.

## 3. Per-item table

| ID | Coq theorem(s) | class | Closed? | carrier / statement line quoted |
|---|---|---|---|---|
| C6.6a | `rma_c6_6a_row_invariant`, `rma_c6_6a_elementary` | EXACT | yes | "Statement: at every such finite prefix, M=E*[A|t]. There exists an explicit inverse V:(p,p) with E*V=V*E=I_p." |
| C6.6b | `rma_c6_6b_column_invariant` (per-prefix, 0<=j<=n), `rma_c6_6b_pivot_bound`, `rma_c6_6b_scan_bounds` (width: `solve_ext`) | EXACT | yes | "after processing the first j columns: 0<=k<=min(j,p) ... M[i,c]=0 for k<=i<p and 0<=c<j" (covered for every 0<=j<=n by `rma_c6_6b_column_invariant`, public since the third fix round, proved from `init_inv` and `elim_inv`); "... at most min(p,n) swaps, min(p,n) row divisions, and min(p,n)*max(p-1,0) row additions." |
| C6.6c | `rma_c6_6c_solver_success` | EXACT | yes | "Statement A: if D66.2 returns Solved(x), then A*x=t. ... Statement B: for any supplied solution x0 with A*x0=t, D66.2 returns Solved(x)" |
| C6.6d | `rma_c6_6d_refusal`, `rma_c6_6d_empty_rows`, `rma_c6_6d_dichotomy` | EXACT | yes | "u*A=0 in Row(n) / u*t!=0 in Q ... For p=0 the refusal branch is impossible." |
| C6.6e | `rma_c6_6e_greedy_invariant` | EXACT | yes | "for every prefix i, selected is strictly increasing with entries in Idx(i), B_i=R_i*W_i, and there exist finite matrices L_i:(i,r_i), Jstar_i:(s,r_i)" |
| C6.6f | `rma_c6_6f_constructor`, `rma_c6_6f_seed_minimum` | EXACT | yes | "Statement B: ... W=L*B, B=R*W, B*J=I_r, R*L=I_r, 0<=r<=min(m,s)"; "Statement C: given any supplied E:(t,s), F:(m,t) ... then r<=t." |
| C6.6g | `rma_c6_6g_bounds_a`, `rma_c6_6g_zero_rank_b`, `rma_c6_6g_deficient_c`, `rma_c6_6g_solver_no_rows_d`, `rma_c6_6g_solver_no_columns_d` | EXACT | yes | "Statement A: exactly 2*m+r solver calls occur ... A safe bound on outer iterations of D66.2 across all calls is 2*m*r+r*s." |
| C6.6h | `rma_c6_6h_identities`, `rma_c6_6h_section` | EXACT | yes | "R*L=I_r / P*D*P=P / D*P*D=D ... For N=I_b-D*P: P*N=0, N*N=N ... For P=0, the constructed D is zero with shape (b,a)." |
| C6.6i | `rma_c6_6i_validator_a`, `rma_c6_6i_validator_b`, `rma_c6_6i_validator_c` | EXACT | yes | "Statement A: the validator returns true iff Valid holds." "For the finite witness W=[[1]], B=[[2]], L=[[1/2]], R=[[2]], J=[[1/2]], Valid holds but B is not an original selected row of W." |
| C6.6j | `rma_c6_6j_row_span`, `rma_c6_6j_linear_sufficient` | EXACT | yes | "Statement: all these finite solves succeed iff H_i*N=0 for each form index i. ... a vector v in Vec(d) with P*v=0 but H_i*v!=0." |
| C6.6k | `rma_c6_6k_form_constructor_a`, `rma_c6_6k_form_constructor_b` | EXACT | yes | "Its selected forms, at the indices determined by R, are exactly the ordered list returned by query_basis(Hlist,d). The decoder returned by query_basis equals L entrywise." |
| C6.6l | `rma_c6_6l_finite_witnesses`, `rma_c6_6l_negative_controls` | EXACT (finite) | yes | "A=[[0,1],[0,2]], t=[3,7] -> Refused([-2,1])" and the listed certificates, empty shapes and negative controls |

Scope notes, quoted:

- C6.6b, "The bounds count row operations and scans, not bit complexity or wall-clock
  time." The theorems count logged operations (`count is_swap/is_div/is_sub`), pivot-search
  candidates (`search_cost`, at most n*p), clearing indices (exactly p*k, at most
  p*min(p,n)) and final-scan entries (`final_cost`, at most p*(n+1)). Exactly n outer
  iterations: `run_elim = fold_left col_step (seq 0 n) init`.
- C6.6g, "These counts exclude rational bit costs." The total pivot bound
  (2m+r)*min(m,s) is proved from the per-call bound npiv <= min(n,p).
- C6.6l, "shape errors refuse admission before elimination": in the formal model the
  solver is shape-typed, so a malformed solver input cannot be stated. The checked
  formal content is that the validator returns false on a declared shape mismatch.

Totals: EXACT 12 / STRENGTHENED-HYP 0 / FALSE 0 / ILL-POSED 0 / NOT-PROVED-YET 0.
Theorems: 28, Closed: 28.

## 4. Sanity computations (vm_compute, kernel-checked)

- The five C6.6l linear systems: A:(0,2) -> Solved([0,0]); A:(2,0), t=[0,0] -> Solved([]);
  A:(2,0), t=[0,1] -> Refused([0,1]); A=[[0,1],[0,2]], t=[3,6] -> Solved([0,3]);
  t=[3,7] -> Refused([-2,1]).
- `construct` on W=[[1,2],[2,4]] gives r=1, B=[[1,2]], L=[[1],[2]], R=[[1,0]], J=[[1],[0]];
  D=J*R=[[1,0],[0,0]]; W*D*W=W, D*W*D=D, R*L=[[1]]. On W=[[0,1,2],[0,2,4]] it gives
  J=[[0],[1],[0]]. W:(0,3) and W:(2,0) give r=0.
- The C6.6i witness is accepted by the executable validator.

## 5. Bounded diagnostic (section 15), rerun by the checker

`check_c66.py` was read first (no subprocess, network, eval/exec or file write), then
run with `python3 -I` from a separate directory against src/ of this repository:
`{'solved': 591, 'refused': 270, 'basis_and_section': 1621, 'zero_rank': 15}`, no failure.
This reproduces the maker's relayed numbers (861 linear systems). It is a
finite_diagnostic, not evidence for the formal claims.

## 6. Algorithm-to-source inspection (v0.3.1)

- `_coordinates` performs the same pivot scan, swap, division, clearing pass,
  inconsistency scan and zero-free-coordinate solution as D66.2, without E.
- `basis_certificate` performs the selection loop, the m decoder solves and the r
  right-inverse solves in the same order as `construct`. Its final `cert.valid()` call
  never fires: `rma_c6_6i_validator_b` proves the certificate is accepted.
- `section` adds a P*D*P=P check; `rma_c6_6h_section` proves it passes.
- Formal correctness of the Python code itself is not claimed.

## 7. Fixes the maker must make

No statement is false or needs a stronger hypothesis. Editorial items:

1. C6.6l, "shape errors refuse admission before elimination": this describes the
   Python Rect layer, not D66.2. Suggest: "the validator returns false on a shape
   mismatch; the solver's inputs carry explicit shapes."
2. C6.6b, "All row updates have finite width n+1": suggest stating the checkable form,
   "the result depends only on the p x (n+1) entries of [A|t]" (checked as `solve_ext`).
3. Section 17 inventory: the checker split identifiers. Use the names in section 3 of
   this report (for example `rma_c6_6g_bounds_a`).
4. Section 15: change "RELAYED until custodian rerun" to the rerun result above.
5. Parents: IDM:READOUT, IDM:FOLD, IDM:DECISION are not Toledo codes; this is already
   stated in the addendum. weld/E.06.v1 is a motivation parent only.

## Kernel computation note (2026-12-08)

RMA_C66.v uses `vm_compute` on 12 lines (the witness of C6.6i, the closed
instances of C6.6l and the sanity computations of section 4).
`native_compute` is not used. The results are kernel-checked;
`assumptions_c66` reports 28/28 "Closed under the global context" and `coqchk`
reports no axioms.
