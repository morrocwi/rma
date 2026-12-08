# RMA formal check report: addendum C10.5

Checker: independent Coq formalization of the addendum
`docs/STATEMENTS_C10_5.md` ("restricted adaptive-field closure", 686 lines,
sha256 prefix c08f2fa9a5a67ea8,
committed byte-identical to the custodian's copy).
Note: prefix c08f2fa9 is the first delivery (historical); the current reconciled
`docs/STATEMENTS_C10_5.md` has sha256 prefix b59df56ab2d44fbb.
The maker proposed the statements. Every proof here was written by the checker.
No maker proof sketch or Python result was used as evidence.
Author: Yaoharee Lahtee. Checked: 2026-12-08 18:30 +0700.

## 1. Toolchain

- The Coq Proof Assistant 8.20.1, compiled with OCaml 5.4.0.
- Standard library only: QArith, Qfield, Lia, Lists, Bool, Arith, Setoid, Morphisms.
- No Reals. All scalars are `Q`. Indices, dimensions and modes are `nat`.
- The file imports the existing base (`RMA_M00_Base` .. `RMA_M04_Readout`).
  It reuses `vec`, `mat`, `mmul`, `mv`, `tr`, `quad`, `read`, `pull`, `Nres`
  (N = I_d - D*P), `pdp` (P*D*P = P) and the C5 theorems. No matrix type is redefined.
- `vm_compute` decides the closed rational computations of the C10.5i fixture
  through boolean checkers (`meqb`, `veqb`, `leqb`, `mleqb`). Each checker has a proved
  soundness lemma, so the fixture results are theorems, not executions.
  The kernel virtual machine is part of Coq's trusted base.
- No `Axiom`, `Parameter`, `Hypothesis`, `Variable`, `Admitted`, `admit` or `Conjecture`.
  A grep over `RMA_C105.v` confirms this.
- Build: `make -C coq` (8 files, in dependency order). Output: **0 warnings, 0 errors**.
- `make -C coq assumptions_c105` runs `Print Assumptions` on every `Theorem rma_c10_5*`.
  **9/9 report "Closed under the global context"**. The output is in `ASSUMPTIONS_C105.txt`.
  The existing `assumptions` target and `ASSUMPTIONS.txt` are unchanged in scope
  (they still cover only the base files).

| file | content | sha256 prefix |
|---|---|---|
| RMA_C105.v | D105.1-D105.5, C10.5a-i (1516 lines, 62 lemmas, 9 theorems) | 3c9b9a49558bd72e |
| Assumptions_C105.v | generated `Print Assumptions` script | bd3a8e93ea905dc5 |
| ASSUMPTIONS_C105.txt | its output | c0072fddd5b51300 |

## 2. Formal reading of the shared definitions

- D105.1: a supplied family is the record `fam`: `fA k` = A_k, `fH k` = H_k (an ordered list,
  so h_k = its length), `fC a` = C_a with `fo a` = o_a rows, `fK a` = K_a, `fdelta`, `fbeta`, `fm0`.
  The predicate `carrier d b m c F` holds every carrier condition of D105.1-D105.4:
  d,b,m,c >= 1; m0 in Idx(m); delta : Idx(m) x Idx(3) -> Idx(m); beta : Idx(m) x Idx(c) -> Idx(b);
  every H_(k,i) and every K_(a,i) in Sym(d). r >= 0 is free.
- D105.2: `sgn3` is sig. `advance` is the stated recursion. `fmode F T` = mode(T).
  `Fr` is F_restricted. Zero entries are not skipped.
- D105.3: `qmap` is q(z,T) = (P*z, mode(T), T). `image_member` is P*D*y = y.
- D105.5: `SUCC`, `APP`, `LIN` are the residual equalities. `admitted` is SEC and all of them.
  `reduce` builds Abar_k = P*A_k*D, Hbar_k = D^T*H_k*D (list order kept), Cbar_a = C_a*D,
  Kbar_a. `Fbar` and `obsbar` are the reduced step and observation.
- Equality is D01 rational entrywise equality: `veq` on vectors, `leq` (Forall2 Qeq) on Tapes,
  `meq` on matrices, `=` on modes and branch indices.

## 3. Per-item results

All nine items are EXACT. Each theorem carries every carrier condition and hypothesis named
in its own text and in D105.1-D105.5. No hypothesis was added beyond the carrier.

| ID | theorem | class | Closed? | carrier line quoted |
|---|---|---|---|---|
| C10.5a | `rma_c10_5a_mode_append` | EXACT | Closed | "Carrier/types: D105.1-D105.2. Supply a in Idx(m) and finite rational lists U,V. The mode tables are total on their declared finite indices." |
| C10.5b | `rma_c10_5b_successor` | EXACT | Closed | "Carrier/types: D105.1-D105.5. Supply branch k in Idx(b), z in Vec(d), y in Vec(r). Require SEC and SUCC(k). No injectivity or full row rank of P is assumed." |
| C10.5c | `rma_c10_5c_readout` | EXACT | Closed | "Carrier/types: D105.1-D105.5. Supply z in Vec(d), branch k and mode a. Require SEC, APP(k,i) for each i in Idx(h_k), LIN(a), and QUAD(a,i) for every index i of K_a." |
| C10.5d | `rma_c10_5d_commute` | EXACT | Closed | "Carrier/types: D105.1-D105.5. All supplied shapes and table index bounds hold. Require all admission equalities in D105.5. Supply z in Vec(d), finite Tape T and context j in Idx(c)." |
| C10.5e | `rma_c10_5e_horizon` | EXACT | Closed | "Carrier/types: D105.1-D105.5. Require all admission equalities. Supply z0 in Vec(d), initial finite Tape T0 and a supplied list J=[j_0,...,j_(L-1)] of L context indices in Idx(c), L>=0." |
| C10.5f | `rma_c10_5f_refusal` | EXACT | Closed | "Carrier/types: D105.1-D105.5. Require SEC. Supply T and mode a=mode(T). For successor/append refusal supply j in Idx(c) and k=beta[a,j]." |
| C10.5g | `rma_c10_5g_decision` | EXACT | Closed | "Carrier/types: D105.1-D105.5, supplied finite data, exact Q equality." |
| C10.5h | `rma_c10_5h_empty_image` | EXACT | Closed | "Carrier/types: D105.1-D105.5 with SEC. Supply r=0 for statement A; for statement B allow any r>=0 including rank-deficient P." |
| C10.5i | `rma_c10_5i_fixture` | EXACT | Closed | "Carrier: d=3, r=2, b=2, m=2, c=1. All entries are rational." |

Totals: EXACT 9, STRENGTHENED-HYP 0, FALSE 0, ILL-POSED 0, OVERCLAIM 0, NOT-PROVED-YET 0.

### Notes per item

- C10.5a: both fold equalities, the range of the mode in Idx(m), and the cache step
  `advance(a, read(H_k,z)) = mode(snd F_restricted(z,T,j))` when a = mode(T),
  where read(H_k,z) is the actual append. Also proved: the mode respects rational equality
  of Tape entries (`advance_leq`), which C10.5d needs because full and reduced appends are
  equal as rationals, not as representations.
- C10.5b: the equivalence SUCC(k) <-> P*A_k = Abar_k*P is proved under SEC as stated
  (it does not use SEC). Image membership of Abar_k*y is proved for every y, including y outside the image.
- C10.5c: the symmetry of D^T*H*D for rectangular D is proved directly (`sym_pull_rect`).
  Equal append lists are `leq`, which fixes length and every entry, including empty lists and zero records.
- C10.5d: the theorem states the projected successor, the next mode, the retained Tape,
  the observation pair, the branch index on both sides, and the appended list entrywise.
- C10.5e: the statement is proved for every prefix i in [0..L] as `firstn i J`.
  It includes the initial observations (i = 0), the branch agreement and the append agreement for i < L,
  and the Tape prefix first(length(T0), .) = T0 for both the reduced and the full Tape.
- C10.5f: each of S, A, L, Q gives a pair from Pair(j0) with equal P-readout,
  unequal required output, and no admissible reduced rule. The required outputs are read
  from the actual step: projected successor of `Fr`, the Tape entry at index length(T)+h of `Fr`,
  and the components of `obs` at mode(T).
  Declared formal reading (not a strengthening): a "deterministic reduced rule receiving only
  the retained triple and same context" is a function `G : Vec(r) -> mode -> Tape -> context -> output`
  that respects D01 rational equality in its Vec(r) argument. Without this, a Coq function could
  distinguish two representations of the same rational vector, which D01 excludes.
- C10.5g: the nested loops are flattened in their execution order into `tests b m F`.
  `scan` returns the first failed test and the number of tests run. Proved:
  the count is at most 1+b+SUM h_k+m+SUM length(K_a) (the length of the test list is exactly this);
  Admitted exactly when SEC and all residual equalities hold; the returned family equals the
  D105.5 construction and satisfies the C10.5d and C10.5e statements;
  InvalidSection exactly when SEC fails; a Residual result is an actual failed equality
  (not SEC, with SEC passed), carries a nonzero-entry certificate,
  and carries the C10.5f refusal witness for any T and j that select that branch or mode.
- C10.5h: Statement A is proved for r = 0 with P = O_(0,d), D = O_(d,0), N = I_d,
  SEC and SUCC automatic, the admission iff every H, C, K is zero,
  and then the empty reduced vector, zero appends of the original count (full and reduced),
  zero observations of the declared lengths, and the mode fed by those zeros.
  "it need not remain constant" is witnessed by an explicit admitted r = 0 family (`F_flip`)
  whose mode moves from 0 to 1 on a zero record. Statement B is proved for every r >= 0,
  including the one-step commuting square started at z = D*y.
- C10.5i: every displayed number is reproduced by exact Q computation:
  N = diag(0,0,1); admission (by the C10.5g algorithm and by the definition);
  Abar_0, Abar_1, Hbar_0, Hbar_1 equal the baseline quiet and loss operators (C9, k=2,
  lambda = 0 and 1/2, imported from `RMA_M03_Adaptive`); Cbar, Kbar;
  all four rows of the T0=[1] table (z_i, y_i in both runs, a_i, T_i, observations);
  branches [1,1,1] for T0=[1] and [0,0,0] for T0=[], final (1,-1), mode 0, Tape [0,0,0];
  each Statement C modification keeps the carrier, gives the stated output pairs,
  and is refused by its own residual test (`Residual (TSucc 0)`, `TApp 0 0`, `TLin 0`, `TQuad 0 0`);
  the off-diagonal form is not separated by (0,e_2) and is separated by (e_0,e_0+e_2), [0] versus [2].
  The text "The mode is 1 exactly when the last record exists and is positive" is proved for every Tape.

## 4. Scope check (O-IFP-BRIDGE)

No theorem in `RMA_C105.v` mentions an IFP source state S, the root map F(S_n,u_n,c_n,T_n),
q_IFP, O_IFP, or an autonomous branch rule. Every statement is about a supplied finite family.
No item claims the full bridge. Classification OVERCLAIM: none.

Exact wording of the named open problem in the addendum (section 5):

> ## 5. O-IFP-BRIDGE — Full IFP successor factorization
>
> Original C10.5 remains OPEN. Scope it out of the v1.0 mathematical
> closure. C10.5a-i are restricted propositions, not a proof of C10.5.

Its three obligations are named there as "O-IFP-BRIDGE.1 — Representation and admission.",
"O-IFP-BRIDGE.2 — Autonomous branch and operator generation." and
"O-IFP-BRIDGE.3 — Commuting successor and observation lemma.", with "Tier: OPEN."
This check does not change that status.

## 5. Maker fixes (wording, no change of truth value)

1. D105.2 cites "Parent: weld/M.01.v1 (transition interface only)", but section 1's list of
   "Verified canonical parent identifiers" does not include weld/M.01.v1. Add it to that list
   after a Toledo check, or cite only the listed parents. The checker did not verify any Toledo code.
2. C10.5f: state that a reduced rule is a function of the rational entries of the retained
   triple (D01 equality). This is the reading used here.
3. C10.5g: say that the loops are executed in the order SEC; for each k: SUCC(k), APP(k,0..);
   for each a: LIN(a), QUAD(a,0..). The bound and the "first false equality" claim depend on this order.
4. C10.5i Statement C: say that each modified family still meets the carrier (symmetric forms);
   the check confirms it for all five modified families.

## 6. Axiom Guardian check

All objects are finite: Q entries, explicit shapes, finite lists, structural recursion.
No limit, no continuum, no completed infinity, no probability rule, no physical law from another system.
The three-symbol sign classifier and the mode automaton are supplied declared choices (class B in the
addendum's table); the check proves statements about them and makes no claim that they are root-forced.
The fixture's third register is a mathematical coordinate only.

## Kernel computation note (2026-12-08)

RMA_C105.v uses `vm_compute` on 53 lines (the closed rational fixtures of
C10.5i and the boolean decision procedures `meqb`, `mleqb`, `veqb`, `leqb`,
`row_okb` through their `*_spec` lemmas). `native_compute` is not used. The
results are kernel-checked; `assumptions_c105` reports 9/9 "Closed under the
global context" and `coqchk` reports no axioms.
