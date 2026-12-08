# Independent Coq check: addenda M05 (C14.x) and M06 (C15.x)

Checker: independent formalization in Coq 8.20.1, exact rationals (Q)
only, on the existing base carrier (RMA_M00_Base, RMA_M00_Rank,
RMA_M01_Scalar, RMA_M02_Compose, RMA_M04_Readout, RMA_M05_Rotation).
The maker's sketches, scripts and result files were not used as
evidence. Every theorem below is proved from definitions in
`RMA_M05.v` / `RMA_M06.v`.

Inputs (SHA-256, byte-identical copies committed under docs/):

| File | SHA-256 |
|---|---|
| docs/STATEMENTS_M05_M06.md | e6287cb58c883180cd0329a64eef5a826342ad7a8a3adba40d7b36d315e6649c |
| docs/STATEMENTS_C6_6.md (merged from c6-6-check) | 890ccf65fa0d8df5d762a6a8facc7e0b66cdd7200c42770e3231b0e9f1c2ef20 |
| coq/RMA_C66.v (merged from c6-6-check; only the SPDX header line differs) | 3acc6044cea56c99b057f22160697af6e3350647287296bd63ea859bdf4c285a (round-2 input, historical; current file `9a3abe81def3a8df` after the round-3 addition of `rma_c6_6b_column_invariant`) |
| docs/STATEMENTS_C10_5.md (reconciled) | b59df56ab2d44fbb628ac1d0d5d87a8cc3e036d3a995cbacb62839cda2086133 |
| docs/STATEMENTS_ERRATA.md | 1811005540e1932c134333dfe99203f7f53e4b80c147b427832e51a7657d7f95 (first delivery, historical; current repo errata `fa2d51904ded27ea` after the class legend (pre-legend `fafa04c7378c969b`)) |

Round 2 (this revision): branch c6-6-check is merged in, bringing
`RMA_C66.v` (C6.6a-l, all Closed) with its Makefile/_CoqProject
entries and docs/STATEMENTS_C6_6.md. A new file `RMA_M05_Sat.v`
formalizes the D56.4 saturation algorithm as a fuelled Fixpoint on
Q, importing the base carrier, `RMA_M05.v` and `RMA_C66.v` (no
matrix type is redefined), and proves C14.5, C14.6A and C14.6C.

Build: `make -C coq` rebuilds all 12 files: 0 errors, 0 warnings.
`make -C coq assumptions_m0506` writes `ASSUMPTIONS_M0506.txt`:
29 theorems, 29 "Closed under the global context".
The other records are unchanged by this revision: `assumptions`
59/59, `assumptions_c105` 9/9, `assumptions_c66` 27/27 Closed.
No Admitted, admit, Axiom, Parameter or Conjecture in any of
`RMA_M05.v`, `RMA_M05_Sat.v`, `RMA_M06.v`, `RMA_C66.v`.

## Totals

| Class | Count | IDs |
|---|---|---|
| EXACT | 19 | C14.1-C14.12, C15.1-C15.7 |
| NOT-PROVED-YET | 0 | none |
| STRENGTHENED-HYP / FALSE / ILL-POSED / OVERCLAIM | 0 | none |

Per proposition ID (19 IDs): 19 EXACT. C14: 12/12 EXACT.
C15: 7/7 EXACT. Round 1 left C14.5 and C14.6 (Statements A, C)
NOT-PROVED-YET; both are now EXACT.

## Per-ID table

| ID | Theorem(s) | Class | Closed? | Carrier quote |
|---|---|---|---|---|
| C14.1 | rma_c14_1_lift_transfer | EXACT | yes | "Quadratic lift and finite composition" (D56.2 lifted transfer, T(I)=I, T(BA)=T(B)T(A), pulled-back row) |
| C14.2 | rma_c14_2_edge_intertwine | EXACT | yes | "One-edge query-space intertwining" (EDGE and OBS at the edge) |
| C14.3 | rma_c14_3_path_closure | EXACT | yes | "Closure under allowed compositions": every prefix, Z of empty path = I, concatenation |
| C14.4 | rma_c14_4_membership_refusal | EXACT | yes | "member(v,B,J) iff (v*J)*B=v" (D56.4); constructive refusal row and failing-row matrix refusal |
| C14.5 | rma_c14_5_saturation | EXACT | yes | "Statement: starting with R0 selected rows across all modes, D56.4 returns a certificate with insertions <= m*s-R0, sweeps <= m*s-R0+1, row-membership tests in edge sweeps <= length(E)*s*(m*s-R0+1)", BASIS, OBS, EDGE. The auxiliary hypotheses (C6.6e-f, C6.4) are discharged by RMA_C66.v and rank_bound, so none remains as a hypothesis. |
| C14.6 | rma_c14_6A_provenance, rma_c14_6B_span, rma_c14_6C_degenerate | EXACT (A, B, C) | yes | A: "every returned row of B_a equals w*V(path) ... with length(path)<=Nins. (Initial rows have length 0.)"; B: "w*V(path)=v*B_a, namely v=L_c[row_index,:]*Z_n"; C: "if all W_a are empty or zero then all final ranks are zero and the first sweep terminates without insertion. If E is empty, all final bases are the initial bases and one empty sweep suffices." |
| C14.7 | rma_c14_7_minimal_space, rma_c14_7_mutual, rma_c14_7_on_output | EXACT | yes | "Require a returned certificate satisfying C14.6A, BASIS and the relevant baseline rank bound." rma_c14_7_on_output now discharges that hypothesis on the actual D56.4 output via C14.6A. |
| C14.8 | rma_c14_8_combined_transfer, rma_c14_8_combined_closure, rma_c14_8_seed_identification | EXACT | yes | "x(A*z)=T'(A)*x(z); T'(B*A)=T'(B)*T'(A)"; "[e_i,-e_i for i in Idx(d)] ++ [e_i+e_j for 0<=i<j<d]" |
| C14.9 | rma_c14_9_adaptive_replay (via c14_9_generic) | EXACT (abstract C10.5 interface) | yes | "Require every actual mode/branch/next-mode triple of the supplied execution to be an edge of E." |
| C14.10 | rma_c14_10_seed_refusal | EXACT | yes | "B*lift(z)=B*lift(z')=(1,1); w*lift(A*z)=1/9; w*lift(A*z')=1" |
| C14.11 | rma_c14_11_return_classification, rma_c14_11_trivial_cases | EXACT | yes | "A(q)^n*z=z iff (q=1 and n mod 4=0) or (q=-1 and (n mod 2=0 or x=y))" |
| C14.12 | rma_c14_12_repeated_word, rma_c14_12_tape | EXACT | yes | "agreement on all d e_i is equivalent to matrix identity"; "C1.4 applies when the total appended length is positive and j>0" |
| C15.1 | rma_c15_1_primitive_counts | EXACT | yes | counted dot (t,t), matrix-vector (p*t,p*t), matrix-matrix (p*t*q,p*t*q) |
| C15.2 | rma_c15_2_direct_counts | EXACT | yes | direct output equals reference; count (10nb,10nb) |
| C15.3 | rma_c15_3_precomposed_counts | EXACT | yes | preparation (25n,24n); evaluation (b(4+r+nr), b(4+nr)); omission comparisons n(3-r) |
| C15.4 | rma_c15_4_coordinate_admission | EXACT | yes | "the omission check in C15.3 passes for the rotation word; it also passes for the full selection in the mixed word. In the first case r=2, in the second r=3." |
| C15.5 | rma_c15_5_storage_slots | EXACT | yes | input 8n+2b, outputs b(n+2), prepared D 0 / S 4+nr, meta 0 / 2r, common ints 2, tm 12n, tr 3n |
| C15.6 | rma_c15_6_bitlen, rma_c15_6_payload | EXACT | yes | bitlen(0)=0, bitlen(a)=1+bitlen(a div 2); payload additive; equal rationals give equal payload |
| C15.7 | rma_c15_7_alphabet, rma_c15_7_frozen_table | EXACT | yes | section 7.1 literal matrices; all 60 rows of the section 8 table |

Notes on the M06 rule. Each count is a theorem about a definition
(counted kernels `cdot`, `cmap`, `cmv`, `cmm`, `D_eval`, `prep`,
`S_eval`, `input_arr`, `payload`) for every n, b and word in the
stated domain, not a table lookup. The section 8 table (C15.7) is
then checked row by row against those definitions: 60 of 60 rows
match on r, preparation count, evaluation count, input / prepared /
output / meta (slots, bits), error 0, and omission-comparison
count. The table carries no comparator columns and section 9 states
"There is no comparative superiority criterion."; no "better than"
or ranking claim was found, so no OVERCLAIM.

## D56.4 formalization (RMA_M05_Sat.v)

Read against docs/STATEMENTS_M05_M06.md, section "D56.4 —
Membership and saturation". Generic over s and the transfer family
T_k; the rma_ theorems instantiate s = d(d+1)/2 and T_k = T(A_k)
(`Tk d As`, D56.2).

| D56.4 text | Coq |
|---|---|
| member(v,B,J) iff (v*J)*B=v | `member` (RMA_M05.v), decided by `memb` with `memb_spec` (iff) |
| "use the deterministic exact basis constructor of C6.6" | `construct` of RMA_C66.v; `rinv` runs it on the row list and accepts its J only if it kept every row and B*J=I checks (`meqb`) |
| "B_a is the ordered list of rows selected greedily from W_a" | `rows0 a` = the rows of `select (w a) s (Wm a)` (C6.6 greedy), provenance (empty path, row index) |
| "Obtain J_a by the certified constructor" | `cinit a`: one `construct` call on W_a per mode, checked against the selected rows |
| "R0=SUM(a,r_a_initial)" | `R0 = totn m rows0` |
| "One sweep traverses E in supplied order" | `sweep`: fold over edge indices 0..length(E)-1 |
| "take an immutable snapshot of the current rows of B_c" (also a=c) | `step_edge` reads `sR st c` once, then folds `step_row` over that list |
| "u=v*T_k; if not member(u,B_a,J_a): B_a=B_a++[u]; construct and check a new right inverse J_a; increment insertion count" | `step_row`; one membership test counted per snapshot row; one `rinv` call per insertion |
| "Otherwise the state is unchanged" | only the test counter moves |
| "After a complete sweep with no insertion, stop. Use natural fuel m*s-R0+1 sweeps." | `sat_loop fuel0`, `fuel0 = m*s-R0+1` |
| "return a diagnostic failure" | `SatFail 0` (fuel), `SatFail 1` (constructor/check), `SatFail 2` (final check) |
| "L_a=W_a*J_a, D_e=B_c*T_k*J_a. Check all BASIS, OBS and EDGE" | `Lfin`, `Dfin`, `final_check` (run inside `saturate`) |
| provenance pair (path, terminal row index), insertion records (e::path,index) | carried in each row (`prow`); never read by control flow |

Proof structure. `rinv_app`: appending a non-member to a list with a
checked right inverse makes the C6.6 greedy keep every row
(`greedy_full`, from C6.6c solver success and C14.4), so `construct`
and the check succeed. Invariant `INV`: BASIS per mode, initial rows a
prefix, total length = R0 + insertions, every row has provenance with
path length <= insertions. `rank_bound` gives r_a <= s, so
insertions <= m*s-R0. A sweep either inserts or leaves every B_a,
J_a unchanged with every snapshot row a member (`FINAL`); hence the
fuel always reaches a no-insertion sweep (`loop_ok`), and
`final_check` passes (`cert_ok`, via C14.4 Statement C).
Also proved: sweeps <= insertions+1, and each initial row stays in
place with the empty path.

Executable witness `c14_5_witness` (kernel `vm_compute`, exact Q):
d=2, one mode, self-edge with A=[[0,1],[1,0]], W_0 = row of z0^2.
Result: 2 sweeps, 1 insertion (the row of z1^2), rank 2, 3 membership
tests. The tests count is 1+2, which confirms the snapshot rule on a
self-edge: the row inserted in sweep 1 is not re-scanned in sweep 1.

## C14.9 interface note

C14.9 is proved over an abstract C10.5 interface: finite context
type, selector sel(mode,context), ordered append index lists into
W_a, and a mode advance on the ordered append values. The theorem
requires the advance to respect rational equality of the append
list; the C10.5 sign advance (order comparisons) satisfies this,
and the reconciled C10.5 text now says so for reduced rules ("a
function respecting rational equality of the retained vector").
Not done (round 1 or round 2; optional in round 2 and skipped for
time): instantiating the interface with the concrete RMA_C105.v
selector and tables. The class stays EXACT for the abstract interface
named in the C14.9 carrier. Conclusion at every prefix: same mode, y = B_a*lift(z),
reduced Tape equal entrywise to source Tape; remaining W_a rows
agree by lemma obs_entry.

## C10.5 reconciliation

`git diff` of the reconciled file against the committed
docs/STATEMENTS_C10_5.md (16 insertions, 5 deletions):

1. D105.2 parent line only: removed "weld/M.01.v1 (transition
   interface only); EQ-015/M.02.v1"; now "none in Toledo for the
   finite mode/branch construction. IDM:FOLD ...; weld/M.03.v1
   (question-relative finite-horizon readout scope only)".
   No weld/M.01 remains in the reconciled file.
2. C10.5f: deterministic reduced rule = function respecting rational
   equality of the retained vector. RMA_C105.v already refuses with
   a veq-respecting G.
3. C10.5g: loop order SEC; k ascending, SUCC(k) before APP(k,i);
   a ascending, LIN(a) before QUAD(a,i); return at first failure.
   RMA_C105.v already scans in that order and returns the first failure.
4. C10.5i: each modified family keeps the D105.1-D105.4 carrier.
   RMA_C105.v already proves the carrier for every modified family.

Verdict: wording and lineage only, no change of substance. No
RMA_C105.v theorem needed changes. A full `make -C coq` (all files,
including RMA_C105.v) passes with 0 errors and 0 warnings.

## Contamination grep

Patterns: weld/M.01, weld/S., weld/P.0, CMC/P.06, CMC/P.16,
CMC/M.19, EQ-015/P., EQ-001/P.(35|61|62|67|70-78).

| File | Hits |
|---|---|
| STATEMENTS_M05_M06.md | 0 |
| STATEMENTS_C10_5 (reconciled) | 0 |
| STATEMENTS_ERRATA.md | 1: line 75, D105.2 row, "`weld/M.01.v1` (RETIRED; prohibited as an active parent)". Retirement record, not an active parent. |

Hits in other existing repo docs (outside this addendum, not edited here):
docs/RMA.md lines 42, 137, 266; docs/CLAIM_LEDGER.md lines 60, 61,
67, 69, 70 (C9.1, C9.2, C10.1, C10.3, C10.4 parent column);
docs/STATEMENTS_v0.3.1.md line 58. All name weld/M.01.v1 as an
active parent.

## Fixes for the maker

1. C14.5 / C14.6A / C14.6C: resolved in round 2. D56.4 was already
   specified precisely; the formal definition is `saturate` in
   RMA_M05_Sat.v. The C14.5 parent line may now cite C6.6e-f as
   checked (RMA_C66.v, Closed) instead of "PROPOSAL until
   independently accepted". That is a docs edit, not done here.
2. C14.9: state in the carrier that the mode advance respects
   rational equality of the ordered append list (true for the C10.5
   sign advance; needed for a reduced rule over Q).
3. C15.4: 0<=lambda<1 is more than the admission needs. The check
   needs only k=2 and the C9 domain (1+lambda nonzero). This is not
   an error.
4. Retire weld/M.01.v1 as a parent in docs/RMA.md,
   docs/CLAIM_LEDGER.md and docs/STATEMENTS_v0.3.1.md, matching the
   errata.

## Declared choices (axiom guard)

| Construct | Class | Status |
|---|---|---|
| Logical operation counts (one add + one multiply per counted product term) | B (our finite count over a definition) | declared in D56.6 |
| bits_Q on the reduced representative, bitlen with finite fuel N.size_nat | B | proved fuel-sufficient (rma_c15_6_bitlen) |
| Comparator / runtime / hardware claims | D | none made; none checked |
| Provenance always carried in the D56.4 state (text: "Store provenance only if that witness is requested") | B (ghost field; control flow never reads it, so B_a, J_a, counts are those of the unannotated run) | declared here |
| Edge identity = index into the ordered list E (parallel edges stay distinct) | B (same convention as RMA_M05.v `legal`) | declared here |
| Mode index validity: every edge (a,k,c) has a,c < m (k needs no bound: A_k is a total family) | stated hypothesis = "all supplied shapes and edge indices valid" | C14.5 carrier |

## Source hashes and Section-free refactor (2026-12-08)

SHA-256 prefixes (sha256sum, 16 hex digits) of the Coq sources of this record:

| file | sha256 prefix |
|---|---|
| RMA_M05.v | f412f135956eb283 |
| RMA_M05_Sat.v | fe99f480a8e8443b |
| RMA_M06.v | cda6cfe133f44a38 |

`RMA_M05.v` (formerly `Section Graph`) and `RMA_M05_Sat.v` (formerly
`Section Saturation`) no longer use `Section`, `Variable` or `Hypothesis`; the
two empty `Section`/`End` shell pairs that remained after the first refactor
were deleted in a later round (no `Variable`, `Context` or `Hypothesis` was
inside them). Every definition and lemma
takes its former section variables and hypotheses as explicit binders, in the
order Coq's section discipline had generalized them. No theorem name or
statement changed: `Check` on all 29 `Theorem rma_c14_*` / `rma_c15_*`
declarations prints byte-identical types before and after (202 lines compared
with `cmp`); the same `Check` output (818 lines) was diffed byte-identical again
before and after deleting the empty shells. `make -C coq` gives 0 errors and 0 warnings;
`make assumptions_m0506` gives 29 theorems, 29 "Closed under the global context".
After the refactor no `Section`/`Variable`/`Hypothesis`/`Context` line occurs in
any `coq/*.v` file.

## Kernel computation note

`vm_compute` (Coq's bytecode reduction; `native_compute` is never used) decides
closed rational computations in the files below. Lines containing `vm_compute`
(grep over `coq/*.v`): RMA_M02_Compose.v 2, RMA_M03_Adaptive.v 3 (C10.4,
`rma_c10_4_history_sensitive`), RMA_M04_Readout.v 6 (C11 and others),
RMA_M05_Rotation.v 6, RMA_M05.v 5 (`c14_5_witness`), RMA_M05_Sat.v 1,
RMA_M06.v 2 (C15.7, `rma_c15_7_alphabet` and `table_okb`), RMA_C66.v 12,
RMA_C105.v 53. Each result is a closed `eq_refl`-style term checked by the
kernel, so it is part of the proof term, not an unchecked oracle. `Print
Assumptions` stays "Closed under the global context" for all 125 theorems, and
`coqchk` reports no axioms. The reliance is on the correctness of Coq's kernel
virtual machine, as stated in `CHECK_REPORT.md`.
