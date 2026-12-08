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
| docs/STATEMENTS_C10_5.md (reconciled) | b59df56ab2d44fbb628ac1d0d5d87a8cc3e036d3a995cbacb62839cda2086133 |
| docs/STATEMENTS_ERRATA.md | 1811005540e1932c134333dfe99203f7f53e4b80c147b427832e51a7657d7f95 |

Build: `make -C coq` rebuilds all 10 files: 0 errors, 0 warnings.
`make -C coq assumptions_m0506` writes `ASSUMPTIONS_M0506.txt`:
25 theorems, 25 "Closed under the global context".
No Admitted, admit, Axiom, Parameter or Conjecture in either file.

## Totals

| Class | Count | IDs |
|---|---|---|
| EXACT | 17 | C14.1, C14.2, C14.3, C14.4, C14.7, C14.8, C14.9, C14.10, C14.11, C14.12, C15.1, C15.2, C15.3, C15.4, C15.5, C15.6, C15.7 |
| NOT-PROVED-YET | 2 | C14.5; C14.6 (Statement B proved EXACT, Statements A and C not proved) |
| STRENGTHENED-HYP / FALSE / ILL-POSED / OVERCLAIM | 0 | none |

Per proposition ID (19 IDs): 17 EXACT, 2 NOT-PROVED-YET (C14.5,
C14.6, where C14.6 Statement B is proved and Statements A and C are not).

## Per-ID table

| ID | Theorem(s) | Class | Closed? | Carrier quote |
|---|---|---|---|---|
| C14.1 | rma_c14_1_lift_transfer | EXACT | yes | "Quadratic lift and finite composition" (D56.2 lifted transfer, T(I)=I, T(BA)=T(B)T(A), pulled-back row) |
| C14.2 | rma_c14_2_edge_intertwine | EXACT | yes | "One-edge query-space intertwining" (EDGE and OBS at the edge) |
| C14.3 | rma_c14_3_path_closure | EXACT | yes | "Closure under allowed compositions": every prefix, Z of empty path = I, concatenation |
| C14.4 | rma_c14_4_membership_refusal | EXACT | yes | "member(v,B,J) iff (v*J)*B=v" (D56.4); constructive refusal row and failing-row matrix refusal |
| C14.5 | none | NOT-PROVED-YET | n/a | "Statement: starting with R0 selected rows across all modes, D56.4 returns a certificate with insertions <= m*s-R0 ..." |
| C14.6 | rma_c14_6B_span (B only) | B EXACT; A, C NOT-PROVED-YET | yes (B) | A: "every returned row of B_a equals w*V(path) ... with length(path)<=Nins"; C: "the first sweep terminates without insertion" |
| C14.7 | rma_c14_7_minimal_space, rma_c14_7_mutual | EXACT | yes | "Require a returned certificate satisfying C14.6A, BASIS and the relevant baseline rank bound." C14.6A provenance enters as this stated hypothesis. |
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

## NOT-PROVED-YET: exact missing lemmas

- C14.5. Missing: a Coq definition of the D56.4 saturation
  algorithm (sweep over E with immutable snapshots, fuel m*s-R0+1)
  with the constructor as a hypothesis-carrying parameter, plus
  (i) an insertion lemma: if not member(u,B,J) then B++[u] is
  independent and gets a checked right inverse (C6.6e; owned by the
  C6.6 check, still PROPOSAL), (ii) a per-mode length bound
  length(B_a) <= s from rank_bound (C6.4), giving insertions <= m*s-R0
  and sweeps <= m*s-R0+1, (iii) the membership-test count
  length(E)*s*(m*s-R0+1), and (iv) the final-sweep lemma turning
  "no insertion" into EDGE via C14.4. C14.4 (membership/refusal) is
  proved here and is the per-row step this proof needs.
- C14.6A. Missing: provenance induction over insertion events of
  the same algorithm (each inserted row = w*V(e::path)); depends
  on the C14.5 algorithm definition. C14.7 is proved with C14.6A as
  its stated hypothesis ("Require a returned certificate satisfying
  C14.6A"), so C14.7 holds as stated and inherits this dependency
  for use on actual algorithm output.
- C14.6C. Missing: the same algorithm definition; the statement is
  about its first sweep.

## C14.9 interface note

C14.9 is proved over an abstract C10.5 interface: finite context
type, selector sel(mode,context), ordered append index lists into
W_a, and a mode advance on the ordered append values. The theorem
requires the advance to respect rational equality of the append
list; the C10.5 sign advance (order comparisons) satisfies this,
and the reconciled C10.5 text now says so for reduced rules ("a
function respecting rational equality of the retained vector").
Not done: instantiating the interface with the concrete RMA_C105.v
tables. Conclusion at every prefix: same mode, y = B_a*lift(z),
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

1. C14.5 / C14.6A / C14.6C: supply the algorithm as a formal
   definition (or accept these as PROPOSAL until the C6.6 check
   closes). The text depends on "C6.6e-f; PROPOSAL until
   independently accepted".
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
