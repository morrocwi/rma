<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Retained Matrix Algebra: finite dynamics, ordered retention and sufficient readout

Yaoharee Lahtee — sole author

Version 1.1.0 (the statements and proofs are those of 1.0.1; see CHANGELOG).

## Core Epistemic Structure (CES)

Core Respondent: Yaoharee Lahtee.
Interactional Expert: None declared.
AI instruments: ChatGPT — derivation assistance and executable candidate;
Claude — independent custodian formalization and checking (124 assumption-closed primary declarations measured; revised inventory 125, export pushed; measured Coq 125/125 Closed (C66 28), coqchk no axioms, MathComp 71, Lean 20, pytest 88).

## Abstract

We define a finite rational operator consisting of a state-transition matrix
and a finite ordered list of quadratic record forms. Its composition accounts
for both sequential state evolution and the pullback of ordered records into
the initial coordinates. We distinguish equality of endpoint, aggregate
retention and ordered history; derive exact local and finite-word retention
ledgers in a declared restricted scalar Reader model; and specify certificates
for sufficient linear and quadratic readouts and finite-state quotient
admission. The framework preserves append-only Tape semantics. The executable
reference supplies exact rational diagnostics, not a proof of full IFP
realization or physical agency access. The custodian reports formal acceptance of 97 groups (124 compiled primary declarations in the audited build; revised inventory 125 after the reported C6.6b export); the mathematical constructor is CLOSED. Full IFP realization remains OPEN.

## 1. Evidence and lineage convention

The normative corrected contract is [STATEMENTS_v0.3.1.md](STATEMENTS_v0.3.1.md).
[STATEMENTS.md](STATEMENTS.md) remains frozen historical source. Corrections
are recorded in [STATEMENTS_ERRATA.md](STATEMENTS_ERRATA.md). Formal tiers
follow the [custodian report](FORMAL_ACCEPTANCE.md): 57/57 baseline groups are Th_coqc; accepted addenda add 40 groups (C6.6a–l, C10.5a–i, C14–C15). The mathematical constructor C6.6 is CLOSED; full C10.5 / O-IFP-BRIDGE remains OPEN. C8 is finite_diagnostic. See [PAPER.md](PAPER.md) and [CLAIM_LEDGER.md](CLAIM_LEDGER.md).
Local dependencies and all registry admissions remain PROPOSAL until registered.

The foundational vocabulary is Retained Difference, graph Laplacian,
and the finite transition interface. `L_R/M.20.v1`, `L_R/M.21.v1` and
`L_R/M.22.v1` establish the stated Laplacian symmetry, zero row sum and
constant-vector kernel properties, respectively; they do not derive the
RMA step. `EQ-015/M.02.v1` records the root transition interface only.
A candidate representation
must commute with the source successor and preserve required readouts
(`weld/M.02.v1`). Equivalence is relative to declared questions and finite
horizon (`weld/M.03.v1`); distinguishing required future results cannot be
collapsed (`weld/E.06.v1`). The append-only interpretation uses
`EQ-009/E.01.v1`. The historical discrete stepper reference `MQ08-stepper/P.01.v1` is lineage only; no status inherited (tier untagged). It is not an active derivational parent for the restricted scalar coefficients.
The restricted scalar formulas are from IFP ME v2.6, page 3, Reader update and
Tape append. `EQ-001/P.11.v1` is a complexification-gate entry, unverified in
the checked registry; its reference is conditional background only. It does
not license a universal rotation or damping factor.

IDM:READOUT, IDM:FOLD and IDM:DECISION are named IDM axioms, not Toledo
registry codes; they license the declared finite rational carrier, finite
composition and bounded certificate checks respectively.
The particular RMA algebra, ledger, certificate and parity identities are
NEW DERIVATION / PROPOSAL; where no exact registered parent supplies the
specific construction, parent: none in Toledo. Local RMA-C dependencies
are not Toledo identifiers. Existing mathematics is not claimed to have been
exhaustively searched. No proof tier is inherited from a parent.

## 2. Finite carrier and operator (Definitions D01–D07)

Take a supplied positive integer d. Vectors have d rational entries and
matrices have explicit finite shapes. Sym(d) is the symmetric d-by-d
rational matrices. A Tape T is a finite ordered list of rational records.
All sums and products below have finite supplied bounds. Equality is rational
entrywise equality, not equality of a particular fraction representation.

    quad(H,z) = z^T H z
    read(Hlist,z) = [quad(H_i,z) for i in list order]
    total(Hlist) = sum of H_i, with zero matrix for empty list
    pull(A,H) = A^T H A
    p = P(A,Hlist), A square, every H_i symmetric
    run(p,z,T) = (Az, T ++ read(Hlist,z))

Here ++ denotes ordered concatenation. Zero-valued records are not dropped.
The abstract carrier permits signed forms; nonnegative scalar append is a
separate result. Mathematical identity performs no append and is not a
physical tick. A scalar list is not the complete node-labelled IFP Tape.

The finite identifying seeds are all coordinate vectors e_i and all pair
sums e_i+e_j with i<j. They are mathematical witnesses, not assumptions
about an agency's measurements.

## 3. Composition and equivalence (C1, C2)

Tier: Th_coqc (custodian report; restricted statements only). See the individual proof sketches in STATEMENTS.md.
Parents: IDM:FOLD (IDM axiom, not yet in Toledo), EQ-009/E.01.v1, weld/M.03.v1, weld/E.06.v1.

Execute p=P(A,Hlist) before q=P(B,Klist):

    p star q = P(BA, Hlist ++ [A^T K_j A for j in list order])
    unit(d) = P(I_d, [])

Sequential action agrees exactly with the composed action: the endpoint
is BA z, the first list is evaluated at z, and the second at A z. Pullback
makes these the same ordered list. Associativity follows by matrix and list
associativity and the transpose product rule. Identity follows from I_d
and the empty list. Pullback preserves symmetry. A nonempty append-bearing
operator has no two-sided inverse in this carrier because append lengths
add; an invertible endpoint matrix is not an inverse of the Tape action.

For a finite word of n single-record steps, let U_0=I_d and U_i=A_i U_(i-1).
The folded endpoint is U_n and the ordered initial-coordinate forms are
J_i=U_(i-1)^T H_i U_(i-1), by finite induction.

Define E0 as equality of endpoint matrices, E1 as E0 plus equality of total
forms, and E2 as E0 plus equality of the ordered form lists. E2 implies E1
implies E0. The aggregate composition is S+A^T R A, where S and R are the
respective totals; all three equivalences are composition congruences at
fixed dimension. The converse implications fail. At d=2, interchanging
[diag(1,0),diag(0,1)] preserves E1 but not E2. With endpoint I_2, a zero
form and I_2 preserve E0 but not E1. These are abstract-carrier witnesses.

For symmetric H,K, agreement at e_i identifies diagonal entries and
agreement at e_i+e_j identifies the off-diagonal entries after subtraction
and division by 2. Together with endpoint tests at e_i and equal ordered
readout lengths, these finite witnesses identify the full operator data.
They do not identify all external labels or physical histories.

## 4. Coordinate transport (C3)

Tier: Th_coqc (custodian report; restricted statements only). Parents: IDM:READOUT (IDM axiom, not yet in Toledo), IDM:FOLD (IDM axiom, not yet in Toledo), weld/M.02.v1.

For supplied S,V with SV=VS=I_d, set z=S w and transform

    P(A,Hlist) -> P(VAS,[S^T H_i S]).

The transformed state u maps back to S u=A S w; the ordered readout values
are unchanged. Composition is preserved because SV=I_d. The round trip
using V and S returns the original operator. This is an exact algebraic
coordinate substitution, not a claimed physical gauge symmetry.

## 5. Restricted scalar Reader realization (C9)

Tier: Th_coqc (custodian report; restricted statements only). Parents: IFP ME v2.6, page 3 (declared Reader realization),
EQ-009/E.01.v1, IDM:READOUT / IDM:FOLD / IDM:DECISION (IDM axioms, not yet in Toledo). Specific scalar realization: none in Toledo.

With unit normalized mass, zero external source, supplied k and lambda,
restrict to 0<k<4 and 0<=lambda<1. Let x,y be current and previous Reader
coordinates and u the next coordinate. From the declared update:

    (1+lambda)(u-x)=(1-lambda)(x-y)-kx
    a=(2-k)/(1+lambda)
    b=-(1-lambda)/(1+lambda)
    c=b-1
    A=[[a,b],[1,0]]
    u=ax+by
    z=(x,y), z'=(u,x)
    H=lambda*[[a*a,a*c],[a*c,c*c]]
    rho=lambda*(u-y)^2
    G=[[1,(k-2)/2],[(k-2)/2,1]]

The denominator 1+lambda is positive. Substitution establishes the update;
a second successor must agree because the difference multiplied by
1+lambda is zero. H is symmetric, quad(H,z)=rho>=0. The local balance is

    quad(G,z)-quad(G,z')
       =(y-u)*(y+u+(k-2)*x)
       =lambda*(u-y)^2.

The second equality follows from the declared update. Thus H=G-A^T G A
by finite symmetric-form identification. The metric is positive on a
nonzero z, since its quadratic form equals

    (k/4)*(x+y)^2 + ((4-k)/4)*(x-y)^2.

The active matrix inverse is [[0,1],[1/b,-a/b]], with b nonzero under the
restriction. This does not undo appended records. Coefficients and scalar
sector selection are declared, not autonomously forced from the root.
C9.1–C9.7 are class K: elementary rational identity (public algebra); proved in Coq, see theorem names in docs/PAPER.md Appendix A. The ordered Tape append is RMA retention, with parent EQ-009/E.01.v1.

## 6. Finite retention ledger (C4)

Tier: Th_coqc (custodian report; restricted statements only). Parent: IDM:FOLD (IDM axiom, not yet in Toledo); exact matrix identity new.

Let each local symmetric form satisfy H_i=G_i-A_i^T G_i A_i, with supplied
symmetric G_i. Then J_i=U_(i-1)^T G_i U_(i-1)-U_i^T G_i U_i.
For the supplied finite word of n>=1 steps, summing gives

    sum J_i = G_1-U_n^T G_n U_n
              + sum(i=1..n-1) U_i^T (G_(i+1)-G_i) U_i.

The fixed-G case telescopes and extends to the empty word. It determines
the aggregate from the endpoint when the same G is used. Evaluating on z
produces the exact scalar balance between final metric value, ordered append
sum, initial metric value and the changing-metric work sum. Changing G does
not license dropping the work contribution. These are conditional finite
identities, not global conservation in the full coupled IFP system.

## 7. Sufficient readout (C5)

Tier: Th_coqc (custodian report; restricted statements only). Parents: weld/E.06.v1, weld/M.02.v1, IDM:READOUT / IDM:DECISION (IDM axioms, not yet in Toledo).

Let P be r-by-d, D d-by-r, with supplied section certificate PDP=P.
Set N=I_d-DP. Then PN=0; Pw=0 implies Nw=w; and z=DPz+Nz. For a symmetric
H, HN=0 suffices for quad(H,z)=quad(D^T H D,Pz), since the cross and residual
terms vanish. Under these hypotheses H=P^T D^T H D P also holds. A single
seed agreement alone does not establish matrix equality (see errata C5.2).

For each column w_j of N, compare (0,w_j) and (e_i,e_i+w_j). Their P-readouts
agree. Equality of their quadratic readouts gives quad(H,w_j)=0 and
2 e_i^T H w_j=0, hence HN=0. Conversely a nonzero entry of HN supplies a
finite witness: use (0,w_j) if its quadratic differs, otherwise the pair
with the nonzero component e_i. Apply formwise to reconstruct an ordered
family. For a required linear endpoint M=C A, MN=0 gives Mz=MDPz; a nonzero
column gives a refusal witness. When C=I_d and A is invertible, MN=0 implies
N=0. Finally HN=0 iff H=(HD)P, and H=LP suffices by PN=0.

These certificates concern a supplied mathematical projection. Agency access
and full future dynamics are separate obligations. Python exposes `section`,
`residual`, `quadratic_decode` and a row-span sufficiency check.

## 8. Lifted query certificates (C6)

Tier: Th_coqc (custodian report; restricted statements only). Parents: IDM:READOUT / IDM:FOLD / IDM:DECISION (IDM axioms, not yet in Toledo), weld/E.06.v1.

Use the lexicographic coordinates (i,j), 0<=i<=j<d, of size s=d(d+1)/2.
Let lift(z)[i,j]=z_i z_j, and let row(H) contain H_ii for diagonal entries
and 2H_ij for i<j. Then quad(H,z)=row(H) lift(z). Stack the ordered rows into
W. Given W=LB, reconstruct by L(B lift(z)). The same coordinate and pair-sum
seeds identify W from its values. A full certificate also checks B=RW and
BJ=I_r. A competing representation W=FE of dimension t yields
I_r=(RF)(EJ); the finite product rank bound gives r<=t (formally accepted by the custodian).
Seed agreement likewise implies W=FE. This is linear query dimension, not
minimum arbitrary encoding size or bit storage.

The reference elimination selects independent original rows and returns
checked W,B,L,R,J (including zero rank). It solves each finite linear system
with exact Fraction arithmetic and validates all three identities. For any
supplied P with certificate P=LB, B=RP, BJ=I, D=JR satisfies
PDP=L B J R P=L B=P. The implementation checks PDP=P explicitly. Mathematical algorithm correctness and termination were accepted (C6.6a–l / O02/O03, original branch 27/27 Closed); the later A4 public-column-invariant export repair is recorded below. The independent proof certifies the mathematical algorithm, not the Python interpreter. Rank conclusions are formally accepted.

## 9. Restricted rotation and query dimension (C7)

Tier: Th_coqc (custodian report; restricted statements only). Parents: IDM:FOLD (IDM axiom, not yet in Toledo), RMA-C9 (local), conditional
EQ-001/P.11.v1 background only.

At k=2, q=(1-lambda)/(1+lambda), A=[[0,-q],[1,0]], and H has only the lower
right entry lambda(q+1)^2. A^2=-qI_2 and A^4=q^2 I_2 hold for every rational q, independently of
the scalar damping restriction. At lambda=0 it is
orthogonal with A^2=-I; at lambda=1/2 it has A^2=-I/3. The value 1/3 is not
asserted universal. For a finite word with possibly different permitted
lambda_i, the positive q_i make even prefixes diagonal and odd prefixes
antidiagonal, each with its relevant entries nonzero. Every pulled-back
record form is diagonal. Thus two quadratic queries x^2,y^2 suffice. A
positive damping at an odd index occupies one diagonal direction, at an even
index the other; zero damping contributes zero. The rank is the number of
present parity directions, with rank defined as the minimum dimension
through which W factors. The custodian reports this result proved.

The mixed three-step word [(2,1/4),(2,1/2),(1,1/2)] yields coefficient rows

    [[0,0,16/25],[8/9,0,0],[2/81,-8/45,8/25]]

in coordinates [x^2,xy,y^2]. The exact determinant is -1024/10125. This is a
finite nonzero determinant witness. An explicit inverse is
[[0,9/8,0],[45/16,5/32,-45/8],[25/16,0,0]]. Both products equal I_3,
and rank=3 holds without an additional condition (custodian report).
It does not classify arbitrary IFP rotation or number-theoretic objects.

## 10. History-sensitive execution (C10)

Tier: Th_coqc (custodian report; restricted statements only). Parents: weld/M.02.v1, EQ-009/E.01.v1,
weld/E.06.v1, IDM:FOLD (IDM axiom, not yet in Toledo).

For a finite context list, a supplied deterministic selector takes the active
state, declared accessible record list and context and returns an admissible
operator of the given dimension. Execute step by step, retaining the exact
state and prior Tape. Induction gives replay by the fold of the actual
selected word; every Tape has the original prefix. Splitting a context list
and passing the exact intermediate state and Tape gives the same execution
and concatenated selected word. For z=(1,1), choosing lambda=1/2 iff the
last record exceeds zero, otherwise lambda=0, yields endpoints (-1,1) and
(-1/3,1) for T=[] and T=[1]. This refuses a state-only representation of
this particular selector. It is not a failure of full IFP. The executed
word is a trajectory representation only; full source factorization and
autonomous selection remain OPEN (C10.5).

## 11. Ordered history collision (C11)

Tier: Th_coqc (custodian report; restricted statements only). Parents: EQ-009/E.01.v1, weld/M.03.v1, weld/E.06.v1,
IDM:DECISION (IDM axiom, not yet in Toledo); local dependencies C4/C9.

Let Q0=scalar_step(2,0), L0=scalar_step(2,1/2). Fold the words
[L0,Q0,Q0,Q0] and [Q0,Q0,L0,Q0]. Both endpoints are diag(1,1/3) and both
total forms diag(0,8/9). For z=(1,1) the respective ordered outputs are
[8/9,0,0,0] and [0,0,8/9,0]. Thus E1 holds but E2 fails. No deterministic
decoder of the common endpoint-plus-aggregate representation alone can
recover both target histories. This does not imply that all physical
history differences are recorded by the scalar append.

## 12. Finite quotient admission and ordered replay (C12, C13)

Tier: Th_coqc (custodian report; restricted statements only). Parents: weld/M.02.v1, weld/M.03.v1, weld/E.06.v1,
EQ-009/E.01.v1, IDM:DECISION (IDM axiom, not yet in Toledo).

Given a finite transition table f, observation table obs, proposed labels q,
and representative indices rep with q(rep(a))=a, check equality of quotient
successors and observation rows within each fiber of q. Define quotient
transition and observation using each representative. The checked equalities
imply commuting one-step transitions and readout preservation, then finite
induction gives preservation at every supplied context prefix. A conflicting
successor or observation is a finite refusal certificate. Representative
comparisons suffice because equality is transitive.

If ordered append lists also agree within each fiber under every context,
use the representative append list. Equal initial Tapes and finite induction
then give exact ordered replay. Equal successor labels with unequal append
lists refuse ordered replay even if the endpoint-only quotient is admitted.
`admit(..., ordered=False)` explicitly constructs an observation/transition
quotient with empty appends; it is not an ordered Tape replay operator and
must not be used to erase universal records. The finite-table model is not
an autonomous full IFP realization.

## 13. Exact execution (C8)

Tier: finite_diagnostic. Parent: IDM:DECISION (IDM axiom, not yet in Toledo). Simulation: Yes, synthetic
mathematical fixtures. Frozen 2026-12-08 16:39:26 ICT.

| Fixture group | Count | Reference |
|---|---:|---|
| Scalar 4 k values, 3 damping values, 25 seeds | 300 | C8.1 |
| Two-step words and 9 seeds | 1296 | C8.2 |
| First four operators, all triples | 64 | C8.3 |
| Coordinate shear, 12 operators and 9 seeds | 108 | C8.4 |
| Fixed-metric telescope | 4 | C8.5 |
| Two-tick rotation | 3 | C8.6 |
| Readout and adaptive controls | 32 | C8.7 |
| Total | 1807 | C8.8 |

The precise parameter lists and counts are frozen in STATEMENTS.md and
C8.7 is now explicitly specified in STATEMENTS_v0.3.1.md, with all 27
expected query lists and four control outcomes. The frozen runner remains
`src/rma/check.py`. Normal and optimized execution must match. The newer
indexed suite contains additional witnesses, including 81 four-step parity
words, certificates with empty shapes, explicit refusal controls, and
coefficient identification over 27 rows and their pairs. These are not
added to or substituted for the C8 count. The historical baseline maker rerun reports 86 pytest
tests, 435/435 package statements, and 66 indexed PASS rows with C10.5 NOT RUN.
The independent integrated A4 audit reports every paper number reproduced; the current integrated re-audit reports 88 passes and 100% statement and branch coverage. See
[CLAIM_LEDGER.md](CLAIM_LEDGER.md) for test pointers. The earlier expanded
coverage run of 98% was a finding; additional tests reached 100% statement
coverage. Neither statement coverage nor the finite fixtures certify all
hypothesis mutations or universal propositions.

## 14. Declared choices and contamination guard

| Construct | Premise | Class | Status | Effect if changed |
|---|---|---|---|---|
| Finite rational matrix | finite declared coordinates | B | IDM representation | different carrier requires proof |
| Matrix products and quadratic forms | finite sums and symmetry | B | declared representation | changed output class needs new certificates |
| Ordered append | prior history not overwritten | B | inherited semantics | deleting records violates Tape contract |
| Scalar coefficients | unit mass, zero source, restricted k/lambda | B | declared choices | coupled-sector proof required |
| Metric | particular G; local ledger premise | B | derived identity in restricted model | changing G adds work |
| Invertible coordinate map | supplied two-sided inverse | B | checked hypothesis | singular map needs sufficiency certificate |
| Readout and basis | supplied projection and finite word | B | certificate proposal | physical access not implied |
| Adaptive selector/table | supplied deterministic rule or table | B | declared choice | autonomous selection remains open |
| External operator-field/automata constructions | comparison of representations | A/C | comparator credit only | not a derivational premise or judge |

No imported physical law, analytic limiting construction or completed
unbounded history is needed. No universal 1/3 or damping value is imposed.
The finite rational certificates are mathematical, not measured physics.
Axiom Guardian audit per milestone and independent semantic check remain
required. Comparator methods, if used later, must be labelled side columns
with parameter counts. Report operations, storage and exact task error; do
not claim superiority from the present results.

## 15. Closure and unresolved work

M01–M06 mathematical scope has prior formal acceptance, with the C6.6b public export repair noted below: C6.6 constructor, restricted C10.5, C14 invariant query space and C15 counted kernels are CLOSED. Full IFP factorization, autonomous coefficients, physical agency access, general-family return and number-genesis identification remain OPEN. M07 registration and M08 release acceptance remain separate gates. The integrated A4 audit reports 124/124 primary declarations Closed, coqchk no axioms, 71/71 MathComp Closed, Lean 20 declarations on the standard three axioms only, 25/25 sampled theorem fidelity, seven compiling vacuity witnesses, and every paper number reproduced. Version 1.1.0 (the statements and proofs are those of 1.0.1; see CHANGELOG). No global
mathematical priority or empirical physics result is asserted. The complete
obligation list is O01–O09 in STATEMENTS_v0.3.1.md and the per-milestone gate is
in MILESTONES.md. The maker supplies no Coq files; the custodian independently
formalizes each exact statement and records assumption-closed compilation.

### Current A4 re-audit

Independent A4 re-audit (MEASURED, reported): 13 of 17 previous FAILs now PASS; clean-clone `make all` exit 0 in 274 s; Coq 124 Closed, coqchk no axioms; MathComp 71; Lean 20; pytest 88 passed, 100% statement and branch coverage.

The independent A4 re-audit read 97/107 groups directly (all groups with formal theorems): 96 were EXACT or STRONGER and C6.6b was narrower at its public theorem boundary. The custodian reports the repair `rma_c6_6b_column_invariant` (in `coq/RMA_C66.v`, intended integrated branch `v1.0-rc`, pushed). This exports the frozen column invariant; no proposition or group count changes. Revised inventory: 125 primary declarations in 97 groups; measured clean-clone inventory before that repair: 124 Closed. The 125-declaration integrated assumptions/build rerun is measured: Coq 125/125 Closed (C66 28), coqchk no axioms, MathComp 71, Lean 20, pytest 88.
