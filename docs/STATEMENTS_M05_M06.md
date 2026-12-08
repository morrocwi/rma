<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# rma — STATEMENTS addendum M05 and M06

Author: Yaoharee Lahtee
Repository: https://github.com/morrocwi/rma
Baseline: accepted v0.3.1
Target: v1.0
Status: NEW DERIVATION / PROPOSAL

The frozen STATEMENTS.md and STATEMENTS_v0.3.1.md are not modified.
The maker supplies statements, not formal proof source. All new
propositions below are PROPOSAL until the custodian accepts the
corresponding independently compiled proof. Actual executable results
are finite_diagnostic, not Th_coqc. Internal RMA parent identifiers
remain local registry proposals even when their formal tier is accepted.

## 1. Lineage and declared scope

Sources inspected: README_BUNDLE.md, HOW-TO-USE-OUR-EQUATIONS.md,
axiom-guardian_SKILL.md, canonical registry, accepted rma v0.3.1
STATEMENTS and executable source, STATEMENTS_C6_6.md and
STATEMENTS_C10_5.md. C6.6 and C10.5 addenda remain PROPOSAL pending
custodian acceptance. Earlier baseline C7.1, C7.5 and C7.6 have the
reported independent formal acceptance, as described in the baseline.

Canonical lookup by code and relevant names confirms:

- weld/M.02.v1: commuting successor/readout admission (Definition).
- weld/M.03.v1: finite-horizon question-relative equivalence (Definition).
- weld/E.06.v1: sufficiency/noncollapse (Definition).
- EQ-009/E.01.v1: append-only record semantics (Definition).

The search of canonical names for invariant subspace, observability,
query space, Krylov and rank factorization did not identify a directly
matching mode-indexed query closure object. This is a limited name
search, not a complete duplicate audit. In particular the old
orientation parent EQ-001/P.11.v1 is untagged in the registry; this
addendum does not depend on it. IDM:READOUT, IDM:FOLD and IDM:DECISION
are named IDM axioms, not Toledo codes. Specific new constructions:
none in Toledo. The search-first mathematical comparison is M07.

The closure target here is the supplied finite rational transition
family and required queries, not the full IFP bridge. O-IFP-BRIDGE
remains outside the closed scope. No external physical law is used.
All dimension, finite mode, word and arithmetic conventions are
explicit. Arbitrary supplied finite lists are handled parametrically;
no unbounded history object is used or enumerated.

## 2. M05 shared definitions

### D56.1 — Finite operator and query carrier

Supply natural numbers d>=1, m>=1, b>=1, s=d*(d+1)/2.

    Idx(n) = [0,...,n-1]
    Vec(n) = rational columns of length n
    Row(n) = rational rows of length n
    Mat(p,q) = explicit p-by-q rational matrices
    Sym(d) = symmetric d-by-d rational matrices
    I_n = identity; O_(p,q) = zero matrix
    J(d) = [(i,j) for 0<=i<=j<d], in lexicographic order
    lift(z)[(i,j)] = z[i]*z[j]
    row(H)[(i,j)] = H[i,i] if i=j, else 2*H[i,j]
    quad(H,z) = row(H)*lift(z)
    read(Hlist,z) = [quad(H,z) for H in Hlist]
    run(P(A,Hlist),z,T) = (A*z,T ++ read(Hlist,z))
    P(A,Hlist) star P(B,Klist)
        = P(B*A,Hlist ++ [A^T*K*A for K in Klist])
    unit(d) = P(I_d,[])

The Tape is a finite ordered list of rational records, oldest first.
Concatenation ++ never deletes or reorders earlier records. Shapes
are explicit for zero-row and zero-column matrices. Empty sums are
zero, and I_0 is the unique (0,0) matrix. Matrix products use finite
sums over their common dimension. Operators are composed left first.

For each k in Idx(b) supply A_k in Mat(d,d) and optionally a finite
ordered list H_k of symmetric forms. Supply an ordered edge list E
of triples (a,k,c), where a,c in Idx(m) and k in Idx(b).
An allowed path from a is a supplied finite list of edges beginning
at a with successive target/source modes equal. An empty path is
allowed. Parallel edges are allowed and retain their list identity.
The graph is a declared set of allowed compositions, not a claim of
reachability from every rational seed. It may conservatively include
extra edges. A physical or adaptive selector must have its actual
edges covered by E before the path results can apply to it.

For each mode a supply W_a in Mat(w_a,s), w_a>=0, a finite ordered
family of required quadratic coefficient rows. For an ordered
append task include each outgoing branch's append coefficient rows
in W_a, preserving a supplied map from branch and append index to
row index. A terminal observation is another required row. The
query task may instead omit some or all append forms; such a task
does not claim reconstruction of omitted records.

Parent: RMA D01-D07, C1, C6.1; weld/M.03.v1; IDM:READOUT
(IDM axiom, not yet in Toledo).
Tier: Definition.

### D56.2 — Finite lifted transfer

For each supplied A in Mat(d,d), define T(A) in Mat(s,s) by:

    T(A)[(i,j),(h,k)] = A[i,h]*A[j,h] if h=k
                       A[i,h]*A[j,k]+A[i,k]*A[j,h] if h<k

where (i,j),(h,k) belong to J(d). The coefficient in the first
case uses the common index h=k. T_k=T(A_k).

For a supplied path e_1,...,e_n with branch labels k_1,...,k_n:

    U_0=I_d; U_i=A_(k_i)*U_(i-1)
    V_0=I_s; V_i=T_(k_i)*V_(i-1)

A required target row w at the endpoint is pulled back to w*V_n.
The path includes zero edges when n=0, in which case w*V_0=w.

Parent: RMA-C1.5, C6.1, C6.3; IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Definition.

### D56.3 — Mode-indexed invariant query certificate

For every a in Idx(m) supply r_a>=0, B_a in Mat(r_a,s),
J_a in Mat(s,r_a), L_a in Mat(w_a,r_a). For every edge e=(a,k,c)
supply D_e in Mat(r_c,r_a). Check:

    BASIS(a): B_a*J_a=I_(r_a)
    OBS(a):   W_a=L_a*B_a
    EDGE(e):  B_c*T_k=D_e*B_a

Define y_a(z)=B_a*lift(z). For a path starting in mode a_0:

    z_0=z; z_i=A_(k_i)*z_(i-1)
    y_0=B_(a_0)*lift(z); y_i=D_(e_i)*y_(i-1)
    output_i=L_(a_i)*y_i

A query-space certificate is not a linear projection of the original
vector z unless separately established. It is a linear projection
of lift(z). The lifted coordinate carrier may contain values not
realizable as lift(z) for any rational z. The reduced y carrier is
used only with an initialized valid query state in replay statements.

Parent: weld/M.02.v1; weld/E.06.v1; RMA-C6.2 and C6.4.
Tier: Definition.

### D56.4 — Membership and saturation

For an independent row list B with supplied right inverse J, define

    coords(v,B,J)=v*J
    member(v,B,J) iff (v*J)*B=v

Given any finite row list, use the deterministic exact basis
constructor of C6.6 to retain independent original rows and a checked
right inverse. This use is conditional on C6.6 completeness and
termination, or on independently supplied certificates at every
finite call. The validator alone does not discharge constructor
correctness. The finite construction below is the precise saturation
algorithm to formalize; no arbitrary choice of a basis is needed.

Initialization: B_a is the ordered list of rows selected greedily
from W_a, using exact row membership. Obtain J_a by the certified
constructor. Let R0=SUM(a,r_a_initial). Maintain a list of bases and
right inverses. One sweep traverses E in supplied order. For edge
(a,k,c), take an immutable snapshot of the current rows of B_c.
For each row v in that snapshot in list order:

    u=v*T_k
    if not member(u,B_a,J_a):
        B_a = B_a ++ [u]
        construct and check a new right inverse J_a
        increment insertion count

Otherwise the state is unchanged. Snapshot semantics apply also
when a=c. Recompute no previous rows; each inserted row is kept.
After a complete sweep with no insertion, stop. Use natural fuel
m*s-R0+1 sweeps. If fuel is exhausted without a no-insertion sweep,
return a diagnostic failure; C14.5 proves this cannot occur under
its explicit hypotheses. All scans are bounded finite loops. On
termination construct:

    L_a=W_a*J_a
    D_e=B_c*T_k*J_a

Check all BASIS, OBS and EDGE equations. Each row may carry a
provenance pair (path, terminal row index): initialize from a row of
W_a with empty path; for an insertion from edge e and target-row
provenance (path,index), record (e::path,index). Store provenance
only if that witness is requested. The current supplemental checker
checks the basis and replay, not an exported provenance list.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo); RMA-C6.6
(PROPOSAL dependency), RMA-C6.4; weld/E.06.v1.
Tier: Definition.

## 3. M05 proposition inventory

### RMA-C14.1 — Quadratic lift and finite composition

Carrier/types: D56.1-D56.2. Supply A,B in Mat(d,d), z in Vec(d),
H in Sym(d), d>=1. No invertibility is assumed.

Statement:

    lift(A*z)=T(A)*lift(z)
    T(I_d)=I_s
    T(B*A)=T(B)*T(A)
    row(A^T*H*A)=row(H)*T(A)

Proof sketch:
1. Expand each product of two entries of A*z as a finite double sum.
2. Collect diagonal and paired off-diagonal terms using J(d).
3. Apply the first identity to the identity and to B*(A*z).
4. Use C6.3 finite witness seeds to identify the resulting matrices.
5. Apply C6.1 and the quadratic pullback identity to the last equation.
6. Again use C6.3 to identify the coefficient rows.

Parent: RMA-C1.1, C2.4, C6.1, C6.3; IDM:FOLD (IDM axiom).
Tier: PROPOSAL.

### RMA-C14.2 — One-edge query-space intertwining

Carrier/types: D56.1-D56.3. Supply e=(a,k,c) in E and z in Vec(d).
Hypotheses: EDGE(e) and OBS(c), as defined above. BASIS is not
needed for the two identities themselves.

Statement:

    B_c*lift(A_k*z)=D_e*B_a*lift(z)
    W_c*lift(A_k*z)=L_c*D_e*B_a*lift(z)

Proof sketch:
1. Substitute the lift identity of C14.1.
2. Use EDGE(e) and associate finite matrix multiplication.
3. Substitute OBS(c) for the second equation.

Parent: weld/M.02.v1; RMA-C14.1, C6.2.
Tier: PROPOSAL.

### RMA-C14.3 — Closure under allowed compositions

Carrier/types: D56.1-D56.3. Supply a legal path of length n>=0,
with successive modes a_0,...,a_n; require EDGE(e_i) at every
edge, and OBS(a_i) at every prefix including i=0. Define

    Z_0=I_(r_(a_0)); Z_i=D_(e_i)*Z_(i-1)

Statement: for each i in [0,...,n],

    B_(a_i)*V_i=Z_i*B_(a_0)
    y_i=B_(a_i)*lift(z_i)
    output_i=W_(a_i)*lift(z_i)

The rectangular matrix Z_i has shape (r_(a_i),r_(a_0)), including
zero dimensions. For two compatible finite paths p,q, the transfer
of p++q is Z_q*Z_p. The empty path transfer is I_(r_(a_0)).

Proof sketch:
1. For i=0 substitute the identity matrices.
2. Multiply the prefix identity by the next edge transfer.
3. Use EDGE(e_i) and matrix associativity.
4. Apply C14.1 to the lifted source trajectory.
5. Substitute OBS at every prefix.
6. Induct on the supplied suffix length for path concatenation.

Parent: weld/M.02.v1; weld/M.03.v1; RMA-C14.2; IDM:FOLD (IDM axiom).
Tier: PROPOSAL.

### RMA-C14.4 — Exact membership, constructive refusal

Carrier/types: B in Mat(r,s), J in Mat(s,r), v in Row(s), s>=0.
Hypothesis: B*J=I_r. Let N=I_s-J*B.

Statement A: member(v,B,J) iff v*N=0, and a supplied row c
satisfying v=c*B is necessarily c=v*J.

Statement B: if v*N!=0, finite scan finds j in Idx(s) with
v*N[:,j]!=0. With h=N[:,j],

    B*h=0; v*h!=0

Therefore no supplied c in Row(r) can satisfy v=c*B.
For lifted-coordinate inputs x=0,h, the B values agree and v values
differ. This witness is not automatically a pair of physical seeds.

Statement C: for C in Mat(t,s), no matrix D with C=D*B exists if
any row v of C fails the membership test. Otherwise C=(C*J)*B.

Proof sketch:
1. Expand N and use B*J=I_r to obtain B*N=0.
2. Multiply v=c*B by J to identify c.
3. The failed equality is a nonzero entry of v*N.
4. Choose the first such column; B*h=0 and v*h!=0.
5. Any factorization through B would give v*h=0, contradiction.
6. Apply the membership identity to each row of C.

Parent: weld/E.06.v1; RMA-C5.1, C5.7, C6.4; IDM:DECISION (IDM axiom).
Tier: PROPOSAL.

### RMA-C14.5 — Saturation termination and certificate construction

Carrier/types: D56.1-D56.4. Require all supplied shapes and edge
indices valid. Explicit auxiliary hypotheses:

- The constructor on every encountered finite row list terminates,
  selects independent original rows spanning the list, and returns
  a right inverse (C6.6e-f; PROPOSAL until independently accepted).
- The finite right-inverse dimension bound C6.4 holds.
- An already independent list has a right inverse, and appending
  a row outside its span preserves independence (C6.6e).

Statement: starting with R0 selected rows across all modes, D56.4
returns a certificate with

    insertions <= m*s-R0
    sweeps <= m*s-R0+1
    row-membership tests in edge sweeps <= length(E)*s*(m*s-R0+1)
    B_a*J_a=I_(r_a)
    W_a=L_a*B_a
    B_c*T_k=D_e*B_a for every e=(a,k,c)

Bounds count only edge sweeps, not the basis constructor's own
elimination or validation operations. Initial selection calls m
constructors; there is at most one right-inverse reconstruction per
insertion in the specified algorithm. The supplemental diagnostic
may additionally call the validator/constructor while checking rows;
its actual constructor invocation count is not claimed here.

Proof sketch:
1. Each accepted insertion is outside the existing row span.
2. Thus it increases that independent list's length by exactly one.
3. A right inverse bounds each length by s; total length <=m*s.
4. Every nonfinal sweep inserts at least one row.
5. Hence the stated fuel always allows a no-insertion sweep.
6. Each edge scans at most s snapshot rows per sweep.
7. In the final sweep no list changes; every required edge row passes.
8. Initial rows span W_a and are never deleted.
9. Multiply by J_a to obtain L_a and D_e, using C14.4.

Parent: RMA-C6.4; RMA-C6.6e-f (PROPOSAL); IDM:FOLD and IDM:DECISION
(IDM axioms, not yet in Toledo).
Tier: PROPOSAL.

### RMA-C14.6 — Finite provenance and generated-space characterization

Carrier/types: D56.1-D56.4. Require the construction and hypotheses
of C14.5, including the provenance annotation. Let Nins be its
actual number of insertions. Define a row span by supplied rational
coefficient rows multiplying the finite basis; no completed set
of all words is constructed.

Statement A: every returned row of B_a equals w*V(path) for a
specified allowed path from a, terminal required row w of W at its
endpoint, with length(path)<=Nins. (Initial rows have length 0.)

Statement B: for any supplied allowed path from a ending at c,
with finite length n, and any specified row w of W_c, there exists
an explicit coefficient row v satisfying

    w*V(path)=v*B_a

namely v=L_c[row_index,:]*Z_n from C14.3.

Statement C: if all W_a are empty or zero then all final ranks are
zero and the first sweep terminates without insertion. If E is empty,
all final bases are the initial bases and one empty sweep suffices.

Proof sketch:
1. Initial selected rows are original required rows.
2. Each inserted row prepends one edge to a prior provenance path.
3. Induct over insertion events; path length grows by at most one.
4. Use C14.3 and OBS for the explicit coefficient of any supplied path.
5. Empty/zero required rows have no independent selected row.
6. With no rows to propagate, all membership tests are vacuous.
7. An empty edge list cannot cause insertion.

Parent: weld/M.03.v1; RMA-C14.3, C14.5; IDM:FOLD (IDM axiom).
Tier: PROPOSAL.

### RMA-C14.7 — Minimal invariant linear query dimension

Carrier/types: D56.1-D56.4. Require a returned certificate satisfying
C14.6A, BASIS and the relevant baseline rank bound. Supply any
competing mode-indexed linear query certificate with Q_a in
Mat(t_a,s), K_a in Mat(w_a,t_a), F_e in Mat(t_c,t_a), and

    W_a=K_a*Q_a
    Q_c*T_k=F_e*Q_a for every e=(a,k,c)

No independence of Q_a is assumed. This competitor is a mathematical
certificate, not an external standard or performance judge.

Statement: for every mode a, r_a<=t_a. There exists a constructive
factor B_a=M_a*Q_a, with M_a in Mat(r_a,t_a), obtained rowwise from
the supplied finite provenance paths using the competing decoders
and edge transfers. If another certificate satisfies the same
minimal-generation hypotheses then the respective row spaces are
equal, and their dimensions agree at every mode.

Proof sketch:
1. Each basis row has a finite path provenance by C14.6A.
2. Pull the corresponding competing decoder backward along that path.
3. Stack the resulting coefficient rows into M_a.
4. B_a=M_a*Q_a and B_a*J_a=I give M_a*(Q_a*J_a)=I.
5. The finite rank bound gives r_a<=t_a.
6. Apply the provenance argument in both directions for mutual span.

Parent: RMA-C6.4, C14.3, C14.6; weld/E.06.v1.
Tier: PROPOSAL.

Scope: minimum number of linear lifted-coordinate queries per mode
for the declared graph and required rows. No minimum nonlinear
encoding, bit storage, physical access or runtime claim follows.
A graph with extra unreachable edges can require additional rows.

### RMA-C14.8 — Linear queries and combined query tasks

Carrier/types: supply d,m,b,E as D56.1. For a purely linear task
replace s by d, lift(z) by z and T(A) by A. For a combined task use
s'=d+s, x(z)=(z,lift(z)), T'(A)=diag(A,T(A)), and supply required
coefficient rows of length s'. Use D56.3-D56.4 with these shapes.

Statement: x(A*z)=T'(A)*x(z); T'(B*A)=T'(B)*T'(A); the linear-only
versions are immediate identities. C14.2-C14.7 apply with the stated
coordinate carrier and transfer matrices, with s' or d substituted
for s in every bound. Coefficient identification on the combined
carrier, if needed from seed evaluations, uses the finite list

    [e_i,-e_i for i in Idx(d)] ++ [e_i+e_j for 0<=i<j<d]

If two combined coefficient rows agree on this list, they are equal.

Proof sketch:
1. Block multiplication and C14.1 give the transfer identities.
2. C14.2-C14.7 use only finite transfer matrices and row certificates.
3. At e_i and -e_i the difference isolates twice the linear entry.
4. Their sum isolates twice the diagonal quadratic entry.
5. At e_i+e_j subtract these identified coefficients to get the cross term.

Parent: RMA-C5.6, C6.3, C14.1-C14.7; IDM:READOUT (IDM axiom).
Tier: PROPOSAL.

### RMA-C14.9 — Ordered adaptive replay through query coordinates

Carrier/types: D56.1-D56.3; finite modes, context list and selector
of C10.5, with sign advance on ordered append values. Let each outgoing
branch k have its ordered append rows represented in W_a by a supplied
index list for that branch. Require every actual mode/branch/next-mode
triple of the supplied execution to be an edge of E. Require all
OBS and EDGE equations; initial reduced state equals B_a*lift(z),
and initial mode and Tape equal the source mode and Tape.

Statement: reduced execution selects the same branch from the same
mode/context, decodes its same ordered append list from L_a*y,
updates mode by the same ordered sign advance, and updates y via
D_e. At each prefix of the supplied finite context sequence,

    y=B_a*lift(z)
    Tape_reduced=Tape_source
    mode_reduced=mode_source
    required observation lists agree

No claim is made about omitted active state coordinates. An edge
cover for a whole declared input domain is a separate admission
certificate; including all mode pairs for each possible branch is
one conservative finite choice.

Proof sketch:
1. Equal mode/context gives equal branch.
2. OBS recovers the specified ordered append rows at the source.
3. Equal append lists preserve Tape equality and identical mode advance.
4. The chosen edge belongs to E by the coverage hypothesis.
5. C14.2 preserves the next query state.
6. Apply OBS for remaining observations and induct on the context list.

Parent: EQ-009/E.01.v1; weld/M.02.v1; RMA-C10.5a-e (PROPOSAL), C14.2.
Tier: PROPOSAL.

### RMA-C14.10 — Concrete diagonal-space noncollapse

Carrier/types: d=2; J(d)=[(0,0),(0,1),(1,1)]. Define

    B=[[1,0,0],[0,0,1]]
    A=[[2/3,-1/3],[1,0]]
    z=(1,1); z'=(1,-1)
    w=[1,0,0]

A is the scalar k=1, lambda=1/2 generator in C9.

Statement:

    B*lift(z)=B*lift(z')=(1,1)
    w*lift(A*z)=1/9
    w*lift(A*z')=1

Hence no single supplied decoder value at the common B-readout
can reproduce both next xx queries. This is a witness on actual
rational seeds, not merely an ambient lifted-coordinate refusal.

Proof sketch: evaluate both initial squares, then the first entry
of A*z and A*z'; they are 1/3 and 1. Square each entry.

Parent: weld/E.06.v1; RMA-C7.4, C9.1, C14.4.
Tier: PROPOSAL.

### RMA-C14.11 — Fixed rational rotation: exact return classification

Carrier/types: d=2, q in Q, A(q)=[[0,-q],[1,0]], supplied nonzero
z=(x,y) in Vec(2), supplied natural tick n>=1. Powers are finite
products with A^0=I. No damping parameter relation is required.

Statement:

    A(q)^n*z=z iff
        (q=1 and n mod 4=0)
        or (q=-1 and (n mod 2=0 or x=y))

For z=0 every tick returns for any q. For q=0, A^2=O_2 and
no positive tick returns a nonzero seed. The identity A^2=-q*I
is accepted baseline C7.1 and is not a new claim.

Proof sketch:
1. A^2=-q*I implies A^(2n)=(-q)^n*I by finite induction.
2. A return at n implies a return at 2n and (-q)^n=1 on a nonzero coordinate.
3. If abs(q)<1, its positive finite power is <1; if abs(q)>1, it is >1.
4. Thus abs(q)=1, so q=1 or q=-1.
5. At q=1, A^4=I and the residues 1,2,3 fix only zero over Q.
6. At q=-1, A swaps coordinates; even powers are I, odd powers are A.
7. Direct substitution proves both converse cases.

Parent: RMA-C7.1 (accepted locally, not registered); IDM:FOLD
(IDM axiom). Specific return classification: none in Toledo.
Tier: PROPOSAL.

### RMA-C14.12 — Supplied periodic word and finite return witness

Carrier/types: supplied nonempty finite word of square rational
matrices A_1,...,A_n, endpoint U_n as D56.2. Supply repetition
count j>=0, seed z, and optional finite list of checkpoints.

Statement: executing the word j times gives U_n^j*z. The repeated
word acts identically on all supplied states iff U_n^j=I_d, where
identity is certified by checking its d coordinate columns. More
precisely, agreement on all d e_i is equivalent to matrix identity;
identity then implies agreement for any supplied z. A nonzero
entry of U_n^j-I_d yields a finite coordinate refusal. If the word
contains append forms, identity of the active endpoint does not
imply empty or unchanged ordered Tape; C1.4 applies when the total
appended length is positive and j>0.

Proof sketch:
1. Induct on j using fixed-word composition.
2. Multiplication by e_i selects column i.
3. Column agreement is exactly entrywise identity.
4. A differing entry selects a differing column.
5. Concatenated append lengths add independently of endpoint identity.

Parent: RMA-C1.4, C1.5, C2.5; weld/M.03.v1; IDM:DECISION (IDM axiom).
Tier: PROPOSAL.

## 4. M05 closure boundary

The finite invariant-query-space algorithm and its certificates are
the proposed closure of the restricted supplied-family part of O05.
They do not classify every possible full IFP trajectory. C14.11
classifies fixed scalar A(q) exactly, while C14.12 gives a finite
return certificate for a supplied repeated word. Neither asserts
an unrestricted classification of periodic words in arbitrary
matrix families. Keep the following separate named open problems:

- O-M05-FULL: construct an admissible finite transition family and
  licensed query family from the full IFP successor (O-IFP-BRIDGE).
  Missing lemma: a finite edge-cover and commuting successor/readout
  representation on the declared full source domain.
- O-M05-RETURN: if an unrestricted recurrence classification for a
  supplied general matrix family is desired, the missing result is
  a complete finite certificate procedure for the specific declared
  return question and domain. No such procedure is asserted here.
- O-M05-NUMBER: identify a number-theoretic object from licensed
  retained structure and its sufficient readout. A finite nonreturn
  observation alone is not that certificate.

These are outside the proposed closed v1.0 finite-query scope.

## 5. M06 shared definitions: fixed workloads and logical counters

### D56.5 — Input and independent mathematical reference

Carrier: d=2, supplied finite word of length n>=0, supplied finite
seed batch Z of length b>=0, exact rational entries only. Each tick
has one append form. For the measured fixtures each word is drawn
from the four declared scalar generators below. A and H are
materialized as the common input. Their generation from the two
scalar coefficients is outside all three counted kernels, and is
not attributed to any one method. For each tick the reference is
calculated by the following independently executed recurrence:

    u=x+((1-lambda)*(x-y)-k*x)/(1+lambda)
    rho=lambda*(u-y)^2
    (x,y)=(u,x)
    T=T ++ [rho]

The reference output for each seed is the final (x,y) followed by
all n ordered records, with initial Tape empty. The reference is a
mathematical task specification, not a comparator, physical
measurement, or imported physical law. The reference calculation
is an audit outside every counted method. Its agreement with A,H
follows from accepted C9.1 and C9.3.

Define exact error for an output vector v and reference v_ref of
equal declared length as the finite sum of absolute component
differences. A batch error is the sum over all supplied seeds.
The acceptance condition is zero error and matching count
identities, not any ordering of resource counts.

Parent: RMA-C9.1, C9.3; IDM:DECISION (IDM axiom).
Tier: Definition.

### D56.6 — Counted dense kernels

For a list of length t define a counted dot as:

    acc=0
    for i in Idx(t):
        acc=acc+u[i]*v[i]

Its returned arithmetic counters are (t,t), ordered as
(multiplications, additions). Initial assignment to zero is not an
addition. Multiplications by zero and additions of zero count.
A matrix-vector product of shape (p,t) calls p such dots.
A product of shapes (p,t),(t,q) calls p*q such dots.
Transposition, indexing, copying and shape checks use no counted
rational additions or multiplications. Counters are natural numbers.
No rational division or subtraction occurs in the counted kernels.

This is an abstract exact rational operation count, not the count
of integer primitives inside Fraction, bit complexity, memory
allocation or elapsed time. The integer counters, zero checks and
storage measurements themselves are instrumentation outside the
counted rational arithmetic. Equality-check counts for omitted
coefficients are reported separately. All comparisons have the same
explicit task, input and output requirements.

Parent: IDM:FOLD (IDM axiom); specific count convention: none in Toledo.
Tier: Definition.

### D56.7 — Three labelled execution methods

D (comparator: direct dense step): For each seed z, in execution
order at each tick with current z and common input A,H, compute

    rho=dot(z,mv(H,z))
    z=mv(A,z)
    append rho to the output list

Return z and the list. No prepared rational coefficients are stored.

F (comparator: precomposed full quadratic coordinates): Preprocess
once per supplied word, starting with U=I_2 and no rows. At each tick:

    J=mm(mm(transpose(U),H),U)
    w=(J[0,0],2*J[0,1],J[1,1])
    append w to the prepared row list
    U=mm(A,U)

Retain final U, the n prepared rows and the three coordinate pairs
[(0,0),(0,1),(1,1)]. For each seed z compute

    end=mv(U,z)
    v=[z[i]*z[j] for (i,j) in stored coordinate pairs]
    T=[dot(w,v) for w in prepared row list]

Return end and T. This is a labelled mathematical comparator using
full quadratic coordinates; it is not an external implementation
or external accuracy standard.

S (RMA: supplied coordinate-query certificate): Same preprocessing
as F, except select a supplied distinct ordered list of r coordinate
indices from the three coordinates. Check each omitted coefficient
of every w is zero, then retain only the selected coefficients.
Retain U, n decoder rows of length r and r coordinate pairs.
Use the same evaluation formula as F, with the selected coordinates
and decoder rows. Empty selected list is permitted if all rows are
zero. The selected coordinates are a declared basis of a supplied
query coordinate subspace; not necessarily a minimal basis for the
particular finite word. In the measured rotation family the selection
is [0,2], and in the mixed family it is [0,1,2]. F is the same
algebraic evaluation with all three coordinates. Both are explicit
representations and may have identical counts.

The supplied diagonal space for S is checked by C7.3 or the omitted
coefficient checks. No elimination preprocessing is used here. The
cost of discovering a query subspace with C14.5 is not part of this
predeclared-coordinate experiment. A future experiment that invokes
that constructor must count its actual cost separately; these data
cannot establish an end-to-end cost for automatic discovery.

Parent: RMA-C1.5, C6.1, C6.2, C7.3; specific kernels: none in Toledo.
Tier: Definition.

### D56.8 — Logical storage and payload accounting

Every method retains the materialized input word (4 A entries and
4 H entries per tick), all supplied seed coordinates, prepared
parameters if any, and the complete output batch. Zero values and
repeated values still occupy distinct logical slots; no sharing,
compression of zeros, or deduplication is credited.

    input_slots=8*n+2*b
    prepared_D=0
    prepared_F_or_S=4+n*r
    output_slots=b*(n+2)
    basis_integer_slots_D=0
    basis_integer_slots_F_or_S=2*r

For F use r=3; for S use the supplied r. For D the table uses r=0
as a marker of no lifted query coordinates, not a factorization rank.
The two common integer parameters n,b are reported separately and
not added to the method-specific pair metadata. A pattern name is
fixture provenance, not stored in the counted materialized input.
The materialized word has 8n rational entries, including repeated
coefficients and symmetry duplicates: this is not a count of free
independent model parameters. Four branch types are defined for
the fixture, each with two declared scalar parameters. The actual
per-word sequence has 2n scalar parameter entries before common
materialization; they are not simultaneously stored by the kernels.

For canonical rational q=num/den, den>0 and gcd(abs(num),den)=1,
define finite payload bits

    bits_int_nonnegative(i)=max(1,bit_length(i))
    bits_Q(q)=1+bit_length(abs(num))+bit_length(den)
    bits_Q_list(V)=SUM(i in Idx(length(V)),bits_Q(V[i]))

where bit_length(0)=0 and bit_length of a positive integer is the
number of binary digits, computed by finite repeated integer
quotient by 2. The first 1 is a declared sign slot for every rational.
Basis metadata payload is the finite sum of bits_int_nonnegative
for the stored coordinate-pair indices. These are logical payload
counts, not a self-delimiting serialization or measured heap bytes.
No framing, allocation, container overhead, reference sharing, or
bit cost of rational arithmetic is inferred. Temporary storage is
not included in retained slots. To make preprocessing explicit,
its three 2-by-2 products per tick produce 12 matrix-entry results,
plus a three-entry row before selection; these are cumulative
intermediate results (some become retained coefficients), not peak
live memory. Direct evaluation produces a two-entry H*z and two
endpoint coordinates per tick; F/S evaluation produces r lift
entries and two endpoint coordinates per seed. A measured peak
live-memory/heap study would require a different freeze.

Parent: RMA-C6.2; IDM:READOUT, IDM:FOLD (IDM axioms).
Specific storage convention: none in Toledo.
Tier: Definition.

## 6. M06 proposition inventory

### RMA-C15.1 — Exact counted primitive lengths

Carrier/types: D56.6. Supply natural p,t,q>=0, compatible finite
rational vectors and explicit-shape matrices. Count every dot term
according to the declared rule, with no shortcuts.

Statement:

    dot_ops(t)=(t,t)
    mv_ops(p,t)=(p*t,p*t)
    mm_ops(p,t,q)=(p*t*q,p*t*q)

These equations also hold for zero dimensions using empty sums.

Proof sketch:
1. Each dot term contributes one multiplication and one addition.
2. Induct on the supplied list length t.
3. A matrix-vector product contains p dots of length t.
4. A matrix product contains p*q such dots.
5. Finite summation gives the displayed formulas.

Parent: IDM:FOLD (IDM axiom); specific counts: none in Toledo.
Tier: PROPOSAL.

### RMA-C15.2 — Direct kernel output and operation count

Carrier/types: D56.5-D56.7. Supply n>=0, b>=0, scalar generator
word in the C9 domain, and rational seed batch. All A,H have shape
(2,2); each step has exactly one append. Use D with the exact dot
rule, including every zero term.

Statement: every output equals the reference recurrence output;
batch error is zero. The arithmetic counts are:

    prep_D(n)=(0,0)
    eval_D(n,b)=(10*n*b,10*n*b)

Proof sketch:
1. Each H*z costs (4,4), its dot with z costs (2,2).
2. The state update costs (4,4).
3. Add the counts per tick and across the batch.
4. C9.1 and C9.3 identify the step and append with the reference.
5. Induct on the supplied word to retain exact ordered output.

Parent: RMA-C9.1, C9.3, C15.1; IDM:FOLD (IDM axiom).
Tier: PROPOSAL.

### RMA-C15.3 — Precomposed kernel output and operation count

Carrier/types: D56.5-D56.7. Supply the same finite input as C15.2.
For F set r=3; for S supply r distinct coordinate indices, 0<=r<=3,
and assume each omitted prepared coefficient is zero. Alternatively
require the finite omission check to pass. No basis-discovery
operation is included. Use the explicitly dense preprocessing and
evaluation rules of D56.7.

Statement: every output equals the reference recurrence output;
batch error is zero. For either method, parameterized by r,

    prep(n)=(25*n,24*n)
    eval(n,b,r)=(b*(4+r+n*r),b*(4+n*r))

For n=0 preprocessing contributes zero, final U=I_2 and the
specified evaluation still computes its dense state product and r
lift coordinates. S omission checking uses n*(3-r) rational
zero-comparisons, separate from arithmetic counts; F uses zero.

Proof sketch:
1. C1.5 identifies final U and pulled-back form J for each tick.
2. C6.1 evaluates the full coefficient row on lifted coordinates.
3. Zero omitted coefficients allow the selected-row dot unchanged.
4. Three 2-by-2 products cost (24,24) per tick by C15.1.
5. Doubling the off-diagonal coefficient adds one multiplication.
6. Per seed the endpoint costs (4,4), lift costs (r,0), and n
   decoder dots cost (n*r,n*r).
7. Sum over b seeds and n ticks, including empty inputs.
8. The omission loop checks each omitted index once per row.

Parent: RMA-C1.5, C6.1, C6.2, C15.1; IDM:FOLD (IDM axiom).
Tier: PROPOSAL.

### RMA-C15.4 — Declared coordinate-selection admission

Carrier/types: d=2, supplied word of n>=0 steps with k=2 and
0<=lambda_i<1. Supply selection [0,2] in the coordinate ordering
[xx,xy,yy]. For a general mixed scalar word in the C9 domain supply
selection [0,1,2].

Statement: the omission check in C15.3 passes for the rotation word;
it also passes for the full selection in the mixed word. In the
first case r=2, in the second r=3. No minimality statement follows
for a particular n or damping schedule.

Proof sketch:
1. C7.3 gives diagonal pulled-back forms for the rotation word.
2. Their off-diagonal coefficient is zero.
3. The mixed full selection omits no coefficient.
4. C15.3 applies to both admitted selections.

Parent: RMA-C7.3, C15.3.
Tier: PROPOSAL.

### RMA-C15.5 — Logical retained-slot identities

Carrier/types: D56.8. Supply n,b>=0 and method D, F or S with its
specified r. Use the materialized arrays and explicit retention
convention, not an in-place alternative representation.

Statement:

    input_slots=8*n+2*b
    output_slots=b*(n+2)
    D_prepared_slots=0
    F_or_S_prepared_slots=4+n*r
    D_basis_metadata_slots=0
    F_or_S_basis_metadata_slots=2*r
    common_integer_slots=2

The total retained rational slots are the sum of input, prepared
and output slots. For F/S with n=0 the four final U entries remain
stored. Cumulative preprocessing matrix-entry results are 12*n,
and full temporary coefficient-row entries are 3*n, for F/S. These
are separate counts, not additional retained-slot totals.

Proof sketch:
1. Each input tick contains two 2-by-2 matrices, each seed two entries.
2. Each output contains two endpoint entries and n ordered records.
3. F/S retain four final U entries and n rows of length r.
4. Each retained coordinate pair contains two integer indices.
5. Count three products of four entries and one three-entry row per tick.
6. Apply finite list length addition; no zero record is removed.

Parent: RMA-C1.4, C6.2; IDM:FOLD (IDM axiom).
Tier: PROPOSAL.

### RMA-C15.6 — Exact finite payload count recurrence

Carrier/types: D56.8, supplied finite rational arrays and canonical
integer numerator/positive-denominator representation. Define
bitlen recursively with finite natural fuel at least the input
integer for nonnegative inputs (or a proved sufficient smaller
bound), by bitlen(0)=0 and bitlen(a)=1+bitlen(a div 2) for a>0.
For positive a, a div 2<a, so finite recursion terminates.

Statement: payload([])=0 and payload(q::V)=bits_Q(q)+payload(V).
For supplied finite lists U,V,

    payload(U ++ V)=payload(U)+payload(V)

The sum of input, prepared and output payloads is the retained
rational payload count. The metadata payload is the independent
finite sum of max(1,bitlen(index)) over coordinate-pair entries.
For equal ordered arrays of canonical rationals their payload
counts agree. No claim of optimal bit representation is implied.

Proof sketch:
1. Positive integer division by 2 decreases its natural argument.
2. Define the payload by finite list recursion.
3. Induct on U to prove concatenation additivity.
4. Equality of canonical reduced numerators and denominators
   gives equality of the per-entry payload definitions.
5. Sum over the explicitly retained lists.

Parent: IDM:FOLD (IDM axiom); specific bit convention: none in Toledo.
Tier: PROPOSAL.

### RMA-C15.7 — Frozen finite workload count table

Carrier/types: D56.5-D56.8 and the explicit fixtures in section 7.
All parameters are drawn from the finite enumerations there; each
of the 60 method/workload records has an explicit input word, seed
batch, method and supplied coordinate selection.

Statement: for every row of the section 8 table, the returned
counted prep and evaluation pairs, stored rational slot counts,
canonical payload counts and coordinate metadata counts equal
the stated values; the output error is zero. Common integer slot
count is 2 for each method and omitted coefficient comparisons are
n for rotation S and zero for all other table entries. This is a
finite proposition about the stated algorithms and fixed inputs,
not a formal acceptance of the Python instrumentation. A proof
may compute the finite integer/rational definitions directly or
use C15.1-C15.6 for the symbolic counts and finite computation for
the payload values. The actual Python execution is recorded below
at tier finite_diagnostic independently of this proposition.

Proof sketch:
1. Generate each fixed word by bounded indexing into its pattern.
2. Instantiate C15.2-C15.5 at the supplied n,b,r.
3. Use C15.4 to establish the S omission checks.
4. Compute payloads by C15.6 on the finite retained arrays.
5. Compare every table entry with the resulting natural number.
6. The output identity gives zero error for every seed.

Parent: RMA-C15.1-C15.6; IDM:DECISION (IDM axiom).
Tier: PROPOSAL.

## 7. Frozen fixtures and actual measurement record

Freeze document: M05_M06_FREEZE.md. Freeze UTC:
2026-12-08T11:21:29Z, before execution. No criterion was changed
following data. All data are synthetic rational fixtures.

### 7.1 Explicit scalar input matrices

Use the following alphabet. A,H are in Mat(2,2); all entries below
are exact rational numbers. The Python diagnostic obtains them from
the accepted scalar generator. These literal values specify the
same input for independent formal computation.

    Q: k=2, lambda=0
       A=[[0,-1],[1,0]], H=[[0,0],[0,0]]
    L: k=2, lambda=1/2
       A=[[0,-1/3],[1,0]], H=[[0,0],[0,8/9]]
    R: k=2, lambda=1/4
       A=[[0,-3/5],[1,0]], H=[[0,0],[0,16/25]]
    M: k=1, lambda=1/2
       A=[[2/3,-1/3],[1,0]], H=[[2/9,-4/9],[-4/9,8/9]]

M05 fixtures use required rows X=[1,0,0], Y=[0,0,1]. The following
are observation-only query tasks; they do not require every append
record. M06 separately reconstructs the complete ordered append.

| Case | Required rows per mode | Edges in order | Expected ranks |
|---|---|---|---|
| rotation | [Y] | Q,L,R self loops | [2] |
| mixed | [Y] | Q,L,R,M self loops | [3] |
| zero | [] | Q,L,R,M self loops | [0] |
| alternating | [X] at 0; [Y] at 1 | (0,Q,1),(1,Q,0) | [1,1] |

M05 diagnostic: enumerate legal paths of lengths 0 through 4 from
every mode, and all nine seeds in {-1,0,1}^2. Require the expected
ranks, valid basis certificates, all edge and observation factors,
and exact query agreement at each prefix. The scalar return check
uses q in [-2,-1,-1/2,0,1/2,1,2], all eight nonzero seeds in the same
grid, ticks 1 through 8. The physical-seed refusal is C14.10.

Observed results (maker MEASURED; RELAYED to custodian):

| Case | Ranks | Insertions | Sweeps | Path/seed fixtures |
|---|---|---:|---:|---:|
| rotation | [2] | 1 | 2 | 1089 |
| mixed | [3] | 2 | 2 | 3069 |
| zero | [0] | 0 | 1 | 3069 |
| alternating | [1,1] | 0 | 1 | 90 |

    path/seed fixtures=7317
    scalar rotation fixtures=448
    actual-seed refusal=1

These are counted fixture cases, not counts of individual
assertions or formal proof declarations. Each query path case
contains several equality checks. The supplemental script does not
exercise the generic combined linear/quadratic carrier, actual
adaptive mode-and-Tape replay in C14.9, or all symbolic theorem
hypotheses. Their independent proof and implementation tests remain
acceptance tasks. No full IFP applicability is inferred.

### 7.2 M06 workload enumeration

Pattern rotation = [L,Q,R,Q]; pattern mixed=[L,Q,M,R]. For each
pattern and n in [0,1,4,16,64], construct the word by taking entry
pattern[i mod 4] for i in Idx(n). Batch b=1 uses seed (1,1); batch
b=9 uses all seeds (x,y) in lexicographic order with x,y in [-1,0,1].
Twenty workloads, three methods each. For every method measure the
arithmetic counters as D56.6 and inspect the actual retained array
entries for counts and payload bits. Require all outputs equal the
independent scalar recurrence and all slot/operation formulas pass.
Normal and optimized execution must emit identical JSON.

## 8. Complete measured M06 table

Method labels: D = direct dense comparator; F = full precomposed
comparator; S = RMA supplied coordinate query. For every row the
common input coefficient parameter count is 8*n rational word
entries (2*n scalar parameters before materialization), the batch
contains 2*b input coordinates, and output contains b*(n+2) entries.
The column r is the number of lifted query coordinates retained by
the chosen method (0 denotes none for D). It is not a free-model-
parameter count. Pairs below are (multiplications,additions) or
(slots,payload bits) as explicitly indicated. Method rows are
labelled measurements; no resource ordering is an acceptance gate.

| Pattern | n | b | Method | r | Prep ops | Eval ops | Input slots/bits | Prepared slots/bits | Output slots/bits | Basis metadata slots/bits | Exact error |
|---|---:|---:|---|---:|---|---|---|---|---|---|---:|
| LQRQ | 0 | 1 | D | 0 | 0/0 | 0/0 | 2/6 | 0/0 | 2/6 | 0/0 | 0 |
| LQRQ | 0 | 1 | F | 3 | 0/0 | 7/4 | 2/6 | 4/10 | 2/6 | 6/6 | 0 |
| LQRQ | 0 | 1 | S | 2 | 0/0 | 6/4 | 2/6 | 4/10 | 2/6 | 4/4 | 0 |
| LQRQ | 0 | 9 | D | 0 | 0/0 | 0/0 | 18/48 | 0/0 | 18/48 | 0/0 | 0 |
| LQRQ | 0 | 9 | F | 3 | 0/0 | 63/36 | 18/48 | 4/10 | 18/48 | 6/6 | 0 |
| LQRQ | 0 | 9 | S | 2 | 0/0 | 54/36 | 18/48 | 4/10 | 18/48 | 4/4 | 0 |
| LQRQ | 1 | 1 | D | 0 | 0/0 | 10/10 | 10/32 | 0/0 | 3/16 | 0/0 | 0 |
| LQRQ | 1 | 1 | F | 3 | 25/24 | 10/7 | 10/32 | 7/24 | 3/16 | 6/6 | 0 |
| LQRQ | 1 | 1 | S | 2 | 25/24 | 8/6 | 10/32 | 6/22 | 3/16 | 4/4 | 0 |
| LQRQ | 1 | 9 | D | 0 | 0/0 | 90/90 | 26/74 | 0/0 | 27/114 | 0/0 | 0 |
| LQRQ | 1 | 9 | F | 3 | 25/24 | 90/63 | 26/74 | 7/24 | 27/114 | 6/6 | 0 |
| LQRQ | 1 | 9 | S | 2 | 25/24 | 72/54 | 26/74 | 6/22 | 27/114 | 4/4 | 0 |
| LQRQ | 4 | 1 | D | 0 | 0/0 | 40/40 | 34/98 | 0/0 | 6/35 | 0/0 | 0 |
| LQRQ | 4 | 1 | F | 3 | 100/96 | 19/16 | 34/98 | 16/55 | 6/35 | 6/6 | 0 |
| LQRQ | 4 | 1 | S | 2 | 100/96 | 14/12 | 34/98 | 12/47 | 6/35 | 4/4 | 0 |
| LQRQ | 4 | 9 | D | 0 | 0/0 | 360/360 | 50/140 | 0/0 | 54/246 | 0/0 | 0 |
| LQRQ | 4 | 9 | F | 3 | 100/96 | 171/144 | 50/140 | 16/55 | 54/246 | 6/6 | 0 |
| LQRQ | 4 | 9 | S | 2 | 100/96 | 126/108 | 50/140 | 12/47 | 54/246 | 4/4 | 0 |
| LQRQ | 16 | 1 | D | 0 | 0/0 | 160/160 | 130/374 | 0/0 | 18/179 | 0/0 | 0 |
| LQRQ | 16 | 1 | F | 3 | 400/384 | 55/52 | 130/374 | 52/247 | 18/179 | 6/6 | 0 |
| LQRQ | 16 | 1 | S | 2 | 400/384 | 38/36 | 130/374 | 36/215 | 18/179 | 4/4 | 0 |
| LQRQ | 16 | 9 | D | 0 | 0/0 | 1440/1440 | 146/416 | 0/0 | 162/1182 | 0/0 | 0 |
| LQRQ | 16 | 9 | F | 3 | 400/384 | 495/468 | 146/416 | 52/247 | 162/1182 | 6/6 | 0 |
| LQRQ | 16 | 9 | S | 2 | 400/384 | 342/324 | 146/416 | 36/215 | 162/1182 | 4/4 | 0 |
| LQRQ | 64 | 1 | D | 0 | 0/0 | 640/640 | 514/1478 | 0/0 | 66/1589 | 0/0 | 0 |
| LQRQ | 64 | 1 | F | 3 | 1600/1536 | 199/196 | 514/1478 | 196/1849 | 66/1589 | 6/6 | 0 |
| LQRQ | 64 | 1 | S | 2 | 1600/1536 | 134/132 | 514/1478 | 132/1721 | 66/1589 | 4/4 | 0 |
| LQRQ | 64 | 9 | D | 0 | 0/0 | 5760/5760 | 530/1520 | 0/0 | 594/9930 | 0/0 | 0 |
| LQRQ | 64 | 9 | F | 3 | 1600/1536 | 1791/1764 | 530/1520 | 196/1849 | 594/9930 | 6/6 | 0 |
| LQRQ | 64 | 9 | S | 2 | 1600/1536 | 1206/1188 | 530/1520 | 132/1721 | 594/9930 | 4/4 | 0 |
| LQMR | 0 | 1 | D | 0 | 0/0 | 0/0 | 2/6 | 0/0 | 2/6 | 0/0 | 0 |
| LQMR | 0 | 1 | F | 3 | 0/0 | 7/4 | 2/6 | 4/10 | 2/6 | 6/6 | 0 |
| LQMR | 0 | 1 | S | 3 | 0/0 | 7/4 | 2/6 | 4/10 | 2/6 | 6/6 | 0 |
| LQMR | 0 | 9 | D | 0 | 0/0 | 0/0 | 18/48 | 0/0 | 18/48 | 0/0 | 0 |
| LQMR | 0 | 9 | F | 3 | 0/0 | 63/36 | 18/48 | 4/10 | 18/48 | 6/6 | 0 |
| LQMR | 0 | 9 | S | 3 | 0/0 | 63/36 | 18/48 | 4/10 | 18/48 | 6/6 | 0 |
| LQMR | 1 | 1 | D | 0 | 0/0 | 10/10 | 10/32 | 0/0 | 3/16 | 0/0 | 0 |
| LQMR | 1 | 1 | F | 3 | 25/24 | 10/7 | 10/32 | 7/24 | 3/16 | 6/6 | 0 |
| LQMR | 1 | 1 | S | 3 | 25/24 | 10/7 | 10/32 | 7/24 | 3/16 | 6/6 | 0 |
| LQMR | 1 | 9 | D | 0 | 0/0 | 90/90 | 26/74 | 0/0 | 27/114 | 0/0 | 0 |
| LQMR | 1 | 9 | F | 3 | 25/24 | 90/63 | 26/74 | 7/24 | 27/114 | 6/6 | 0 |
| LQMR | 1 | 9 | S | 3 | 25/24 | 90/63 | 26/74 | 7/24 | 27/114 | 6/6 | 0 |
| LQMR | 4 | 1 | D | 0 | 0/0 | 40/40 | 34/126 | 0/0 | 6/46 | 0/0 | 0 |
| LQMR | 4 | 1 | F | 3 | 100/96 | 19/16 | 34/126 | 16/82 | 6/46 | 6/6 | 0 |
| LQMR | 4 | 1 | S | 3 | 100/96 | 19/16 | 34/126 | 16/82 | 6/46 | 6/6 | 0 |
| LQMR | 4 | 9 | D | 0 | 0/0 | 360/360 | 50/168 | 0/0 | 54/336 | 0/0 | 0 |
| LQMR | 4 | 9 | F | 3 | 100/96 | 171/144 | 50/168 | 16/82 | 54/336 | 6/6 | 0 |
| LQMR | 4 | 9 | S | 3 | 100/96 | 171/144 | 50/168 | 16/82 | 54/336 | 6/6 | 0 |
| LQMR | 16 | 1 | D | 0 | 0/0 | 160/160 | 130/486 | 0/0 | 18/461 | 0/0 | 0 |
| LQMR | 16 | 1 | F | 3 | 400/384 | 55/52 | 130/486 | 52/832 | 18/461 | 6/6 | 0 |
| LQMR | 16 | 1 | S | 3 | 400/384 | 55/52 | 130/486 | 52/832 | 18/461 | 6/6 | 0 |
| LQMR | 16 | 9 | D | 0 | 0/0 | 1440/1440 | 146/528 | 0/0 | 162/3102 | 0/0 | 0 |
| LQMR | 16 | 9 | F | 3 | 400/384 | 495/468 | 146/528 | 52/832 | 162/3102 | 6/6 | 0 |
| LQMR | 16 | 9 | S | 3 | 400/384 | 495/468 | 146/528 | 52/832 | 162/3102 | 6/6 | 0 |
| LQMR | 64 | 1 | D | 0 | 0/0 | 640/640 | 514/1926 | 0/0 | 66/6523 | 0/0 | 0 |
| LQMR | 64 | 1 | F | 3 | 1600/1536 | 199/196 | 514/1926 | 196/11774 | 66/6523 | 6/6 | 0 |
| LQMR | 64 | 1 | S | 3 | 1600/1536 | 199/196 | 514/1926 | 196/11774 | 66/6523 | 6/6 | 0 |
| LQMR | 64 | 9 | D | 0 | 0/0 | 5760/5760 | 530/1968 | 0/0 | 594/42816 | 0/0 | 0 |
| LQMR | 64 | 9 | F | 3 | 1600/1536 | 1791/1764 | 530/1968 | 196/11774 | 594/42816 | 6/6 | 0 |
| LQMR | 64 | 9 | S | 3 | 1600/1536 | 1791/1764 | 530/1968 | 196/11774 | 594/42816 | 6/6 | 0 |

All 60 method/workload records passed the frozen count and exact
output gates. Common input and output payloads agree across methods
for each workload, as expected from identical materialized inputs
and outputs. The normal and optimized JSON outputs were byte-equal.
No operation count or storage count is promoted to Th_coqc by this
execution. C15.7 is the corresponding proposed formal fixture
statement. The table is a logical-count report, not a wall-clock,
physical measurement, or measured process-memory report.

## 9. Reproduction and acceptance inventory

Deliver the supplemental script as scripts/check_m05_m06.py and
retain the freeze and JSON as audit artifacts (with SPDX metadata
appropriate to their formats). It uses the accepted rma v0.3.1
package and Python standard library only. It is not yet an installed
public API extension. Execute from a clean accepted checkout:

    python -m pip install -e '.[dev]'
    python scripts/check_m05_m06.py > normal.json
    python -O scripts/check_m05_m06.py > optimized.json
    cmp normal.json optimized.json

Compare normal.json against M05_M06_RESULTS.json. The script raises
explicit exceptions for any failed gate, including under -O. The
script does not use floating-point arithmetic. Ruff and coverage
acceptance for the supplemental script and integration of the
algorithm into the public API have not been performed here.

| ID | Proposed formal target | Tier |
|---|---|---|
| C14.1 | rma_c14_1_lift_transfer | PROPOSAL |
| C14.2 | rma_c14_2_edge_intertwine | PROPOSAL |
| C14.3 | rma_c14_3_path_closure | PROPOSAL |
| C14.4 | rma_c14_4_membership_refusal | PROPOSAL |
| C14.5 | rma_c14_5_saturation_bound | PROPOSAL |
| C14.6 | rma_c14_6_provenance | PROPOSAL |
| C14.7 | rma_c14_7_minimal_space | PROPOSAL |
| C14.8 | rma_c14_8_combined_queries | PROPOSAL |
| C14.9 | rma_c14_9_adaptive_replay | PROPOSAL |
| C14.10 | rma_c14_10_seed_refusal | PROPOSAL |
| C14.11 | rma_c14_11_return_classification | PROPOSAL |
| C14.12 | rma_c14_12_repeated_word | PROPOSAL |
| C15.1 | rma_c15_1_primitive_counts | PROPOSAL |
| C15.2 | rma_c15_2_direct_counts | PROPOSAL |
| C15.3 | rma_c15_3_precomposed_counts | PROPOSAL |
| C15.4 | rma_c15_4_coordinate_admission | PROPOSAL |
| C15.5 | rma_c15_5_storage_slots | PROPOSAL |
| C15.6 | rma_c15_6_payload | PROPOSAL |
| C15.7 | rma_c15_7_frozen_table | PROPOSAL |

M05 pass criterion: independent acceptance of required C14
propositions, closure of the C6.6 dependency (or a clearly limited
certificate-validator scope), exact replay and refusal fixtures,
complete integration tests and lineage/Axiom Guardian acceptance.
M06 pass criterion: independent acceptance of the counting
statements, horizontal reproduction of the frozen table and exact
output checks, including preprocessing, decoder coefficients and
metadata. There is no comparative superiority criterion. Real
application data and physical agency measurement are outside the
synthetic workload scope; if required by a future application,
freeze a new workload without changing this evidence record.

## 10. Axiom Guardian declared choices

| Construct | Declared premise | Class | Status | Effect if changed |
|---|---|---|---|---|
| Quadratic lift | finite rational coefficient carrier | B | baseline-derived finite representation | other questions need their own carrier |
| Mode graph | supplied allowed finite edges | B | declared context restriction | larger graph can increase query dimension |
| Query-space saturation | independent finite row basis, exact membership | B | C6.6-dependent proposal; standard algebraic construction | incomplete constructor limits closure to validators |
| Query rank | linear factorization dimension on lifted carrier | B | declared scope, not bit storage | nonlinear readout classes change the question |
| Sign mode | supplied finite record classifier | B | inherited restricted C10.5 proposal | change classifier and edge cover |
| Rotation | supplied rational q or declared scalar generator | B | finite identity and return candidate | other generators require another certificate |
| Direct dense and full lifted methods | same finite mathematical input/task | A | labelled side-by-side counts | change implementation and refreeze counts |
| Dense counted dot | count all rational operations, including zeros | B | declared counting convention | optimized kernels have different counts |
| Logical payload | reduced numerator, denominator, declared sign slot | B | declared storage measure | actual heap/serialization requires another measure |

No physical ontology, external accuracy standard, analytic limiting
construction or unbounded history is introduced as a derivation.
Tape remains append-only. Finite query-space representation does
not itself establish licensed physical access. The standard finite
linear algebra used here must be reconciled in M07 before assigning
any originality claim. The finite invariant-space saturation is
particularly close to existing observability and invariant-subspace
constructions; no priority claim is made.

## 11. Maker handoff

C14.1-C14.12 and C15.1-C15.7 are 19 proposition groups. Some have
multiple independently checkable conclusions. The custodian may
split formal declarations without changing the statement IDs.
The M05/M06 restricted results are not yet closed. The baseline
v0.3.1 and its frozen statements are unchanged. The named full IFP
and general recurrence obligations remain open and scoped out.

Known limitations and maker choices: a finite mode graph is supplied,
query-space discovery depends on C6.6, the measurement workload
uses predeclared coordinate selections, and payload bits exclude
container overhead and temporary live-memory costs. The measurement
is exact but synthetic. No independent formal compilation or new
registry registration was performed by the maker. The errata
footer-relocation row requested by the custodian is reserved for the
next repository archive; this addendum does not edit that archive.

End of addendum.
