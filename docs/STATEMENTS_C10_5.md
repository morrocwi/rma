<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# rma — STATEMENTS addendum C10.5: restricted adaptive-field closure

Author: Yaoharee Lahtee
Repository: https://github.com/morrocwi/rma
Baseline: accepted v0.3.1
Milestones: M03, M04
Status: NEW DERIVATION / PROPOSAL

This addendum leaves STATEMENTS.md and STATEMENTS_v0.3.1.md unchanged.
The custodian independently formalizes all propositions. No new claim
inherits a formal tier from an accepted dependency. Internal RMA IDs
remain registry proposals even when independently accepted as Th_coqc.

The restricted closure here is a constructive admission certificate
for a supplied finite family of RMA operators, with finite-mode
history dependence and a rational state reduction. It is not a claim
that the full IFP successor has such a representation. Original C10.5
is retained as the named open problem O-IFP-BRIDGE below.

## 1. Source and lineage

Inspected sources: accepted v0.3.1 statement contract, C1, C5, C10,
C12 and C13; src/rma/field.py; src/rma/quotient.py;
src/rma/certificates.py; canonical Toledo registry; equation guide;
axiom-guardian; C6.6 addendum (not yet formally accepted).

Verified canonical parent identifiers and their relevant scope:

- weld/M.02.v1: commuting domain successor and readout condition.
- weld/M.03.v1: question-relative finite-horizon equivalence.
- weld/E.06.v1: sufficiency and noncollapse.
- EQ-015/M.01.v1: retained root state, including Tape.
- EQ-015/M.02.v1: root transition interface.
- EQ-009/E.01.v1: append-only record semantics only.

These identifiers license the admission question and the inherited
root interface. They do not supply the proposed mode machine,
projection, matrix family or branch table. The latter are declared
finite representations, not root-forced choices. IDM:READOUT,
IDM:FOLD and IDM:DECISION name IDM axioms, not Toledo codes.
Specific restricted construction: none in Toledo.

C12-C13 already establish finite table quotient admission and
ordered replay. The delta here is that the active state has a supplied
finite rational vector shape, not an enumerated finite state table;
finite matrix residual tests certify the successor and readouts for
arbitrary supplied rational seeds. The mode and context carriers are
finite enumerations. This is a candidate synthesis of finite linear
quotients and deterministic finite-state output processing, not a
priority claim. Detailed duplicate audit belongs to M07.

## 2. Shared definitions

### D105.1 — Finite shapes and ordered operators

Supply d>=1, r>=0, b>=1, m>=1, c>=1, all natural numbers.

    Idx(n) = [0,...,n-1]
    Vec(n) = rational columns of length n
    Mat(p,q) = explicit p-by-q rational matrices
    Sym(d) = {H in Mat(d,d) | H^T=H}
    Tape = finite ordered lists of rational entries
    I_n = n-by-n identity
    O_(p,q) = p-by-q zero matrix

The braces above describe a type condition on a supplied matrix,
not an enumeration of all rational matrices. Equality is rational
entrywise equality. Shape information is retained for empty matrices.
I_0 is the unique 0-by-0 matrix. Products and sums use the finite
index rules of baseline D02. Empty sums are zero.

For each branch k in Idx(b), supply:

    A_k in Mat(d,d)
    H_k = [H_(k,0),...,H_(k,h_k-1)]
    H_(k,i) in Sym(d) for i in Idx(h_k)
    h_k >= 0
    op_k = P(A_k,H_k)

Here P(A,H) is the baseline operator constructor, not a projection.
Define:

    quad(H,z) = SUM(i in Idx(d),
                    SUM(j in Idx(d), z[i]*H[i,j]*z[j]))
    read(Hlist,z) = [quad(H,z) for H in Hlist]
    run(op_k,z,T) = (A_k*z,T ++ read(H_k,z))

The original composition and identity remain:

    P(A,H) star P(B,K) = P(B*A,H ++ [A^T*K_j*A for K_j in K])
    unit(d) = P(I_d,[])

Order is left operand first. Tape is append-only; zero entries and
empty append lists are distinguished. No positivity is assumed in
this unrestricted mathematical family. Any required physical
admissibility is an additional obligation on a physical realization.

Parent: EQ-009/E.01.v1; baseline D01-D05.
Tier: Definition.

### D105.2 — Finite history mode and branch selection

Supply an initial mode m0 in Idx(m), and finite tables:

    delta : Idx(m) x Idx(3) -> Idx(m)
    beta  : Idx(m) x Idx(c) -> Idx(b)

Define the three-symbol readout of a rational value:

    sig(x) = 0 if x<0
             1 if x=0
             2 if x>0

The mode update is a finite recursive definition on a supplied list:

    advance(a,[]) = a
    advance(a,x::xs) = advance(delta[a,sig(x)],xs)
    mode(T) = advance(m0,T)

The sign alphabet is a declared choice. No probability, continuum
or physical access rule is introduced by it. Other finite record
classifiers require their own specification. The order of signs is
the order of original Tape entries; zero entries are not skipped.

The full restricted mathematical source step is:

    k = beta[mode(T),j]
    v = read(H_k,z)
    F_restricted(z,T,j) = (A_k*z,T ++ v)

for a supplied z in Vec(d), Tape T and context j in Idx(c).

An implementation may cache the mode a=mode(T); its invariant must
hold initially and after every append. The mode is not inferred from
physical access. The entire Tape remains retained, even when the
selector uses only the mode as working information.

Parent: none in Toledo for the finite mode/branch construction.
IDM:FOLD (IDM axiom, not yet in Toledo); weld/M.03.v1
(question-relative finite-horizon readout scope only).
Tier: Definition.

### D105.3 — Projection and section

Supply P in Mat(r,d), D in Mat(d,r). P here denotes the projection
matrix, not the operator constructor. Define:

    P*D*P = P                    # required section certificate
    N = I_d-D*P
    image_member(y) iff P*D*y=y   # y in Vec(r)
    q(z,T) = (P*z,mode(T),T)

Define the working projection q_work(z,T)=(P*z,mode(T)). It does not
replace the retained Tape. The q above explicitly carries the same
Tape as an external append-only output ledger, not as an input to
branch selection after initialization.

Parent: weld/M.02.v1; baseline C5.1.
Tier: Definition.

### D105.4 — Required observations

For every a in Idx(m), supply:

    C_a in Mat(o_a,d), o_a>=0
    K_a = finite ordered list of matrices in Sym(d)
    obs(z,a) = (C_a*z,read(K_a,z))

The observation family is evaluated at each prefix including the
initial and final states. Its shape may depend on a. It is declared
before execution; no claim is made about unlisted questions.

Parent: weld/M.03.v1; weld/E.06.v1.
Tier: Definition.

### D105.5 — Finite admission conditions and reduced operators

Check the following finite matrix equalities:

    SEC: P*D*P=P
    SUCC(k): P*A_k*N=O_(r,d)
    APP(k,i): H_(k,i)*N=O_(d,d)
    LIN(a): C_a*N=O_(o_a,d)
    QUAD(a,i): K_(a,i)*N=O_(d,d)

SUCC and APP are checked for every k in Idx(b) and every indicated
form index. LIN and QUAD are checked for each a in Idx(m) and each
indicated form index. Checking unused branches is conservative.

Construct the reduced matrices:

    Abar_k = P*A_k*D
    Hbar_(k,i) = D^T*H_(k,i)*D
    Cbar_a = C_a*D
    Kbar_(a,i) = D^T*K_(a,i)*D

Use Hbar_k and Kbar_a in their original list orders.
For y in Vec(r), a in Idx(m), Tape T and j in Idx(c), define:

    k = beta[a,j]
    vbar = read(Hbar_k,y)    # use dimension r, empty sum allowed
    Fbar(y,a,T,j) = (Abar_k*y,advance(a,vbar),T ++ vbar)
    obsbar(y,a) = (Cbar_a*y,read(Kbar_a,y))

Fbar is a finite adaptive family, not one global linear operator.
The case r=0 is a zero-dimensional active carrier with mode and
Tape still present. It does not identify zero with absence of a
record. The existing public Operator class requires d>=1; formal
r=0 reduction is specified using explicit shapes, not that class.

Parent: weld/M.02.v1; weld/E.06.v1; baseline C5.1-C5.7.
Specific family admission construction: none in Toledo.
Tier: Definition.

## 3. Proposition inventory

### RMA-C10.5a — History-mode fold and cache invariant

Carrier/types: D105.1-D105.2. Supply a in Idx(m) and finite rational
lists U,V. The mode tables are total on their declared finite indices.

Statement:

    advance(a,U ++ V)=advance(advance(a,U),V)
    mode(U ++ V)=advance(mode(U),V)

For supplied z,T,j, let v be the actual append from F_restricted.
If a=mode(T), then advance(a,v)=mode(T ++ v).

Proof sketch:
1. Induct over the supplied list U.
2. For U=[], both sides equal advance(a,V).
3. For x::xs, unfold advance once and apply the induction hypothesis
   with initial mode delta[a,sig(x)].
4. Substitute a=m0 to obtain the second equality.
5. Substitute U=T and V=v to prove cache preservation.

Parent: EQ-009/E.01.v1; IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: PROPOSAL.

### RMA-C10.5b — Successor intertwining and image invariance

Carrier/types: D105.1-D105.5. Supply branch k in Idx(b), z in Vec(d),
y in Vec(r). Require SEC and SUCC(k). No injectivity or full row rank
of P is assumed.

Statement:

    P*N=O_(r,d)
    P*A_k=Abar_k*P
    P*(A_k*z)=Abar_k*(P*z)
    image_member(P*z)
    image_member(Abar_k*y)

The last identity holds even for supplied y outside the image.
The matrix intertwining is equivalent to SUCC(k) by definition of N.

Proof sketch:
1. SEC implies P*N=P-P*D*P=0 and P*D*(P*z)=P*z.
2. Expand SUCC(k) as P*A_k-P*A_k*D*P=0.
3. Substitute Abar_k=P*A_k*D.
4. Right-multiply the resulting equality by z.
5. Abar_k*y=P*(A_k*(D*y)), which is an image member by step 1.
6. The reverse equivalence follows by expanding N.

Parent: weld/M.02.v1; baseline C5.1, C5.6.
Tier: PROPOSAL.

### RMA-C10.5c — Ordered append and observation reconstruction

Carrier/types: D105.1-D105.5. Supply z in Vec(d), branch k and mode a.
Require SEC, APP(k,i) for each i in Idx(h_k), LIN(a), and QUAD(a,i)
for every index i of K_a.

Statement:

    Hbar_(k,i) in Sym(r) for each i in Idx(h_k)
    Kbar_(a,i) in Sym(r) for each index i of K_a
    read(H_k,z)=read(Hbar_k,P*z)
    obs(z,a)=obsbar(P*z,a)

The append lists have equal length and equal entries at every index.
This includes the empty list and records whose value is zero.

Proof sketch:
1. Symmetry is preserved by pullback, baseline C1.6.
2. Decompose z=D*P*z+N*z by baseline C5.1.
3. APP and QUAD annihilate residual terms on both sides of each
   symmetric quadratic form, by baseline C5.2.
4. Evaluate the equalities in original list order.
5. LIN removes the residual from C_a*z.
6. Pair the linear and ordered quadratic observations.

Parent: weld/E.06.v1; EQ-009/E.01.v1; baseline C5.2, C5.5, C5.6.
Tier: PROPOSAL.

### RMA-C10.5d — Restricted commuting successor and readout certificate

Carrier/types: D105.1-D105.5. All supplied shapes and table index
bounds hold. Require all admission equalities in D105.5. Supply
z in Vec(d), finite Tape T and context j in Idx(c).

Statement:

    q(F_restricted(z,T,j))=Fbar(q(z,T),j)
    obs(z,mode(T))=obsbar(P*z,mode(T))

Here Fbar(q(z,T),j) unpacks the triple in D105.3. In addition the
branch index on both sides is beta[mode(T),j], and the appended
ordered record list is equal entrywise, not just in aggregate.

Proof sketch:
1. Both steps start with the same mode and supplied context.
2. Thus they select the same branch k.
3. Apply C10.5b to identify the projected successor.
4. Apply C10.5c to identify the ordered append v.
5. Both append v to the same Tape.
6. Apply C10.5a to identify the next mode.
7. The observation equality follows from C10.5c.

Parent: weld/M.02.v1; weld/E.06.v1; C10.5a-C10.5c (local proposals).
Tier: PROPOSAL.

### RMA-C10.5e — Finite-horizon adaptive replay

Carrier/types: D105.1-D105.5. Require all admission equalities.
Supply z0 in Vec(d), initial finite Tape T0 and a supplied list
J=[j_0,...,j_(L-1)] of L context indices in Idx(c), L>=0.

Define the full execution and reduced execution by finite recursion:

    (z_(i+1),T_(i+1))=F_restricted(z_i,T_i,j_i)
    (y_0,a_0,U_0)=q(z0,T0)
    (y_(i+1),a_(i+1),U_(i+1))=Fbar(y_i,a_i,U_i,j_i)

for i in Idx(L). The full branch at i is beta[mode(T_i),j_i].
The reduced branch is beta[a_i,j_i].

Statement: for each i in [0,...,L],

    y_i=P*z_i
    a_i=mode(T_i)
    U_i=T_i
    image_member(y_i)
    obs(z_i,mode(T_i))=obsbar(y_i,a_i)
    first(length(T0),U_i)=T0

For i in Idx(L) the branch indices and appended lists agree.
The L=0 case includes the initial observations and no append.

Proof sketch:
1. The initial triple is q(z0,T0).
2. Its image membership follows from SEC.
3. Induct over the supplied finite context list.
4. Apply C10.5d at each step.
5. The observation equality holds at every prefix by C10.5c.
6. Baseline C10.2 preserves the initial Tape prefix.

Parent: weld/M.02.v1; weld/M.03.v1; EQ-009/E.01.v1;
C10.5d (local proposal).
Tier: PROPOSAL.

### RMA-C10.5f — Finite refusal certificates on admissible input fibers

Carrier/types: D105.1-D105.5. Require SEC. Supply T and mode
 a=mode(T). For successor/append refusal supply j in Idx(c) and
 k=beta[a,j]. A supplied vector is admissible for this restricted
 mathematical source with any such T; no physical reachability is
 assumed. Let w_j0 denote column j0 of N for j0 in Idx(d).

Define the finite pair family for each such column:

    Pair(j0) = [(0_d,w_j0)]
               ++ [(e_i,e_i+w_j0) for i in Idx(d)]

Each pair has equal P-readout by SEC and the same T and mode.
Consider the following separate hypotheses:

    S: P*A_k*N != O_(r,d)
    A: H_(k,h)*N != O_(d,d) for supplied h in Idx(h_k)
    L: C_a*N != O_(o_a,d)
    Q: K_(a,h)*N != O_(d,d) for supplied valid form index h

Statement:
Under S, a column j0 witnesses distinct projected successors for
(0_d,w_j0). Under A, a pair from Pair(j0) for some j0 witnesses
unequal ordered append values at index h. Under L, a column j0
witnesses unequal linear observations for (0_d,w_j0). Under Q,
a pair from Pair(j0) witnesses unequal quadratic observations at h.
All pairs have identical q_work and identical prior Tape.
Consequently no deterministic reduced successor/append/observation
rule receiving only the retained triple and same context can satisfy
the respective required equality on both witness inputs. Here a
deterministic reduced rule is a function respecting rational equality
of the retained vector, with the same mode, ordered Tape and context.

Proof sketch:
1. SEC implies P*N=0, so P*w_j0=0 for each column.
2. A nonzero linear residual has a nonzero column, giving the pair
   (0_d,w_j0) and the unequal linear values.
3. For a quadratic residual choose a nonzero column H*w_j0.
4. If quad(H,w_j0)!=0, use the zero/column pair.
5. Otherwise choose nonzero component i of H*w_j0; the pair
   (e_i,e_i+w_j0) has difference 2*(H*w_j0)[i].
6. The record or observation list differs at the specified index.
7. Identical reduced inputs cannot yield two distinct required outputs.

Parent: weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo);
baseline C5.4, C5.6, C13.3.
Tier: PROPOSAL.

Scope: a residual failure in a branch not selected by any admitted
mode/context is a failed conservative admission check, not a witness
against the actual restricted execution. A witness T with a=mode(T)
and a context selecting the branch are required for that inference.
The same warning applies if the input carrier is subsequently narrowed
to a subset of vector seeds.

### RMA-C10.5g — Finite admission decision and termination

Carrier/types: D105.1-D105.5, supplied finite data, exact Q equality.
The algorithm is defined as nested structural recursion over finite
index lists, not an unbounded search:

    if SEC fails: return InvalidSection
    for k in Idx(b):
        if SUCC(k) fails: return Residual("successor",k)
        for i in Idx(h_k):
            if APP(k,i) fails: return Residual("append",k,i)
    for a in Idx(m):
        if LIN(a) fails: return Residual("linear",a)
        for i in Idx(length(K_a)):
            if QUAD(a,i) fails: return Residual("quadratic",a,i)
    return Admitted(Abar,Hbar,Cbar,Kbar,delta,beta,m0)

Loop order is SEC first; then k in ascending order, SUCC(k) before
APP(k,i) with i ascending; then a in ascending order, LIN(a) before
QUAD(a,i) with i ascending. Return at the first failed equality.
In each matrix equality scan use row-major order on its explicit shape.
On residual failure a nonzero entry can be retained as an additional
certificate; no division or tolerance is used. InvalidSection is a
rejection of the supplied section, not of every possible section or P.

Statement:
The algorithm terminates after at most

    1+b+SUM(k in Idx(b),h_k)+m+SUM(a in Idx(m),length(K_a))

matrix equality tests. Admitted is returned exactly when SEC and all
specified residual equalities hold. Its returned family satisfies
C10.5d and C10.5e. Residual returns an actual failed equality.
An encountered applicable failed equality with the hypotheses of
C10.5f has the corresponding finite refusal witness.

Proof sketch:
1. Each loop consumes one element of a supplied finite index list.
2. The displayed sum counts the maximum number of equality tests.
3. Entrywise rational equality is decidable on each finite matrix.
4. Induct over the flattened list of tests: success checks every
   equality, failure identifies the first false equality.
5. The constructed matrices are the definitions in D105.5.
6. Apply C10.5d-e on success and C10.5f on applicable failure.

Parent: IDM:DECISION and IDM:FOLD (IDM axioms, not yet in Toledo);
weld/M.02.v1; C10.5d-C10.5f (local proposals).
Tier: PROPOSAL.

The bound counts matrix equality tests only, not arithmetic, memory,
or bit complexity. M06 will specify separate counting conventions.

### RMA-C10.5h — Zero-dimensional reduction and rank-deficient boundary

Carrier/types: D105.1-D105.5 with SEC. Supply r=0 for statement A;
for statement B allow any r>=0 including rank-deficient P.

Statement A:

    P=O_(0,d), D=O_(d,0), N=I_d

The complete residual conditions hold exactly when every H_(k,i),
every C_a, and every K_(a,i) is the zero matrix of its specified shape.
SUCC is automatic. Under these conditions every reduced active
vector is the empty vector, every append value is zero, the number
and order of append entries are preserved, and observations equal
zero lists of the declared lengths. Mode evolves by feeding those
zero entries to delta in order; it need not remain constant.

Statement B:
For an admitted family and supplied y with P*D*y=y, z=D*y satisfies
P*z=y. The reduced next active vector is an image member. Thus no
surjectivity assumption on P is needed for replay on its image.

Proof sketch:
1. Explicit zero shapes force P,D as stated; D*P is zero.
2. With N=I_d, each form/readout annihilation equals its own zero test.
3. SUCC has zero rows and hence is automatic.
4. The finite empty-sum convention gives zero quadratic values.
5. List mapping retains the number of forms, including zero values.
6. For B substitute z=D*y; image membership is the given equality.
7. Use C10.5b for the next active vector.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo);
baseline C5.1; C10.5b (local proposal).
Tier: PROPOSAL.

## 4. Explicit finite witnesses (C10.5i)

### RMA-C10.5i — Nontrivial admitted adaptive reduction and refusals

Carrier: d=3, r=2, b=2, m=2, c=1. All entries are rational.
Supply:

    P=[[1,0,0],[0,1,0]]
    D=[[1,0],[0,1],[0,0]]
    N=diag(0,0,1)
    m0=0
    delta=[[0,0,1],[0,0,1]]
    beta=[[0],[1]]
    A_0=[[0,-1,0],[1,0,0],[1,0,1]]
    A_1=[[0,-1/3,0],[1,0,0],[1,0,1]]
    H_0=[O_(3,3)]
    H_1=[diag(0,8/9,0)]
    C_0=C_1=[[0,1,0]]
    K_0=K_1=[diag(1,0,0)]

The active top-left blocks and append forms use baseline C9 with
k=2 and lambda=0 or 1/2; the third coordinate is an additional
mathematical register with declared update, not a physical sector.
The mode is 1 exactly when the last record exists and is positive.
The empty Tape and zero last entry give mode 0.

Statement A:
All D105.5 admission equalities hold. Abar_0 and Abar_1 equal the
baseline quiet and loss endpoint matrices; Hbar_0=[O_(2,2)] and
Hbar_1=[diag(0,8/9)]. Cbar_0=Cbar_1=[[0,1]] and
Kbar_0=Kbar_1=[diag(1,0)].

Statement B:
Supply z0=(1,1,5), T0=[1], J=[0,0,0]. Then the expected full states,
projected states, modes and Tape entries at prefixes are:

    i   z_i                y_i          a_i  T_i
    0   (1,1,5)            (1,1)        1    [1]
    1   (-1/3,1,6)         (-1/3,1)     1    [1,8/9]
    2   (-1/3,-1/3,17/3)   (-1/3,-1/3)  1    [1,8/9,8/9]
    3   (1/9,-1/3,16/3)    (1/9,-1/3)   1    [1,8/9,8/9,8/81]

The required observations at prefixes are respectively:

    ([1],[1]), ([1],[1/9]), ([-1/3],[1/9]), ([-1/3],[1/81])

For the same seed and J but T0=[], the branch indices are [0,0,0],
final projected state is (1,-1), final mode is 0 and final Tape is
[0,0,0]. Thus history can alter the selected branch while the
mathematical state reduction remains sufficient.

Statement C:
Modify one object at a time, retaining the rest of Statement A.
Each modified family, including the off-diagonal append alternative
below, still satisfies the carrier conditions of D105.1-D105.4:
finite shapes, rational entries, symmetric quadratic forms, valid
mode and context tables, and the supplied section certificate.
The admission residual equalities in D105.5 are the tests under
examination, not additional carrier conditions. The modifications are:

    successor: A_0[0,2]=1 instead of 0
    append: H_0=[diag(0,0,1)] instead of [O_(3,3)]
    linear: C_0=[[0,1,1]] instead of [[0,1,0]]
    quadratic: K_0=[diag(1,0,1)] instead of [diag(1,0,0)]

For each separate modification, z=(0,0,0) and z'=(0,0,1), T=[], j=0
have equal retained triples. The respective required outputs differ:

    successor: (0,0) versus (1,0)
    append: [0] versus [1]
    linear: [0] versus [1]
    quadratic: [0] versus [1]

Each modification is therefore refused by its specific residual test.
For an off-diagonal append refusal instead use
H_0=[[[0,0,1],[0,0,0],[1,0,0]]]. The pair (0,e_2) does not distinguish
this form, but (e_0,e_0+e_2) gives append values [0] versus [2].
This confirms why the mixed witness pairs in C10.5f are required.

Proof sketch:
1. Compute D*P and all residual products on the displayed matrices.
2. The third coordinate never contributes to any admitted output.
3. For Statement B, multiply the stated matrices at the three ticks,
   evaluate each append, and apply delta to each appended value.
4. In the empty-Tape run each quiet append is zero, keeping mode 0.
5. For Statement C compute the affected residual column 2.
6. Evaluate the two supplied seeds; in the off-diagonal case use
   the displayed mixed witness instead.

Parent: baseline C9, C10.4; C10.5d-C10.5f (local proposals).
Tier: PROPOSAL. Numerical execution is a separate finite_diagnostic.

## 5. O-IFP-BRIDGE — Full IFP successor factorization

Original C10.5 remains OPEN. Scope it out of the v1.0 mathematical
closure. C10.5a-i are restricted propositions, not a proof of C10.5.

Carrier required but not yet supplied for this bridge: a licensed
admissible finite source-state representation S containing the
relevant retained graph, retained distinctions, coupled sectors and
node-labelled Tape of the complete IFP successor, together with the
allowed input and context carriers, initialization and agency rule.
The registered root interface is:

    S_(n+1)=F(S_n,u_n,c_n,T_n)

The following are exact missing obligations, not new theorems:

O-IFP-BRIDGE.1 — Representation and admission.
Supply q_IFP from that admissible source carrier to a declared RMA
carrier, and specify which source distinctions, contexts and Tape
labels the representation retains. Prove that each permitted source
step stays in its declared admissible carrier. A unit-mass scalar
restriction does not prove admission of the complete coupled system.

O-IFP-BRIDGE.2 — Autonomous branch and operator generation.
Derive a permitted branch-selection and matrix/form-generation rule
from the retained state and licensed IFP context, not from a supplied
external schedule, arbitrary sign machine or numerical fit. If a
finite family representation is proposed, prove its coverage of
all admitted source steps in the declared scope. The finite-family
hypothesis of D105.1 is not this proof.

O-IFP-BRIDGE.3 — Commuting successor and observation lemma.
For every supplied admissible source state and input/context within
the proposed finite-scope contract, establish:

    q_IFP(F(S,u,c,T))=F_RMA(q_IFP(S),u,c,T)
    O_IFP(S;question,c)=O_RMA(q_IFP(S);question,c)

for the supplied finite question family. If source Tape is already
part of S, the T argument must agree with it. Establish preservation
of the required ordered, labelled append and the licensed access rule,
not merely a scalar sum. Prove the corresponding finite-horizon
statement by induction over the supplied admissible input/context
sequence. The question family and translation are not arbitrary
physical projections assumed available in advance.

A concrete refusal certificate for a proposed q_IFP would be two
admissible source inputs with equal retained representation and
same permitted input/context but unequal required projected
successors or required readouts. No such witness against the full
IFP system is asserted here. O-IFP-BRIDGE is unresolved because its
positive representation, autonomous rule and commuting lemma have
not been supplied and proved, not because a physical failure has
been measured.

Parent: EQ-015/M.01.v1; EQ-015/M.02.v1; weld/M.02.v1;
weld/M.03.v1; weld/E.06.v1.
Tier: OPEN.

## 6. Axiom Guardian and acceptance boundary

| Construct | Declared premise | Class | Status | Effect if changed |
|---|---|---|---|---|
| Finite rational vectors/matrices | Explicit finite shapes | B | IDM representation | New shapes require matching checks |
| Mode automaton | Supplied finite delta and initial mode | B | Declared representation | Different memory rules change branch selection |
| Sign classifier | Three exact rational comparisons | B | Declared choice | Other classifiers require new admission specification |
| Operator family | Supplied A and ordered H lists | B | Restricted mathematical carrier | Autonomous generation requires O-IFP-BRIDGE.2 |
| Projection and section | Supplied P,D and SEC | B | Checked certificate | Failed SEC rejects the certificate |
| Observation family | Supplied C,K | B | Question-relative | New observations require new residual checks |
| Third register in fixture | Declared mathematical update | B | Synthetic diagnostic | No inference of a physical sector |
| Existing finite-state/linear quotient methods | Comparison of mathematical representations | A/C | M07 search-first task | No external acceptance judge |

No physical law from another axiom system is used as a derivation.
No analytic limit is used. No record is erased. Zero records remain
records. Mathematical access to the append values is a declared
input to this mode machine, not proof of physical agency access.

Formal acceptance inventory: C10.5a, b, c, d, e, f, g, h, i.
Suggested names: rma_c10_5a_mode_append, rma_c10_5b_successor,
rma_c10_5c_readout, rma_c10_5d_commute, rma_c10_5e_horizon,
rma_c10_5f_refusal, rma_c10_5g_decision, rma_c10_5h_empty_image,
rma_c10_5i_fixture. Multiple conclusions may need separate proofs.
All new mathematical statements are PROPOSAL until the custodian
compiles matching declarations with closed assumptions.

M03 restricted closure pass criterion: accept C10.5a-i in their
stated scope, reproduce the exact fixtures, record the lineage and
Axiom Guardian check, and explicitly retain O-IFP-BRIDGE as OPEN.
M04 physical access remains OPEN. This addendum introduces a new
restricted representation beyond the current Python field API; a
formal proof of it does not prove implementation correspondence.
No Coq implementation is supplied by the maker. No registry write
is performed. No novelty claim is made before M07.

End of addendum.
