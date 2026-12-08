<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# rma — Formal Statement Contract v0.3.1

Normative corrected contract; the frozen historical source is STATEMENTS.md.
Corrections: STATEMENTS_ERRATA.md. Independent evidence: FORMAL_ACCEPTANCE.md.

Author: Yaoharee Lahtee
Repository: https://github.com/morrocwi/rma
Version: 0.3.1
Acceptance level: A4
Visibility: PRIVATE
Status: corrected contract; formal tiers per ID; Toledo registration PROPOSAL

## 0. Maker–Checker separation

The maker supplies mathematical definitions, propositions,
explicit hypotheses, paper derivations and executable diagnostics.

The custodian independently constructs, compiles and audits
the corresponding Coq proofs.

No formal proof source is supplied by the maker.

The maker's delivery manifest excludes the entire coq/ directory.

The custodian owns the formal build, formal proof inventory
and Print Assumptions acceptance records.

The custodian reports 59 compiled theorems with closed assumptions,
covering 57 of 57 EXACT inventory items. C4.3 restates its existing n>=1 condition locally.
Those 57 groups have tier Th_coqc in this corrected contract.
C6.6 and C10.5 remain OPEN; C8 is finite_diagnostic.
Formal acceptance does not register any local RMA object in Toledo.

A paper derivation does not confer Th_coqc.

A bounded exact diagnostic does not confer Th_coqc.

The numbering RMA-C1 through RMA-C8 preserves the v0.2
claim families. Additional propositions use RMA-C9 onward.
Sub-identifiers separate distinct formal obligations.

These are local research identifiers, not Toledo equation codes.

## 1. Source boundary

The existing RMA v0.2 derivation is the mathematical anchor.

The restricted scalar realization is taken from the Reader
update and Tape append expressions in IFP ME v2.6, page 3.

Its status is a declared restricted realization.

The root transition interface is recorded in EQ-015/M.02.v1
(Definition; interface only). The restricted scalar coefficients
are declared choices of the ME v2.6 realization, not inferred from
that interface.

The parent EQ-009/E.01.v1 supplies append-only record semantics,
not the specific quadratic append formula.

The parent weld/M.03.v1 supplies question-relative finite
equivalence, not every proposed RMA quotient.

The parent weld/E.06.v1 supplies the noncollapse requirement,
not the existence of an arbitrary sufficient decoder.

EQ-001/P.11.v1 is unverified and its tier is untagged.
It is historical background only, not a derivational parent.
C7 derives from the local scalar definitions and finite products.

Versioned Toledo identifiers are distinguished from IDM axioms
and local RMA dependencies. Local dependencies remain PROPOSAL
for registry admission even where their formal tier is Th_coqc.

No inherited proof status is transferred to a new RMA object.

No private registry snapshot identifiers are included.

## 2. Common carrier and notation

### 2.1 Finite carriers

Definition D01.

Let d be a supplied positive integer.

Define:

    Idx(d) = [0, 1, ..., d-1]

    Q = exact rational arithmetic

    Vec(d) = rational vectors of length d

    Mat(r,c) = rational matrices with r rows and c columns

    Sym(d) = matrices H in Mat(d,d) satisfying H^T = H

A vector is a column unless explicitly designated as a row.

Each matrix and vector contains finitely many rational entries.

A rational entry is represented by an integer numerator and
a nonzero integer denominator, with rational equality.

Matrix equality means entrywise rational equality.

It does not mean equality of a particular numerator-denominator
representation.

Zero-length history lists are permitted.

Auxiliary query matrices may have zero rows or zero columns.

Such matrices require an explicit shape in a formal model.

The current Python matrix primitive does not directly represent
every zero-dimensional matrix shape. Its readout routines handle
empty query families separately.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo).
Tier: Definition.

### 2.2 Quantification convention

Each proposition is a schema parameterized by supplied finite
inputs, including dimensions, rational entries and finite lists.

All internal sums, products, comparisons and index checks have
explicit finite bounds.

A statement for an arbitrary supplied rational vector is a
parametric algebraic identity. It does not construct an
enumeration of Q.

No proposition requires traversal of an unbounded history.

Induction is over the length of a supplied finite list.

Where an arbitrary decoder would otherwise introduce a broad
functional quantifier, finite witness certificates are used.

### 2.3 Matrix operations

Definition D02.

For compatible supplied finite shapes:

    (AB)[i,j] = SUM(k in Idx(c), A[i,k]*B[k,j])

where A has shape (r,c) and B has shape (c,s).

    (Az)[i] = SUM(j in Idx(c), A[i,j]*z[j])

    A^T[i,j] = A[j,i]

    I_d[i,j] = 1 if i=j, else 0

    O_d[i,j] = 0

    (A+B)[i,j] = A[i,j]+B[i,j]

    (a*A)[i,j] = a*A[i,j]

The value of an empty sum is zero.

The notation:

    pull(A,H) = A^T*H*A

denotes finite coordinate pullback.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Definition.

### 2.4 Ordered Tape and quadratic readout

Definition D03.

Let t be a supplied nonnegative integer.

    Tape(t) = ordered rational lists of length t

For finite lists U and V:

    U ++ V = concatenation of U followed by V

For H in Sym(d) and z in Vec(d):

    quad(H,z) = SUM(i in Idx(d),
                    SUM(j in Idx(d), z[i]*H[i,j]*z[j]))

For an ordered list of m symmetric forms:

    Hlist = [H_0, ..., H_(m-1)]

define:

    read(Hlist,z) = [quad(H_i,z) for i in Idx(m)]

    total(Hlist) = SUM(i in Idx(m), H_i)

The empty total is O_d.

The Tape update is:

    T' = T ++ read(Hlist,z)

Concatenation preserves order, length, multiplicity and zero
entries.

Zero-valued records are records.

The mathematical identity operator has no append.
It is not a physical tick with zero duration.

A scalar record list does not identify or replace the full
node-labelled universal Tape of IFP.

Parent: EQ-009/E.01.v1; IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Definition.

### 2.5 RMA operator

Definition D04.

For a supplied dimension d, define an operator:

    p = P(A,Hlist)

where:

    A in Mat(d,d)

    Hlist is a finite ordered list of elements of Sym(d)

Define its action:

    run(p,z,T) = (Az, T ++ read(Hlist,z))

The unrestricted mathematical operator carrier permits signed
quadratic readouts.

Nonnegative physical append is a separate admissibility
condition on the restricted realization.

No arbitrary P(A,Hlist) is assumed reachable from IFP.

Parent: EQ-009/E.01.v1 (append semantics only); none in Toledo
for this mathematical operator construction.
Status: NEW DERIVATION / PROPOSAL.
Tier: Definition.

### 2.6 Composition

Definition D05.

Let:

    p = P(A,Hlist)

    q = P(B,Klist)

have the same dimension d.

The order p star q means execute p first, then q.

Define:

    pull_list(A,Klist) =
        [pull(A,K_j) for j in Idx(length(Klist))]

    p star q =
        P(B*A, Hlist ++ pull_list(A,Klist))

    unit(d) = P(I_d, [])

Define the finite word fold by:

    fold([]) = unit(d)

    fold(word ++ [p]) = fold(word) star p

All operators in a word have dimension d.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo); EQ-009/E.01.v1.
Specific composition construction: none in Toledo.
Status: NEW DERIVATION / PROPOSAL.
Tier: Definition.

### 2.7 Finite prefix products

Definition D06.

For a supplied word of length n:

    word = [P(A_1,Hlist_1), ..., P(A_n,Hlist_n)]

define:

    U_0 = I_d

    U_i = A_i*U_(i-1), for i=1,...,n

For a word with exactly one append form per step, use:

    word = [P(A_1,[H_1]), ..., P(A_n,[H_n])]

    J_i = U_(i-1)^T*H_i*U_(i-1)

The ordered list of initial-coordinate forms is:

    [J_1, ..., J_n]

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Definition.

### 2.8 Finite witness seeds

Definition D07.

Let e_i in Vec(d) have component 1 at index i and component
0 at every other index.

Define the finite witness list:

    Seeds(d) =
        [e_i for i in Idx(d)]
        ++
        [e_i+e_j for 0 <= i < j < d]

Its length is d*(d+1)/2.

These are algebraic identification witnesses, not physical
measurement assumptions.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: Definition.

## 3. RMA-C1 — Ordered Tape composition

Milestone: M02.

Carrier:
D01 through D06, with one common supplied dimension d >= 1.

Inputs:
p=P(A,Hlist), q=P(B,Klist), r=P(C,Llist),
z in Vec(d), and a finite Tape T.

### RMA-C1.1 — Composition action

Hypotheses:
All matrices and forms have the declared compatible shapes.

Statement:

    run(p star q,z,T) = run(q,run(p,z,T))

The notation on the right means that q receives both the
endpoint and Tape produced by p.

Proof sketch:
1. The successive endpoint is B*(A*z)=(B*A)*z.
2. The first append list is read(Hlist,z).
3. The second append list is read(Klist,A*z).
4. Each second query equals quad(A^T*K_j*A,z).
5. Concatenate the two lists in execution order.

Parent: EQ-009/E.01.v1; IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C1.2 — Structural associativity

Hypotheses:
p, q and r have common dimension d.

Statement:

    (p star q) star r = p star (q star r)

Equality is structural: endpoint matrices and ordered form
lists are equal entrywise.

Proof sketch:
1. Both endpoint matrices equal C*B*A.
2. Both first form lists equal Hlist.
3. Both second form lists equal pull_list(A,Klist).
4. Both third form lists equal pull_list(B*A,Llist).
5. Use transpose/product compatibility and list associativity.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Specific algebraic identity: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C1.3 — Two-sided identity

Hypotheses:
p has dimension d.

Statement:

    unit(d) star p = p

    p star unit(d) = p

Proof sketch:
1. Multiplication by I_d preserves the endpoint matrix.
2. Pullback by I_d preserves each form.
3. Concatenation with the empty list preserves order and length.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C1.4 — Append-only noninvertibility

Hypotheses:
p=P(A,Hlist), q=P(B,Klist), both of dimension d.
Let m=length(Hlist), n=length(Klist), with m>0.

Statement:

    length(forms(p star q)) = m+n

    length(forms(q star p)) = n+m

    p star q != unit(d)

    q star p != unit(d)

The conclusions hold even if A and B are invertible.

Proof sketch:
1. Pullback preserves list length.
2. Concatenation adds lengths.
3. Both composed lists have positive length.
4. The identity has length zero.
5. Therefore neither composed operator equals the identity.

Parent: EQ-009/E.01.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C1.5 — Fixed-word fold

Hypotheses:
A supplied word of length n, as in D06, with one form per step.

Statement:

    fold(word) = P(U_n,[J_1,...,J_n])

For the empty word:

    U_0=I_d

    forms(fold([]))=[]

Proof sketch:
1. The empty word agrees with D05.
2. Assume the representation for a supplied prefix.
3. Append the next step.
4. Composition multiplies the endpoint by A_i.
5. It appends pull(U_(i-1),H_i).
6. Finite induction proves the stated representation.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C1.6 — Local symmetry preservation

Hypotheses:
A in Mat(d,d), H in Sym(d).

Statement:

    pull(A,H)^T = pull(A,H)

Proof sketch:
1. Transpose A^T*H*A.
2. Use H^T=H and transpose involution.
3. The resulting product is A^T*H*A.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Python correspondence:
src/rma/core.py: compose, Operator.run, pullback
src/rma/field.py: fold_word
tests/test_core.py: test_composition_and_equivalence
src/rma/check.py: composition, associativity

## 4. RMA-C2 — Three levels of equivalence

Milestone: M02.

Carrier:
D01 through D07.

For p=P(A,Hlist), q=P(B,Klist), define:

    endpoint(p) = A

    aggregate(p) = total(Hlist)

    ordered(p) = (A,Hlist)

Define three equality predicates:

    E0(p,q) iff A=B

    E1(p,q) iff A=B and total(Hlist)=total(Klist)

    E2(p,q) iff A=B and Hlist=Klist

These equalities refer only to declared operator data.

They do not assert equality of external contexts, control
labels or full physical histories.

### RMA-C2.1 — Implication hierarchy

Hypotheses:
p and q have common dimension d.

Statement:

    E2(p,q) implies E1(p,q)

    E1(p,q) implies E0(p,q)

Proof sketch:
1. Equal ordered lists have equal finite sums.
2. E1 explicitly contains equality of endpoints.

Parent: weld/M.03.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C2.2 — Aggregate composition

Hypotheses:
p=P(A,Hlist), q=P(B,Klist) with dimension d.

Let:

    S = total(Hlist)

    R = total(Klist)

Statement:

    endpoint(p star q) = B*A

    aggregate(p star q) = S+A^T*R*A

Proof sketch:
1. Expand D05.
2. Split the finite sum over concatenated lists.
3. Pullback distributes over a finite matrix sum.
4. The second sum is A^T*R*A.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Specific aggregate homomorphism: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C2.3 — Composition congruences

Hypotheses:
p, p', q, q' have common dimension d.

For j in [0,1,2], assume:

    Ej(p,p') and Ej(q,q')

Statement:

    Ej(p star q,p' star q')

Proof sketch:
1. For E0 use equality of endpoint products.
2. For E1 additionally apply RMA-C2.2.
3. For E2 substitute equal endpoint matrices and ordered lists
   into D05.

Parent: weld/M.03.v1; IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C2.4 — Finite identification of symmetric forms

Hypotheses:
H,K in Sym(d).

For each z in the finite list Seeds(d), assume:

    quad(H,z)=quad(K,z)

Statement:

    H=K

Proof sketch:
1. At e_i the readout equals H[i,i].
2. Thus the diagonal entries agree.
3. At e_i+e_j the readout is H[i,i]+H[j,j]+2*H[i,j].
4. Subtract the known equal diagonal entries.
5. Divide by nonzero rational 2.
6. Symmetry supplies the remaining entries.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo); weld/E.06.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C2.5 — Finite identification of ordered operators

Hypotheses:
p=P(A,Hlist), q=P(B,Klist) have common dimension d.
Both form lists have length m.

For each z in Seeds(d), assume:

    Az=Bz

    read(Hlist,z)=read(Klist,z)

Statement:

    E2(p,q)

Proof sketch:
1. The endpoint tests at e_i identify every matrix column.
2. Hence A=B.
3. Equal ordered outputs give equal values at each index j<m.
4. Apply RMA-C2.4 to H_j and K_j.
5. Therefore all ordered forms agree.

Parent: weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C2.6 — Strictness of the equivalence hierarchy

Carrier:
The unrestricted mathematical carrier at d=2.

Define:

    h = [[1,0],[0,0]]

    j = [[0,0],[0,1]]

    p = P(I_2,[h,j])

    q = P(I_2,[j,h])

    a = P(I_2,[O_2])

    b = P(I_2,[I_2])

Statement:

    E1(p,q) and not E2(p,q)

    E0(a,b) and not E1(a,b)

Proof sketch:
1. Both p and q have endpoint I_2.
2. Their aggregate is h+j.
3. Their first forms differ.
4. Both a and b have endpoint I_2.
5. Their aggregates are O_2 and I_2 respectively.

Parent: weld/M.03.v1; weld/E.06.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Scope restriction:
The second witness belongs to the unrestricted mathematical
carrier. It is not claimed to be a licensed physical path.

Python correspondence:
src/rma/core.py: equivalence, aggregate
tests/test_core.py: test_composition_and_equivalence

## 5. RMA-C3 — Coordinate covariance

Milestone: M02.

Carrier:
D01 through D05.

Inputs:
S,V in Mat(d,d), p=P(A,Hlist), q=P(B,Klist).

Hypotheses:

    V*S=I_d

    S*V=I_d

Define the coordinate substitution:

    z=S*w

Define:

    transform(p,S,V) =
        P(V*A*S, pull_list(S,Hlist))

S and V are supplied and checked.
Existence of an inverse is not assumed for an arbitrary matrix.

### RMA-C3.1 — Action covariance

For supplied w in Vec(d) and Tape T, let:

    (u,T1)=run(transform(p,S,V),w,T)

Statement:

    run(p,S*w,T)=(S*u,T1)

Proof sketch:
1. S*(V*A*S*w)=A*S*w.
2. quad(S^T*H_i*S,w)=quad(H_i,S*w).
3. The ordered append lists agree.
4. The prior Tape is unchanged.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo); weld/M.02.v1.
Specific coordinate action: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C3.2 — Composition covariance

Statement:

    transform(p star q,S,V)
    =
    transform(p,S,V) star transform(q,S,V)

Proof sketch:
1. Multiply the transformed endpoints using S*V=I_d.
2. Both endpoint results equal V*B*A*S.
3. The first transformed list is pull_list(S,Hlist).
4. The second transformed list equals
   pull_list(A*S,Klist).
5. Both ordered lists therefore agree.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo); weld/M.02.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C3.3 — Coordinate round trip

Statement:

    transform(transform(p,S,V),V,S)=p

Proof sketch:
1. The endpoint becomes S*V*A*S*V=A.
2. Each form becomes V^T*S^T*H_i*S*V=H_i.
3. List order is preserved.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Scope restriction:
These are finite changes of coordinates.
They do not establish a physical gauge symmetry.

Python correspondence:
src/rma/core.py: change_basis
tests/test_core.py: test_basis
src/rma/check.py: covariance

## 6. RMA-C4 — Finite retention ledger

Milestone: M01 for the scalar local ledger.
Milestone: M02 for the general finite fold.

Carrier:
D01, D02, D06.

Let n>=1 be a supplied word length.

For each i in [1,...,n], let:

    A_i in Mat(d,d)

    H_i in Sym(d)

    G_i in Sym(d)

Let U_i and J_i be defined as in D06.

### RMA-C4.1 — Fixed-metric telescoping

Hypotheses:
A single supplied G in Sym(d) satisfies, for each i=1,...,n:

    H_i=G-A_i^T*G*A_i

Statement:

    SUM(i=1,...,n, J_i)
    =
    G-U_n^T*G*U_n

The empty-word extension has both sides equal to O_d.

Proof sketch:
1. Substitute the local identity into J_i.
2. Obtain U_(i-1)^T*G*U_(i-1)-U_i^T*G*U_i.
3. Sum the finite list.
4. Adjacent terms cancel.
5. U_0=I_d supplies the initial term.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Specific matrix ledger: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C4.2 — Endpoint determines aggregate under fixed G

Hypotheses:
Two supplied finite words satisfy RMA-C4.1 for the same G.
Their endpoint matrices are equal.

Statement:

    aggregate(fold(word1))=aggregate(fold(word2))

Proof sketch:
1. Apply RMA-C4.1 to each word.
2. Substitute equal endpoint matrices.
3. The aggregate expressions are identical.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo); weld/M.03.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C4.3 — Changing-metric work ledger

Hypotheses:
The supplied word length satisfies n>=1.
For each i=1,...,n:

    H_i=G_i-A_i^T*G_i*A_i

Define:

    Work_i=U_i^T*(G_(i+1)-G_i)*U_i

for i=1,...,n-1.

Statement:

    SUM(i=1,...,n, J_i)
    =
    G_1-U_n^T*G_n*U_n
    +SUM(i=1,...,n-1, Work_i)

For n=1 the work sum is O_d.

Proof sketch:
1. Expand each J_i using its own G_i.
2. Group the two terms associated with each interior U_i.
3. Their difference is Work_i.
4. The two boundary terms remain.
5. No cancellation of the changing-metric terms is assumed.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Specific changing-metric identity: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C4.4 — Scalar evaluation of the ledger

Hypotheses:
The matrices satisfy RMA-C4.3.
A seed z in Vec(d) is supplied.

Define:

    z_i=U_i*z

    rho_i=quad(H_i,z_(i-1))

    E_initial=quad(G_1,z)

    E_final=quad(G_n,z_n)

    work_i=quad(G_(i+1)-G_i,z_i)

Statement:

    E_final+SUM(i=1,...,n,rho_i)
    =
    E_initial+SUM(i=1,...,n-1,work_i)

Proof sketch:
1. Evaluate both sides of RMA-C4.3 on z.
2. Use quad(pull(U,H),z)=quad(H,U*z).
3. Distribute quadratic evaluation over the finite sum.
4. Rearrange the equality.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Scope restriction:
A changing-metric work identity is not an assertion of
global conservation in the complete IFP system.

Python correspondence:
src/rma/check.py: ledger
tests/test_scalar.py: test_changing_metric_ledger

## 7. RMA-C5 — Exact readout sufficiency

Milestone: M04.

Carrier:
D01 through D03.

Let d>=1 and r>=0 be supplied finite dimensions.

Let:

    P in Mat(r,d)

    D in Mat(d,r)

    H in Sym(d)

The symbol P in this section denotes a projection/readout
matrix, not the operator constructor P(A,Hlist).

The pair (P,D) is a supplied section certificate satisfying:

    P*D*P=P

Define:

    N=I_d-D*P

    q_H(z)=quad(H,z)

    decode_H(y)=quad(D^T*H*D,y)

The formal checker must not assume an inverse of P exists.

D need not be unique.

### RMA-C5.1 — Kernel residual certificate

Hypothesis:

    P*D*P=P

Statement:

    P*N=0

For any supplied w in Vec(d) satisfying P*w=0:

    N*w=w

For any supplied z in Vec(d):

    z=D*P*z+N*z

Proof sketch:
1. Expand N.
2. P*N=P-P*D*P=0.
3. If P*w=0, then D*P*w=0.
4. The final identity follows from D*P+N=I_d.

Parent: weld/E.06.v1; IDM:READOUT (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C5.2 — Sufficient quadratic readout

Hypotheses:

    P*D*P=P

    H*N=0

A seed z in Vec(d) is supplied.

Statement:

    q_H(z)=decode_H(P*z)

Equivalently, the finite matrix certificate is:

    H=P^T*D^T*H*D*P

Proof sketch:
1. Write z=D*P*z+N*z.
2. H*N=0 removes all residual terms.
3. Symmetry gives N^T*H=0.
4. The remaining quadratic value is that of D*P*z.
5. Expanding it yields the stated decoder.

Parent: weld/E.06.v1.
Specific section decoder: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C5.3 — Finite necessity witnesses

Hypotheses:

    P*D*P=P

Let w_j be column j of N, for j in Idx(d).

The following are finite equal-readout witness pairs:

    (0,w_j), for j in Idx(d)

    (e_i,e_i+w_j), for i,j in Idx(d)

Assume the quadratic outputs agree for all these pairs:

    q_H(0)=q_H(w_j)

    q_H(e_i)=q_H(e_i+w_j)

Statement:

    H*N=0

Proof sketch:
1. By RMA-C5.1, P*w_j=0.
2. The first comparisons give quad(H,w_j)=0.
3. Expand each second comparison.
4. Symmetry gives 2*e_i^T*H*w_j=0.
5. Divide by 2.
6. Every component of H*w_j vanishes.
7. Hence every column of H*N vanishes.

Parent: weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C5.4 — Explicit noncollapse witness

Hypotheses:

    P*D*P=P

    H*N != 0

Statement:

At least one of the finite witness pairs in RMA-C5.3
has equal P-readout and unequal quadratic readout.

Proof sketch:
1. Choose a nonzero entry of H*N by finite matrix scan.
2. Let w_j be its column witness.
3. If quad(H,w_j)!=0, use (0,w_j).
4. Otherwise choose the row index i of the nonzero entry.
5. Use (e_i,e_i+w_j).
6. Their quadratic difference is 2*(H*w_j)[i]!=0.

Parent: weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C5.5 — Ordered-family reconstruction

Hypotheses:
A supplied finite list Hlist of m symmetric forms.

    P*D*P=P

For each i in Idx(m):

    H_i*N=0

Statement:

    read(Hlist,z)
    =
    [quad(D^T*H_i*D,P*z) for i in Idx(m)]

for a supplied z in Vec(d).

Proof sketch:
1. Apply RMA-C5.2 to each form.
2. Retain the original index order.
3. No record is removed from the Tape.

Parent: weld/E.06.v1; IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C5.6 — Linear endpoint readout

Hypotheses:

    P*D*P=P

Let A in Mat(d,d) and C in Mat(s,d), with s>=0 supplied.

Define:

    M=C*A

Statement A:

    M*N=0 implies M*z=M*D*P*z

Statement B:

    M*N!=0 implies that some column w_j of N satisfies:

        P*w_j=0

        M*w_j!=0

Statement C:

If C=I_d, A has a supplied two-sided inverse and M*N=0,
then:

    N=0

    D*P=I_d

Proof sketch:
1. Decompose z using RMA-C5.1.
2. Under M*N=0 the residual contribution vanishes.
3. Otherwise choose a nonzero column of M*N.
4. Its readout under P vanishes.
5. When A is invertible, A*N=0 implies N=0.

Parent: weld/E.06.v1; weld/M.02.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C5.7 — Row-factor certificate

Hypotheses:

    P*D*P=P

Let H in Sym(d).

Statement:

    H*N=0

if and only if

    H=(H*D)*P

Additional certificate:

If a supplied L in Mat(d,r) satisfies H=L*P, then H*N=0.

Proof sketch:
1. Expand H*N=H-H*D*P.
2. This vanishes exactly when H=H*D*P.
3. If H=L*P, multiply by N.
4. Use P*N=0.

Parent: weld/E.06.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Formal boundary:

The above propositions use an explicitly supplied section D.

The existence of such a section for every finite rational
matrix P, and correctness of an algorithm constructing it,
are separate obligations.

The physical accessibility of P*z is not established.

Python correspondence:
src/rma/readout.py: linear_sufficient
tests/test_readout.py: test_linear_sufficiency

The Python implementation checks a row-span condition.
Its equivalence to the certified finite factorization must
be established separately.

## 8. RMA-C6 — Finite linear query spaces

Milestone: M04.

Carrier:
D01 through D07.

Let:

    s=d*(d+1)/2

Define a fixed lexicographic list of pairs:

    J(d)=[(i,j) for 0<=i<=j<d]

Its length is s.

Define:

    lift(z)[(i,j)]=z[i]*z[j]

For H in Sym(d), define its coefficient row:

    row(H)[(i,j)] =
        H[i,i]       if i=j
        2*H[i,j]     if i<j

For a supplied form list Hlist of length m, define:

    W in Mat(m,s)

    W[i,:]=row(H_i)

### RMA-C6.1 — Exact quadratic coordinate lift

For a supplied H in Sym(d) and z in Vec(d):

Statement:

    quad(H,z)=row(H)*lift(z)

For a supplied ordered form list:

    read(Hlist,z)=W*lift(z)

Proof sketch:
1. Split the finite double sum into diagonal and off-diagonal
   terms.
2. Pair terms (i,j) and (j,i).
3. Symmetry gives the doubled coefficient for i<j.
4. Apply this identity row by row.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo); IDM:FOLD (IDM axiom, not yet in Toledo).
Specific coordinate lift: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C6.2 — Exact reconstruction from a supplied query basis

Hypotheses:
A supplied r>=0 and matrices:

    B in Mat(r,s)

    L in Mat(m,r)

satisfy:

    W=L*B

Define:

    query(z)=B*lift(z)

    reconstruct(y)=L*y

Statement:

    reconstruct(query(z))=read(Hlist,z)

for a supplied seed z in Vec(d).

Proof sketch:
1. Substitute the definitions.
2. Associate the finite matrix product.
3. Replace L*B by W.
4. Apply RMA-C6.1.

Parent: weld/E.06.v1; IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C6.3 — Finite completeness of coefficient identification

Hypotheses:
X,Y in Mat(m,s).

For each z in Seeds(d), assume:

    X*lift(z)=Y*lift(z)

Statement:

    X=Y

Proof sketch:
1. At e_i, lift identifies coordinate (i,i).
2. At e_i+e_j, lift has nonzero coordinates
   (i,i), (i,j) and (j,j), each equal to 1.
3. Subtract the two diagonal evaluations.
4. This identifies coordinate (i,j).
5. Apply the argument to each matrix row.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C6.4 — Minimum linear query dimension certificate

Hypotheses:
Supplied matrices:

    W in Mat(m,s)

    B in Mat(r,s)

    L in Mat(m,r)

    R in Mat(r,m)

    J in Mat(s,r)

satisfy:

    W=L*B

    B=R*W

    B*J=I_r

R may be a row-selection matrix.

Now supply a competing linear representation:

    E in Mat(t,s)

    F in Mat(m,t)

satisfying:

    W=F*E

Statement:

    r<=t

Proof sketch:
1. Substitute W=F*E into B=R*W.
2. Multiply by J.
3. Obtain I_r=(R*F)*(E*J).
4. The right side factors through a t-dimensional carrier.
5. Apply the finite rank bound for a matrix product.
6. Therefore r<=t.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo).
Specific minimum-dimension result: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Required auxiliary formal obligation:

    U in Mat(r,t)
    V in Mat(t,r)
    U*V=I_r
    implies r<=t

This finite linear-algebra statement must be formally proved
or obtained from an assumption-closed finite library result.

It must not be left as an unproved premise in a declaration
claiming unconditional minimum dimension.

### RMA-C6.5 — Minimum dimension from finite seed agreement

Hypotheses:
The certificate matrices W,B,L,R,J satisfy RMA-C6.4.

Competing E,F have compatible shapes.

For each z in Seeds(d), assume:

    W*lift(z)=F*E*lift(z)

Statement:

    r<=t

Proof sketch:
1. Apply RMA-C6.3 to W and F*E.
2. Obtain W=F*E.
3. Apply RMA-C6.4.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo); weld/E.06.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Scope restriction:

C6 concerns linear queries and linear reconstruction on
the declared lifted coordinate carrier.

It does not claim minimum nonlinear encoding dimension,
minimum bit storage or minimum metadata cost.

The known word, basis and reconstruction coefficients
remain part of the declared context.

### RMA-C6.6 — Basis construction obligation

Status: OPEN.

The executable query_basis routine uses exact rational
elimination.

The missing general formal result is:

For each supplied finite form list, the algorithm returns
B,L,R,J satisfying the certificate conditions in RMA-C6.4,
including the zero-rank case.

The present Python public API returns B and L.

A separate certificate-producing extension must expose
R and J or equivalent independent witnesses.

Successful reconstruction on bounded fixtures is not
a proof of minimum dimension for arbitrary finite input.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: OPEN.

Python correspondence:
src/rma/readout.py: query_basis, decode
tests/test_readout.py: test_query_basis
src/rma/check.py: controls

## 9. RMA-C7 — Restricted rotation and query dimension

Milestone: M05 restricted candidate.

Carrier:
d=2, rational arithmetic, finite words.

Let lambda be a supplied rational satisfying:

    0<=lambda<1

Define:

    q=(1-lambda)/(1+lambda)

    A(q)=[[0,-q],[1,0]]

    H(lambda,q)=[[0,0],[0,lambda*(q+1)^2]]

These are the k=2 instances of the scalar generator
defined in RMA-C9.

### RMA-C7.1 — Two-tick rotation identity

Carrier: d=2. For the first two identities, q is any supplied
rational, including zero and negative values. Define
A(q)=[[0,-q],[1,0]]. No lambda relation is required.
The lambda special cases below retain the scalar domain and
q=(1-lambda)/(1+lambda).

Statement:

    A(q)*A(q)=(-q)*I_2

    A(q)^4=q^2*I_2

If lambda=0, then:

    A(q)^2=-I_2

    A(q)^T*A(q)=I_2

If lambda=1/2, then:

    q=1/3

    A(q)^2=(-1/3)*I_2

Proof sketch:
1. Multiply the two supplied 2-by-2 matrices.
2. Square the resulting scalar multiple of I_2.
3. Substitute lambda=0 and lambda=1/2 separately.

Parent: none in Toledo; local dependency RMA-C9 for the scalar cases.
Historical background EQ-001/P.11.v1: unverified, tier untagged.
Specific damped identity: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

No universal value of lambda is inferred.
No universal 1/3 contraction is inferred.

### RMA-C7.2 — Alternating prefix structure

Hypotheses:
A supplied word of n scalar rotation steps with parameters:

    0<=lambda_i<1

    q_i=(1-lambda_i)/(1+lambda_i)

for i=1,...,n.

Define:

    U_0=I_2

    U_i=A(q_i)*U_(i-1)

Statement:

For each i in [0,...,n]:

- If i is even, U_i is diagonal with nonzero diagonal entries.
- If i is odd, U_i is antidiagonal with nonzero
  antidiagonal entries.

Proof sketch:
1. U_0 is diagonal with entries 1.
2. Each q_i is strictly positive.
3. Left multiplication by A(q_i) exchanges diagonal
   and antidiagonal structure.
4. Nonzero entries remain nonzero.
5. Use induction over the supplied finite word.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo); local dependency RMA-C7.1.
Historical background EQ-001/P.11.v1: unverified, tier untagged.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C7.3 — Diagonal history closure

Hypotheses:
The word satisfies RMA-C7.2.

For i=1,...,n, define:

    J_i=U_(i-1)^T*H(lambda_i,q_i)*U_(i-1)

Statement:

    J_i[0,1]=J_i[1,0]=0

for every i=1,...,n.

Proof sketch:
1. H(lambda_i,q_i) is diagonal.
2. U_(i-1) has one nonzero entry in each row and column.
3. Pullback of a diagonal form by either permitted
   prefix shape remains diagonal.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo).
Specific rotation-history invariant: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C7.4 — Two-query reconstruction

Hypotheses:
The word satisfies RMA-C7.3.

Let:

    z=(x,y)

    v=(x*x,y*y)

    L[i,:]=(J_i[0,0],J_i[1,1])

Statement:

    read([J_1,...,J_n],z)=L*v

Proof sketch:
1. Each J_i is diagonal.
2. Evaluate its quadratic form directly.
3. Concatenate the resulting values in order.

Parent: weld/E.06.v1; RMA-C6.1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

This is a constructive upper bound of two quadratic queries.

It does not by itself establish minimum bit storage.

### RMA-C7.5 — Exact parity rank classification

Hypotheses:
The word satisfies RMA-C7.2.

Define the finite indicators:

    even_present = any(lambda_i>0 and i even,
                       for i=1,...,n)

    odd_present = any(lambda_i>0 and i odd,
                      for i=1,...,n)

    r = int(even_present)+int(odd_present)

Statement:

The coefficient row space of the ordered forms has rank r,
where rank is the smallest nonnegative integer t for which
W=F*E with F in Mat(n,t), E in Mat(t,3).
Here W has the coefficient rows of the ordered forms in
coordinates [x*x,x*y,y*y] as defined in C6.

In particular:

    r in [0,1,2]

Proof sketch:
1. A zero damping step contributes the zero form.
2. A positive damping step contributes one nonzero
   diagonal coordinate.
3. By the prefix parity, odd and even step indices
   contribute different diagonal coordinates.
4. All forms of one parity lie in a single row direction.
5. When both directions occur, they are independent.
6. The rank equals the number of present directions.

Parent: RMA-C7.2; RMA-C7.3; IDM:READOUT (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Formal result: the custodian reports full proof of the minimum
factorization dimension, including rank zero.

### RMA-C7.6 — Sharp three-query witness in the mixed sector

Carrier:
d=2, a supplied word of exactly three steps.

Use the scalar generator in RMA-C9 with parameters:

    [(k=2,lambda=1/4),
     (k=2,lambda=1/2),
     (k=1,lambda=1/2)]

Use the lifted coordinate order:

    [x*x,x*y,y*y]

The proposed coefficient matrix is:

    W = [[0,    0,     16/25],
         [8/9,  0,     0    ],
         [2/81, -8/45, 8/25 ]]

Statement A:

The word's coefficient matrix equals W.

Statement B:

    det(W)=-1024/10125

    det(W)!=0

Statement C:

    rank(W)=3

Here rank is the minimum factorization dimension as in C7.5.
An explicit two-sided inverse certificate is:

    V=[[0,9/8,0],[45/16,5/32,-45/8],[25/16,0,0]]
    W*V=V*W=I_3

Proof sketch:
1. Compute each scalar endpoint and local append form.
2. Form the three finite prefix products.
3. Pull back each local append form.
4. Flatten with the off-diagonal coefficient doubled.
5. Expand the displayed 3-by-3 determinant.
6. Multiply W and V to verify the inverse on both sides.
7. The finite rank bound gives rank(W)=3.

Parent: RMA-C9; RMA-C1.5; RMA-C6.1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

The displayed coefficient matrix and determinant were
independently recomputed using exact Fraction arithmetic
during preparation of this statement contract.

Statement C is accepted by the custodian via an explicit inverse of W.

Python correspondence:
src/rma/scalar.py: rotation_factor
tests/test_scalar.py: test_scalar_rotation
tests/test_readout.py: test_rotation_query_dimension

## 10. RMA-C8 — Bounded exact diagnostic record

Milestones: M01 through M05 restricted scope.

Carrier:
The explicitly finite fixtures implemented in Part 2.

Parameters:

    K=[1/2,1,2,5/2]

    Lambda=[0,1/4,1/2]

    Seed25=[-2,-1,0,1,2]^2

    Seed9=[-1,0,1]^2

    Steps=[scalar_step(k,l) for k in K for l in Lambda]

Freeze:
2026-12-08 16:39:26 ICT.

Acceptance:
Every checked rational residual is zero.
Every declared structural equality is exact.
Every declared negative control is rejected.
Normal and optimized diagnostic outputs agree.

### RMA-C8.1 — Scalar fixtures

    12 parameter pairs * 25 seeds = 300 cases

Check the scalar recurrence, append value, nonnegativity
and fixed-metric ledger.

### RMA-C8.2 — Composition fixtures

    12*12*9 = 1296 cases

Check direct sequential action against composed action.

### RMA-C8.3 — Associativity fixtures

    4*4*4 = 64 cases

Check structural associativity for the first four declared
step operators.

### RMA-C8.4 — Coordinate fixtures

    12*9 = 108 cases

Use:

    S=[[1,1],[0,1]]

    V=[[1,-1],[0,1]]

Check coordinate action agreement.

### RMA-C8.5 — Ledger fixtures

    4 cases

For each k in K, use the three damping coefficients
in their declared order.

Check fixed-metric aggregate telescoping.

### RMA-C8.6 — Rotation fixtures

    3 cases

For k=2 and each lambda in Lambda, check the two-tick equality
of RMA-C7.1 only. The other conclusions have separate indexed tests.

### RMA-C8.7 — Readout and adaptive controls

Tier: finite_diagnostic. Parent: IDM:DECISION (IDM axiom, not yet in Toledo).

Explicit inputs (the original frozen runner is unchanged):

    Q0=scalar_step(2,0)
    L0=scalar_step(2,1/2)
    Aword=[L0,Q0,Q0,Q0]
    Bword=[Q0,Q0,L0,Q0]
    Cword=[scalar_step(k,lambda) for k in K for lambda in Lambda]
    K=[1/2,1,2,5/2]
    Lambda=[0,1/4,1/2]
    Seed9=[(-1,-1),(-1,0),(-1,1),(0,-1),(0,0),(0,1),(1,-1),(1,0),(1,1)]

Case 1: let a=fold(Aword), b=fold(Bword). Expected equivalence
(E0,E1,E2)=(true,true,false).

Cases 2–28: for each of the three words Aword, Bword, Cword in
that order, and each of the nine seeds in Seed9 in that order,
let p=fold(word); use query_basis(p.forms,2) to obtain selected
forms B and decoder coefficients L. Start with empty Tape.
Require decode(L,[quad(h,z) for h in B])=read(p.forms,z).
The expected ordered output lists are explicitly tabulated below.
They also follow from the independent scalar recurrence, starting
at (x,y)=z: u=((2-k)*x-(1-lambda)*y)/(1+lambda); append
lambda*(u-y)^2; replace (x,y) by (u,x) at each listed step.
All entries in the table are exact rationals.

| Seed | Aword | Bword | Cword (12 entries) |
|---|---|---|---|
| (-1,-1) | (8/9,0,0,0) | (0,0,8/9,0) | (0,1/4,2/9,0,1/225,1/50,0,4/5625,2/2025,0,289/20250000,1369/2531250) |
| (-1,0) | (0,0,0,0) | (0,0,0,0) | (0,1/100,8/25,0,361/625,9/1250,0,1444/15625,3362/5625,0,3157729/56250000,10609/7031250) |
| (-1,1) | (8/9,0,0,0) | (0,0,8/9,0) | (0,49/100,98/225,0,14161/5625,1/1250,0,56644/140625,116162/50625,0,111872929/506250000,644809/63281250) |
| (0,-1) | (8/9,0,0,0) | (0,0,8/9,0) | (0,9/25,2/225,0,3844/5625,2/625,0,15376/140625,27848/50625,0,6880129/126562500,122018/31640625) |
| (0,0) | (0,0,0,0) | (0,0,0,0) | (0,0,0,0,0,0,0,0,0,0,0,0) |
| (0,1) | (8/9,0,0,0) | (0,0,8/9,0) | (0,9/25,2/225,0,3844/5625,2/625,0,15376/140625,27848/50625,0,6880129/126562500,122018/31640625) |
| (1,-1) | (8/9,0,0,0) | (0,0,8/9,0) | (0,49/100,98/225,0,14161/5625,1/1250,0,56644/140625,116162/50625,0,111872929/506250000,644809/63281250) |
| (1,0) | (0,0,0,0) | (0,0,0,0) | (0,1/100,8/25,0,361/625,9/1250,0,1444/15625,3362/5625,0,3157729/56250000,10609/7031250) |
| (1,1) | (8/9,0,0,0) | (0,0,8/9,0) | (0,1/4,2/9,0,1/225,1/50,0,4/5625,2/2025,0,289/20250000,1369/2531250) |

Case 29: d=2, H=[[1,0],[0,0]], projection=[[1,0]],
forms=[H]. Expected linear_sufficient=true.
Case 30: same d and H, projection=[[0,1]]. Expected false.

Cases 31–32: initial z=(1,1), contexts=[0,0,0]. Selector
returns L0 if T is nonempty and last(T)>context, else Q0.
For each initial Tape below require executed-word fold replay
agreement and preservation of the initial Tape prefix.

| Initial Tape | Selected word | Expected endpoint | Expected full Tape |
|---|---|---|---|
| [] | [Q0,Q0,Q0] | (1,-1) | [0,0,0] |
| [2] | [L0,L0,L0] | (1/9,-1/3) | [2,8/9,8/9,8/81] |

    1 ordered-history distinction
    27 query reconstruction cases
    2 sufficiency controls
    2 adaptive execution controls
    Total=32 cases

The literal expectations clarify the existing C8.7 fixtures;
the extra direct-reference comparisons are supplemental tests,
not additional frozen C8 counts.

### RMA-C8.8 — Diagnostic outcome

Actual output:

    {
      "associativity": 64,
      "composition": 1296,
      "controls": 32,
      "covariance": 108,
      "ledger": 4,
      "rotation": 3,
      "scalar": 300
    }

Total counted diagnostic cases:

    1807

Latest maker rerun of the Part 2 source:

    17 pytest tests passed

Previous Part 2 statement coverage record:

    275/275 statements

    100 percent

The latest rerun did not repeat the coverage or all A4
tooling checks.

Proof pointer:
Not applicable to the execution record.

Exact check:

    python -m rma.check

    python -O -m rma.check

    python -m pytest -q

Parent: IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: finite_diagnostic.

This section is an execution record, not a universally
quantified mathematical proposition.

Any corresponding formal finite fixture proposition
must be separately labelled PROPOSAL until compiled.

Simulation: Yes, synthetic mathematical fixtures.
No empirical physical measurement is asserted.

## 11. RMA-C9 — Restricted scalar generator

Milestone: M01.

Carrier:
d=2.

Inputs:

    x,y,k,lambda in Q

Hypotheses:

    0<k<4

    0<=lambda<1

Declared realization:

    x = current Reader coordinate

    y = preceding Reader coordinate

    u = next Reader coordinate

    mass normalization = 1

    external source = 0

    restoring coefficient = k

The restricted scalar update is:

    (1+lambda)*(u-x)
    =
    (1-lambda)*(x-y)-k*x

Define:

    a=(2-k)/(1+lambda)

    b=-(1-lambda)/(1+lambda)

    c=b-1

    A=[[a,b],[1,0]]

    H=[[lambda*a*a, lambda*a*c],
       [lambda*a*c, lambda*c*c]]

    G=[[1,(k-2)/2],
       [(k-2)/2,1]]

    z=(x,y)

    u=a*x+b*y

    z'=(u,x)

    rho=lambda*(u-y)^2

Source:
IFP ME v2.6, page 3, Reader update and Tape append.

The reduction to this scalar sector is a declared
restriction. It does not establish full sector
admissibility in the coupled mother equation.

### RMA-C9.1 — Scalar step residual

Statement:

    1+lambda!=0

    A*z=(u,x)

    (1+lambda)*(u-x)
    =
    (1-lambda)*(x-y)-k*x

Proof sketch:
1. The declared domain gives 1+lambda>0.
2. Multiply u=a*x+b*y by 1+lambda.
3. Substitute the definitions of a and b.
4. Rearrange the equality.
5. The second endpoint coordinate is x.

Parent: none in Toledo for the restricted scalar update;
IFP ME v2.6, page 3 (declared Reader realization).
Specific scalar realization: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C9.2 — Unique scalar successor

Hypotheses:
In addition to RMA-C9.1, supply v in Q satisfying:

    (1+lambda)*(v-x)
    =
    (1-lambda)*(x-y)-k*x

Statement:

    v=u

Proof sketch:
1. Subtract the two update equations.
2. Obtain (1+lambda)*(v-u)=0.
3. The coefficient is nonzero.
4. Divide by that coefficient.

Parent: local RMA-C9.1 (registry PROPOSAL); IDM:DECISION
(IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C9.3 — Quadratic append

Statement:

    H^T=H

    quad(H,z)=rho

    rho>=0

Proof sketch:
1. Symmetry follows from the displayed entries.
2. Expand quad(H,z).
3. Factor it as lambda*(a*x+c*y)^2.
4. Since c=b-1, the factor is u-y.
5. Nonnegative lambda and a rational square give rho>=0.

Parent: EQ-009/E.01.v1.
Specific quadratic append: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C9.4 — Scalar Tape balance

Hypotheses:
The scalar definitions and domain above.

Statement:

    quad(G,z)=quad(G,z')+rho

Proof sketch:
1. Expand the left-side difference:
   quad(G,z)-quad(G,z')=
   (y-u)*(y+u+(k-2)*x).
2. The scalar recurrence gives:
   u+y+(k-2)*x=-lambda*(u-y).
3. Substitute this identity into the expanded difference.
4. Obtain lambda*(u-y)^2=rho.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo); EQ-009/E.01.v1.
Specific scalar balance: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C9.5 — Matrix form of scalar balance

Statement:

    H=G-A^T*G*A

Proof sketch:
1. Apply RMA-C9.4 to each seed in Seeds(2).
2. Use RMA-C9.3 to identify rho.
3. Move the successor quadratic term to the left.
4. Both matrices are symmetric.
5. Apply RMA-C2.4.

Parent: RMA-C9.3; RMA-C9.4; IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C9.6 — Positive retention metric

Hypotheses:
The declared scalar domain and a supplied nonzero z=(x,y).

Statement:

    quad(G,z)>0

Exact rational certificate:

    quad(G,z)
    =
    (k/4)*(x+y)^2
    +((4-k)/4)*(x-y)^2

Proof sketch:
1. Expand the two rational squares.
2. Their sum equals x*x+(k-2)*x*y+y*y.
3. Both coefficients are strictly positive.
4. If both squares vanish, then x+y=x-y=0.
5. This implies x=y=0, contrary to the hypothesis.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo).
Specific metric certificate: none in Toledo.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C9.7 — Explicit restricted inverse

Hypotheses:
The declared scalar domain.

Statement:

    b!=0

Define:

    V=[[0,1],[1/b,-a/b]]

Then:

    A*V=I_2

    V*A=I_2

Proof sketch:
1. The domain gives 1-lambda>0 and 1+lambda>0.
2. Thus b!=0.
3. Multiply A and V in both orders.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Scope restriction:
The active scalar matrix has an inverse.
The append-bearing RMA operator does not acquire a
Tape-erasing inverse from this fact.

Python correspondence:
src/rma/scalar.py: scalar_step, metric
tests/test_scalar.py
src/rma/check.py: scalar

## 12. RMA-C10 — Finite adaptive matrix fields

Milestone: M03 restricted scope.

Carrier:
A supplied dimension d>=1, state vector z in Vec(d),
ordered finite Tape T, finite context sequence.

Let:

    contexts=[c_0,...,c_(n-1)]

The context carrier is explicitly declared by the caller.

Let select be a supplied deterministic, total rule on
the inputs encountered during the finite execution.

For each encountered input:

    select(z,T,c)=P(A,Hlist)

where the returned operator has dimension d.

Define execution recursively:

    state_0=z

    tape_0=T

    op_i=select(state_i,tape_i,c_i)

    (state_(i+1),tape_(i+1))
        =run(op_i,state_i,tape_i)

    word_i=[op_0,...,op_(i-1)]

The selector is supplied, not autonomously derived.

The supplied mathematical Tape is the selector's declared
accessible input. It is not identified with unrestricted
physical agency access to the universal Tape.

### RMA-C10.1 — Executed-word replay

Statement:

For the supplied finite execution:

    run(fold(word_n),z,T)=(state_n,tape_n)

Proof sketch:
1. The empty prefix agrees with the identity action.
2. Append the actual selected operator at step i.
3. Apply RMA-C1.1 to the prefix and selected operator.
4. Induct over the finite context sequence.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo); none in Toledo
for this supplied adaptive-execution construction.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C10.2 — Tape prefix preservation

Statement:

For each i in [0,...,n]:

    tape_i = T ++ suffix_i

where suffix_0=[] and:

    suffix_(i+1)
        =suffix_i ++ read(forms(op_i),state_i)

Consequently:

    length(tape_i)>=length(T)

    first(length(T),tape_i)=T

Proof sketch:
1. The initial Tape has empty added suffix.
2. Each action appends its finite readout list.
3. List associativity preserves the initial prefix.
4. Induct over the supplied context sequence.

Parent: EQ-009/E.01.v1; IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C10.3 — Finite execution composition

Hypotheses:
Two supplied finite context lists C and D.

The same deterministic selector is used.

The second execution receives the exact endpoint and
Tape of the first execution.

Statement:

    execute(C ++ D,z,T)
    =
    execute(D,execute(C,z,T))

Equality includes the endpoint, Tape and concatenated
executed operator word.

The right side uses the natural concatenation of the
two returned operator words.

Proof sketch:
1. The empty initial context list has no effect.
2. Separate the first transition of a nonempty prefix.
3. Determinism gives the same selected operator.
4. Apply finite induction on the prefix length.
5. Ordered execution records concatenate.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo); none in Toledo
for this supplied adaptive-execution construction.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C10.4 — Adaptive nonidentification witness

Carrier:
d=2, one supplied context.

Define:

    quiet=scalar_step(2,0)

    loss=scalar_step(2,1/2)

    z=(1,1)

    select(z,T,c)=
        loss if length(T)>0 and last(T)>c
        quiet otherwise

Use:

    c=0

    T0=[]

    T1=[1]

Statement:

    select(z,T0,0)=quiet

    select(z,T1,0)=loss

The respective endpoints are:

    endpoint_0=(-1,1)

    endpoint_1=(-1/3,1)

Therefore:

    endpoint_0!=endpoint_1

Proof sketch:
1. The empty Tape selects quiet.
2. The positive last entry selects loss.
3. Substitute the scalar rotation matrices.
4. Evaluate both on z=(1,1).
5. The first endpoint components differ.

Parent: weld/E.06.v1 (noncollapse); local RMA-C9
(registry PROPOSAL); none in Toledo for this selector witness.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Conclusion scope:
This is a counterexample to a state-only representation
of this particular supplied history-sensitive selector.

It is not a counterexample to the complete IFP dynamics.

### RMA-C10.5 — Autonomous field closure obligation

Status: OPEN.

For a proposed finite retained representation q, the
required statement is the commuting transition relation:

    q(F(s,u,c,T))=F_rma(q(s),u,c,T)

together with preservation of every declared required
readout over the supplied finite horizon.

Missing:

- A fully declared admissible source-state carrier.
- A derived transition-selection rule.
- Proof of the commuting successor relation.
- Proof of preservation of required readouts.

RMA-C10.1 does not discharge these obligations.

Parent: weld/M.02.v1; weld/E.06.v1.
Tier: OPEN.

Python correspondence:
src/rma/field.py: fold_word, run_field
tests/test_field.py: test_adaptive_field, test_invalid_selector

## 13. RMA-C11 — Ordered-history separation in the scalar sector

Milestone: M04.

Carrier:
d=2, words of length four.

Definitions:

    Q0=scalar_step(2,0)

    L0=scalar_step(2,1/2)

    p=fold([L0,Q0,Q0,Q0])

    q=fold([Q0,Q0,L0,Q0])

    z=(1,1)

### RMA-C11.1 — Equal endpoint and aggregate

Statement:

    endpoint(p)=endpoint(q)=[[1,0],[0,1/3]]

    aggregate(p)=aggregate(q)=[[0,0],[0,8/9]]

Proof sketch:
1. Q0 has endpoint [[0,-1],[1,0]].
2. L0 has endpoint [[0,-1/3],[1,0]].
3. Multiply each four-step word in execution order.
4. Both endpoint products equal the displayed matrix.
5. Apply the fixed G=I_2 ledger from RMA-C4.1.

Parent: RMA-C4.1; RMA-C9.5; weld/M.03.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C11.2 — Unequal ordered history

Statement:

    read(forms(p),z)=[8/9,0,0,0]

    read(forms(q),z)=[0,0,8/9,0]

Hence:

    E1(p,q)

    not E2(p,q)

Proof sketch:
1. Every quiet step appends zero.
2. The lossy step in p acts on (1,1).
3. The lossy step in q acts on (-1,-1).
4. Both append 8/9.
5. The append occurs at different list indices.
6. Therefore the ordered lists differ.

Parent: EQ-009/E.01.v1; weld/E.06.v1; RMA-C2.1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C11.3 — Finite aggregate collision certificate

Hypotheses:
The definitions and results of RMA-C11.1 and C11.2.

Define:

    encode(p)=(endpoint(p),aggregate(p))

    target(p)=read(forms(p),z)

Statement:

    encode(p)=encode(q)

    target(p)!=target(q)

Therefore, for any supplied candidate decoder D on the
common encoded value, both equalities cannot hold:

    D(encode(p))=target(p)

    D(encode(q))=target(q)

Proof sketch:
1. Equal inputs to a function have equal outputs.
2. The required target outputs are unequal.
3. A single decoder value cannot equal both targets.

Parent: weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

This witness concerns ordered quadratic append records.

It does not establish that all possible physical history
differences must be recorded by the scalar append.

Python correspondence:
src/rma/check.py: order distinction
tests/test_core.py: test_composition_and_equivalence

## 14. RMA-C12 — Finite quotient admission

Milestones: M03 and M04 candidate extension.

This proposition specifies a checkable finite-state
admission certificate without assuming a universal
linear matrix representation.

Carrier:

    States=[s_0,...,s_(N-1)]

    Contexts=[c_0,...,c_(C-1)]

    Labels=[0,...,R-1]

where N>=1, C>=1, R>=1 are supplied finite integers.

Declare a finite transition table:

    f[i,j] in Idx(N)

for every i in Idx(N), j in Idx(C).

Declare a proposed quotient map:

    q[i] in Idx(R)

Declare a finite question family of length M.

Its complete readout table is:

    obs[i,k] in Q

for every i in Idx(N), k in Idx(M).

Declare a representative table:

    rep[a] in Idx(N)

for each a in Idx(R).

Require:

    q[rep[a]]=a

Define the proposed quotient transition:

    fq[a,j]=q[f[rep[a],j]]

Define its readout table:

    oq[a,k]=obs[rep[a],k]

### RMA-C12.1 — One-step finite quotient certificate

Hypotheses:

For every i,i' in Idx(N), with q[i]=q[i'], require:

    q[f[i,j]]=q[f[i',j]]

for each j in Idx(C).

Also require:

    obs[i,k]=obs[i',k]

for each k in Idx(M).

Statement:

For each i in Idx(N) and j in Idx(C):

    q[f[i,j]]=fq[q[i],j]

For each i in Idx(N) and k in Idx(M):

    obs[i,k]=oq[q[i],k]

Proof sketch:
1. Let a=q[i].
2. The representative has q[rep[a]]=a.
3. Apply the checked transition equality to i and rep[a].
4. Apply the checked readout equality to the same pair.
5. Substitute the definitions of fq and oq.

Parent: weld/M.02.v1; weld/M.03.v1; weld/E.06.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C12.2 — Finite-horizon quotient preservation

Hypotheses:
RMA-C12.1 holds.

Supply a finite context-index sequence:

    jlist=[j_0,...,j_(L-1)]

with every j_i in Idx(C).

Supply an initial state index i_0 in Idx(N).

Define:

    a_0=q[i_0]

    i_(n+1)=f[i_n,j_n]

    a_(n+1)=fq[a_n,j_n]

for n=0,...,L-1.

Statement:

For each n in [0,...,L]:

    q[i_n]=a_n

For each n in [0,...,L] and k in Idx(M):

    obs[i_n,k]=oq[a_n,k]

Proof sketch:
1. The initial quotient equality holds by definition.
2. Use the commuting transition identity at step n.
3. Induct over the supplied context sequence.
4. Apply the readout identity at every reached index.

Parent: weld/M.02.v1; weld/M.03.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C12.3 — Finite refusal certificate

Hypotheses:
Supply i,i' in Idx(N) satisfying q[i]=q[i'].

Supply either:

    j in Idx(C)

with:

    q[f[i,j]]!=q[f[i',j]]

or:

    k in Idx(M)

with:

    obs[i,k]!=obs[i',k]

Statement:

The proposed quotient cannot satisfy both the deterministic
successor relation and required readout preservation on
the supplied finite tables.

Proof sketch:
1. Equal quotient labels require equal quotient successors
   under the same context.
2. The first witness violates that requirement.
3. Equal quotient labels require equal required readouts.
4. The second witness violates that requirement.
5. Either witness is sufficient to refuse admission.

Parent: weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Implementation status:
Not included in the current Part 2 package.

Required next Python deliverables:

    finite quotient certificate checker

    finite-horizon execution checker

    positive and negative quotient fixtures

Freeze those fixtures before execution.

A finite-table closure result does not establish that
a complete IFP state admits such a table representation.

## 15. RMA-C13 — Adaptive replay under state reduction

Milestones: M03 and M04 candidate extension.

Carrier:
A supplied finite transition system satisfying RMA-C12.

Add a finite ordered record table:

    append[i,j]

where every append[i,j] is a supplied finite ordered list
of rational records.

The transition system may encode the accessible history
needed by its selector in its finite state index.

Do not assume that the active vector alone is sufficient.

### RMA-C13.1 — Ordered append admissibility

Hypotheses:
RMA-C12.1 holds.

For every i,i' in Idx(N) with q[i]=q[i'], and each
j in Idx(C), require:

    append[i,j]=append[i',j]

Define:

    append_q[a,j]=append[rep[a],j]

Statement:

For every i in Idx(N), j in Idx(C):

    append[i,j]=append_q[q[i],j]

Proof sketch:
1. Select representative rep[q[i]].
2. It has the same quotient label as i.
3. Apply the checked ordered-append equality.

Parent: EQ-009/E.01.v1; weld/E.06.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C13.2 — Ordered finite-horizon replay

Hypotheses:
RMA-C12.1 and RMA-C13.1 hold.

Supply the finite context sequence and initial state
of RMA-C12.2, and a finite initial Tape T.

Define:

    full_tape_0=T

    quotient_tape_0=T

    full_tape_(n+1)
        =full_tape_n ++ append[i_n,j_n]

    quotient_tape_(n+1)
        =quotient_tape_n ++ append_q[a_n,j_n]

for n=0,...,L-1.

Statement:

For each n in [0,...,L]:

    q[i_n]=a_n

    full_tape_n=quotient_tape_n

Proof sketch:
1. Both initial Tapes agree.
2. RMA-C12.2 preserves quotient-state equality.
3. RMA-C13.1 gives equal appended lists at each step.
4. Concatenation preserves the Tape equality.
5. Use induction over the supplied finite horizon.

Parent: weld/M.02.v1; weld/E.06.v1; EQ-009/E.01.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

### RMA-C13.3 — Refusal despite equal endpoint

Hypotheses:
Supply i,i' and j such that:

    q[i]=q[i']

    q[f[i,j]]=q[f[i',j]]

but:

    append[i,j]!=append[i',j]

Statement:

The proposed quotient preserves the specified successor
label for this pair but cannot reproduce both ordered
append lists from that same label and context.

Proof sketch:
1. The quotient receives equal input labels and context.
2. Its deterministic append rule returns one list.
3. The original system requires two unequal lists.
4. Therefore at least one original ordered append
   cannot be reproduced.

Parent: weld/E.06.v1; EQ-009/E.01.v1.
Tier: Th_coqc (custodian report; registry admission PROPOSAL).

Implementation status:
Not included in the current Part 2 package.

Required next Python deliverables:

    ordered append quotient checker

    finite replay verifier

    endpoint-equal / Tape-different negative control

## 16. Explicit open obligations

### O01 — Full IFP realization

Milestones: M01, M03.

Missing statement:

The complete admissible IFP successor, including the
declared coupled sectors and context, factors through
the proposed finite RMA representation.

The restricted scalar residual in RMA-C9 does not
prove this statement.

Parent: weld/M.02.v1.
Status: OPEN.

### O02 — Section construction

Milestone: M04.

Missing statement:

For a supplied finite rational matrix P, a terminating
exact algorithm returns a matrix D satisfying:

    P*D*P=P

including rank-deficient and zero-rank inputs.

The produced D must be checked by finite multiplication.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo).
Status: OPEN.

### O03 — Complete basis construction

Milestone: M04.

Missing statement:

The executable query-basis algorithm terminates and
returns the full certificates required by RMA-C6.4.

A row-span reconstruction test alone does not establish
the independence and minimum-dimension claims.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo).
Status: OPEN.

### O04 — Physical access

Milestone: M04.

Missing statement:

The declared physical agency has access to a sufficient
set of readouts satisfying the mathematical certificates.

No arbitrary linear projection is assumed physically
available.

Parent: weld/E.06.v1.
Status: OPEN.

### O05 — General rotation classification

Milestone: M05.

Missing statement:

For a declared admissible finite family of IFP transitions,
identify and certify the invariant coordinate subspaces
and sufficient query spaces under allowed compositions.

A valid certificate must specify:

    finite transition family

    candidate subspace representation

    finite invariance checks

    required readout family

    reconstruction or noncollapse witness

RMA-C7 establishes only restricted scalar candidates.

Parent: weld/M.03.v1. Historical background EQ-001/P.11.v1:
unverified, tier untagged.
Status: OPEN.

### O06 — Number-genesis bridge

Milestone: M05 optional research extension.

Missing statement:

A root-derived retained structure, together with its
declared finite readout, identifies the claimed
number-theoretic object without presupposing that object.

A state failing to return within a finite horizon does
not identify irrationality or transcendence.

No open number-theoretic problem is claimed solved.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo);
none in Toledo for the proposed number-genesis bridge.
Status: OPEN.

### O07 — Computational measurements

Milestone: M06.

Missing task:

Freeze and execute a concrete finite workload.

Record:

    exact input parameters

    operation counts

    state storage

    Tape storage

    query and decoder storage

    metadata storage

    exact output error

Report each comparator's parameters beside its measured
counts.

No comparator is an acceptance judge.

No comparative superiority claim is proposed.

Status: OPEN.

### O08 — Registry and duplicate search

Milestone: M07.

Missing tasks:

- Search existing Toledo and IDM objects.
- Search equivalent finite composition constructions.
- Identify duplicates before assigning canonical names.
- Register only objects accepted at their stated tier.

No mathematical priority claim is asserted.

Status: OPEN.

### O09 — Horizontal reproduction and release

Milestone: M08.

Missing tasks:

- Independent custodian formalization.
- Assumption-closed compilation.
- Claim-to-formal-statement inspection.
- Independent exact diagnostic reproduction.
- Complete A4 acceptance.
- Leak check.
- Private repository verification.
- Founder release decision.

Status: HOLD.

## 17. Axiom Guardian contract

| Construct | Declared premise | Class | Status | Effect if changed |
|---|---|---|---|---|
| Finite rational matrices | Supplied finite coordinate carrier | B | IDM realization | A new carrier requires a new proof |
| Matrix composition | Finite transformation representation | B | Derived from declared operator action | General adaptive dynamics may not have one global matrix |
| Ordered append | Prior records retained without overwrite | B | Inherited Tape semantics | Deletion would violate the declared Tape contract |
| Quadratic readout | Symmetric rational forms | B | Declared representation | Other readouts require separate certificates |
| Scalar generator | Unit normalized mass and zero source | B | Restricted realization | Coupled sectors require a new derivation |
| k and lambda | Supplied admissible parameters | B | Declared choices | Different parameters change the resulting dynamics |
| Coordinate change | Supplied two-sided inverse | B | Algebraic representation | Singular changes require sufficiency analysis |
| Query compression | Known finite word and linear reconstruction | B | Restricted proposal | Other encoding classes change the minimality question |
| Adaptive selector | Supplied deterministic finite-execution rule | B | Declared choice | Autonomous selection requires O01 |
| Finite quotient | Supplied finite carrier and representative table | B | Candidate readout representation | Failed certificates refuse admission |
| External matrix-field methods | Finite operator composition | A/C | Comparison and inspiration only | No effect on the proposed derivations |

No external physical law is used as a derivational premise.

No analytic limiting construction is used.

No completed unbounded history object is required.

No fixed universal damping coefficient is asserted.

No physical access is inferred from the existence of a
mathematical projection.

No Tape deletion is authorized by aggregation, compression
or quotient admission.

## 18. Formal acceptance inventory

The custodian may choose its own Coq file organization.

The following proposed identifiers are stable semantic
targets, not proof implementations.

| Statement ID | Proposed formal identifier | Milestone |
|---|---|---|
| C1.1 | rma_c1_1_compose_run | M02 |
| C1.2 | rma_c1_2_assoc | M02 |
| C1.3 | rma_c1_3_identity | M02 |
| C1.4 | rma_c1_4_append_noninverse | M02 |
| C1.5 | rma_c1_5_word_fold | M02 |
| C1.6 | rma_c1_6_symmetry | M02 |
| C2.1 | rma_c2_1_equivalence_chain | M02 |
| C2.2 | rma_c2_2_aggregate_compose | M02 |
| C2.3 | rma_c2_3_congruence | M02 |
| C2.4 | rma_c2_4_form_witness | M02 |
| C2.5 | rma_c2_5_operator_witness | M02 |
| C2.6 | rma_c2_6_strictness | M02 |
| C3.1 | rma_c3_1_coordinate_action | M02 |
| C3.2 | rma_c3_2_coordinate_compose | M02 |
| C3.3 | rma_c3_3_coordinate_roundtrip | M02 |
| C4.1 | rma_c4_1_fixed_ledger | M02 |
| C4.2 | rma_c4_2_endpoint_aggregate | M02 |
| C4.3 | rma_c4_3_variable_ledger | M02 |
| C4.4 | rma_c4_4_evaluated_ledger | M02 |
| C5.1 | rma_c5_1_residual_certificate | M04 |
| C5.2 | rma_c5_2_quadratic_decoder | M04 |
| C5.3 | rma_c5_3_finite_necessity | M04 |
| C5.4 | rma_c5_4_noncollapse_witness | M04 |
| C5.5 | rma_c5_5_ordered_decoder | M04 |
| C5.6 | rma_c5_6_endpoint_decoder | M04 |
| C5.7 | rma_c5_7_row_factor | M04 |
| C6.1 | rma_c6_1_quadratic_lift | M04 |
| C6.2 | rma_c6_2_linear_decode | M04 |
| C6.3 | rma_c6_3_coefficient_witness | M04 |
| C6.4 | rma_c6_4_minimum_dimension | M04 |
| C6.5 | rma_c6_5_finite_seed_minimum | M04 |
| C7.1 | rma_c7_1_two_tick | M05 |
| C7.2 | rma_c7_2_prefix_parity | M05 |
| C7.3 | rma_c7_3_diagonal_history | M05 |
| C7.4 | rma_c7_4_two_queries | M05 |
| C7.5 | rma_c7_5_parity_rank | M05 |
| C7.6 | rma_c7_6_mixed_rank_witness | M05 |
| C9.1 | rma_c9_1_scalar_residual | M01 |
| C9.2 | rma_c9_2_scalar_unique | M01 |
| C9.3 | rma_c9_3_quadratic_append | M01 |
| C9.4 | rma_c9_4_tape_balance | M01 |
| C9.5 | rma_c9_5_matrix_balance | M01 |
| C9.6 | rma_c9_6_positive_metric | M01 |
| C9.7 | rma_c9_7_scalar_inverse | M01 |
| C10.1 | rma_c10_1_replay | M03 |
| C10.2 | rma_c10_2_tape_prefix | M03 |
| C10.3 | rma_c10_3_execution_append | M03 |
| C10.4 | rma_c10_4_history_sensitive | M03 |
| C11.1 | rma_c11_1_collision_aggregate | M04 |
| C11.2 | rma_c11_2_collision_order | M04 |
| C11.3 | rma_c11_3_collision_decoder | M04 |
| C12.1 | rma_c12_1_quotient_step | M03 |
| C12.2 | rma_c12_2_quotient_horizon | M03 |
| C12.3 | rma_c12_3_quotient_refusal | M03 |
| C13.1 | rma_c13_1_append_admission | M04 |
| C13.2 | rma_c13_2_ordered_replay | M04 |
| C13.3 | rma_c13_3_append_refusal | M04 |

Inventory count:

    57 mathematical proposition groups

Some groups contain multiple conclusions and may require
multiple independently compiled declarations.

C8 is a finite execution record.

C6.6 and C10.5 are explicit open obligations.

No proof has been compiled by the maker.

The custodian reports 57 accepted formal groups after C4.3
reconciliation: 57 EXACT, zero strengthened hypotheses.
Actual declaration names and compilation logs are custodian-owned;
the identifiers in the table are semantic targets, not verified names.

## 19. Milestone acceptance boundary

| Milestone | Required restricted statement groups | Current status |
|---|---|---|
| M01 | C9.1-C9.7 | Formal gate reported PASS; other A4 gates pending |
| M02 | C1.1-C1.6, C2.1-C2.6, C3.1-C3.3, C4.1-C4.4 | Formal gate reported PASS with C4.3 local clarification |
| M03 | C10.1-C10.4, C12.1-C12.3 | Restricted formal gate reported PASS; full factorization OPEN |
| M04 | C5.1-C5.7, C6.1-C6.5, C11.1-C11.3, C13.1-C13.3 | Restricted formal gate reported PASS; construction and access OPEN |
| M05 | C7.1-C7.6 | Restricted formal gate reported PASS; general classification OPEN |
| M06 | O07 | OPEN |
| M07 | O08 | OPEN |
| M08 | O09 | HOLD |

Every milestone additionally requires the Axiom Guardian
audit, valid lineage, exact execution and applicable A4
acceptance.

The custodian must record which individual conclusions
are discharged.

A compiled weaker statement cannot close a stronger
statement under the same identifier.

Finite fixture proofs cannot substitute for general
finite-dimensional algebraic claims.

## 20. Maker handoff

Decisions introduced in this statement contract:

1. Preserve the original C1-C8 claim families.
2. Separate the scalar generator into C9.
3. Separate supplied adaptive execution into C10.
4. Promote the ordered-history collision to explicit
   finite witness propositions in C11.
5. Add finite quotient admission and ordered replay
   candidates in C12-C13.
6. Replace unrestricted decoder-existence arguments with
   explicit section and reconstruction certificates.
7. Separate constructive query upper bounds from formal
   minimum-dimension results.
8. Remove all formal implementation files from the
   maker's delivery responsibility.

Known limitations:

- C12-C13 now have finite-table implementation and reported formal acceptance.
- General section and basis construction remain OPEN.
- The custodian reports the finite rank conclusions accepted;
  universal basis construction remains OPEN.
- Zero-dimensional auxiliary shapes require explicit
  treatment in the custodian's formal representation.
- Python test coverage must be updated for new APIs.
- The full physical realization remains OPEN.
- No registry registration has been performed.
- No global mathematical novelty determination is made.

The executable revision implements C12-C13 and exposes the C6
certificates. The C8 fixture record remains unchanged.

End of formal statement contract.
