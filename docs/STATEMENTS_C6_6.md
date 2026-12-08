<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# rma — STATEMENTS addendum C6.6: finite certificate construction

Author: Yaoharee Lahtee
Repository: https://github.com/morrocwi/rma
Baseline: accepted v0.3.1
Status: NEW DERIVATION / PROPOSAL
Milestone: M04; associated obligation O02

This addendum does not modify STATEMENTS.md or STATEMENTS_v0.3.1.md.
It proposes a precise specification of the constructor already present
in src/rma/readout.py and src/rma/certificates.py. The custodian owns
all formal implementation and acceptance. The accepted C6.4 finite
factorization lower bound is reused, not reproved under a new name.
Internal RMA dependencies have registry status PROPOSAL even when
their formal tier has been accepted by the custodian.

## 1. Source and lineage

The source of the executable algorithm is the accepted v0.3.1 package:

- src/rma/readout.py: _coordinates, query_basis, linear_sufficient.
- src/rma/certificates.py: Rect, BasisCertificate.valid,
  basis_certificate, form_certificate, section, residual.
- STATEMENTS_v0.3.1.md: C5.1-C5.7, C6.1-C6.6 and O02/O03.

Canonical registry name search: Gaussian elimination, row reduction,
row span, right inverse, generalized inverse, rank factorization,
linear independence, basis construction. No directly matching named
canonical object was located in that search. This is not an exhaustive
semantic duplicate audit. The construction is standard finite rational
elimination and is not asserted to be mathematically novel.

weld/E.06.v1 is a verified canonical sufficiency/noncollapse parent.
It licenses the question-relative objective, not the elimination method.
IDM:READOUT, IDM:FOLD and IDM:DECISION are IDM axioms, not Toledo codes.
Specific construction parent: none in Toledo.

## 2. Shared definitions and carrier

Definition D66.1 — Explicit finite shapes.

Let p,n,m,s,r be supplied nonnegative natural numbers. Mat(p,n)
contains p rows each of length n, with entries in Q. Shapes remain
explicit when either dimension is zero. Vec(n) is a rational column
vector of length n. Row(n) is its row counterpart. All equalities of
rational entries are rational equality, not equality of encodings.

    Idx(n) = [0,...,n-1]
    I_n[i,j] = 1 if i=j, else 0
    O_(p,n)[i,j] = 0
    (A*B)[i,j] = SUM(k in Idx(n), A[i,k]*B[k,j])

The product above has shape (p,s) for A:(p,n), B:(n,s).
Empty sums equal zero; I_0 is the unique (0,0) matrix.
The transpose swaps explicit shape dimensions even when empty.
Concatenation of rows or columns preserves their specified order.

For the RMA interpretation only, d>=1 and s=d*(d+1)/2.
For each H in Sym(d), row(H) is the lexicographic upper-triangle
coefficient row of C6.1, including doubled off-diagonal entries.
For z in Vec(d), lift(z) is the ordered list of products z[i]*z[j].
For P(A,Hlist) and a finite ordered scalar Tape T, retain the baseline
operator and append definitions without modification:

    quad(H,z)=row(H)*lift(z)
    run(P(A,Hlist),z,T)=(A*z,T ++ [quad(H,z) for H in Hlist])

The constructor below operates on supplied matrices of query
coefficients. It does not change the original ordered Tape.

Parent: IDM:READOUT (IDM axiom, not yet in Toledo).
Tier: Definition.

Definition D66.2 — Finite elimination with shadow certificate.

Inputs: A in Mat(p,n), t in Vec(p). The system is A*x=t.
Use the following deterministic augmented-row algorithm:

    M := [A | t]                     # shape (p,n+1)
    E := I_p                         # proof-only shadow
    pivot_columns := []
    k := 0
    for c in Idx(n):                 # exactly n outer iterations
        search rows k,...,p-1 in ascending order
        if no row has M[i,c]!=0:
            continue
        i := first such row
        swap rows i and k in M and E
        v := M[k,c]
        divide row k of M and E by v
        for j in Idx(p):
            if j!=k and M[j,c]!=0:
                a := M[j,c]
                row j := row j - a*row k, in both M and E
        append c to pivot_columns
        k := k+1
    Abar := first n columns of M
    tbar := last column of M

The scalar v and each a are read before the corresponding update.
Each row operation is applied to every entry of the row.
The shadow E is not used to select pivots or produce the solution.

After the loop:

    if some i in Idx(p) has Abar[i,:]=0 and tbar[i]!=0:
        i := first such index
        return Refused(E[i,:])
    else:
        x := zero vector of length n
        for j in Idx(k):
            x[pivot_columns[j]] := tbar[j]
        return Solved(x)

Structural recursion contract for independent formalization:

    eliminate(fuel,c,k,M,E,pivots):
        if fuel=0: return (k,M,E,pivots)
        perform the column-c transition specified above
        return eliminate(fuel-1,c+1,k_new,M_new,E_new,pivots_new)

    initial call: eliminate(n,0,0,[A|t],I_p,[])
    invariant: c+fuel=n, 0<=k<=min(c,p)
    decreasing measure: fuel

The search for a pivot uses structural recursion on the finite list
[k,...,p-1], stopping at the first nonzero entry or exhaustion. The
clearing pass recurses on Idx(p); row updates recurse on finite entry
lists. The final refusal search recurses on Idx(p). Constructing the
solution recurses on the pivot list, assigning each pivot once. Each
helper's measure is the length of its remaining list; every recursive
call consumes its head. The greedy selection and the final two solve
loops in C6.6e-f likewise recurse on remaining input rows or remaining
basis indices. These are nested finite recursions, not an assumed
termination oracle. No recursion depends on rational magnitudes.

The existing Python routine _coordinates(rows,target) represents A
by its n columns, and t by target. It performs these same operations
on M, without storing E, and returns None for Refused or x for Solved.

The specification with E is a proof refinement, not a claim that the
current Python API exposes E or the refusal row. No additional physical
assumptions are introduced by the shadow state.

Parent: IDM:FOLD and IDM:DECISION (IDM axioms, not yet in Toledo).
Specific elimination: none in Toledo.
Tier: Definition.

## 3. RMA-C6.6a — Elementary row-operation invariant

Carrier: D66.1-D66.2, A:(p,n), t:(p,1), M:(p,n+1), E:(p,p).

Hypotheses: supply any prefix of the actual row operations in D66.2.
Every division uses its nonzero selected pivot. A swap uses valid row
indices. An addition uses different source and destination rows.

Statement: at every such finite prefix, M=E*[A|t]. There exists an
explicit inverse V:(p,p) with E*V=V*E=I_p. V is obtained by undoing
the recorded elementary operations in reverse order. Consequently,
for any supplied x in Vec(n), A*x=t iff Abar*x=tbar, where Abar,tbar
are the two blocks of the current M.

Proof sketch:
1. Initially E=I_p, V=I_p and M=[A|t].
2. Each elementary operation is left multiplication by a matrix U.
3. A swap is self-inverse; division by v is inverted by multiplication by v.
4. Adding a multiple of a different row is inverted by subtracting it.
5. Update E to U*E and V to V*U_inverse; both inverse identities persist.
6. Multiply a transformed system by V to obtain the original system.
7. Induct on the supplied finite operation prefix.

Parent: IDM:FOLD (IDM axiom, not yet in Toledo); none in Toledo for the construction.
Tier: PROPOSAL.

## 4. RMA-C6.6b — Pivot invariant and finite termination

Carrier: D66.2, with j processed columns, 0<=j<=n; k pivots.

Hypotheses: execute the specified first-nonzero pivot rule; no tolerance,
external rank decision or unbounded search.

Statement: after processing the first j columns:

    0<=k<=min(j,p)
    length(pivot_columns)=k
    0<=pivot_columns[0]<...<pivot_columns[k-1]<j
    M[i,pivot_columns[h]] = 1 if i=h, else 0
        for i in Idx(p), h in Idx(k)
    M[i,c]=0 for k<=i<p and 0<=c<j

The ordering condition is vacuous for zero pivots. At j=n, every
coefficient row below k is zero. Exactly n outer iterations occur.
There are at most min(p,n) successful pivots, hence at most min(p,n)
swaps, min(p,n) row divisions, and min(p,n)*max(p-1,0) row additions.
The pivot-search scans examine at most n*p candidate entries;
clearing scans examine at most p*min(p,n) row indices. The final
inconsistency scan examines at most p*(n+1) entries. All row updates
have finite width n+1 (plus p for the proof-only shadow).

Proof sketch:
1. At j=0, k=0 and the invariant is vacuous.
2. A skipped column is zero in the unpivoted rows by the search rule.
3. A successful pivot is taken from an unpivoted row.
4. Such a row is zero in all earlier processed columns.
5. Normalization and clearing create a new unit pivot column without changing earlier pivots.
6. Increment k at most once, and never beyond p or j+1.
7. Induct on j; count the explicitly bounded scans and row operations.

The bounds count row operations and scans, not bit complexity or
wall-clock time. Rational numerator/denominator growth is not bounded
by the row-operation count alone.

Parent: IDM:FOLD, IDM:DECISION (IDM axioms, not yet in Toledo).
Tier: PROPOSAL.

## 5. RMA-C6.6c — Successful elimination is sound and complete

Carrier: D66.1-D66.2, A:(p,n), t:Vec(p), x:Vec(n).

Hypotheses: valid input shape; exact execution of D66.2.

Statement A: if D66.2 returns Solved(x), then A*x=t.
The nonpivot coordinates of x are zero.

Statement B: for any supplied solution x0 with A*x0=t, D66.2 returns
Solved(x) rather than Refused. No uniqueness of x is asserted.

Proof sketch:
1. By C6.6b, pivot columns are unit columns and lower coefficient rows are zero.
2. The prescribed x yields tbar on each pivot row because free coordinates are zero.
3. The absence of an inconsistency makes tbar zero on every lower row.
4. Thus Abar*x=tbar; C6.6a transports it back to A*x=t.
5. If x0 solves the original system, it solves the transformed one by C6.6a.
6. A zero coefficient row with nonzero tbar would contradict that equality.
7. Therefore a supplied solution excludes the Refused branch.

Parent: C6.6a-C6.6b (local PROPOSAL); IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: PROPOSAL.

## 6. RMA-C6.6d — Refusal is a constructive inconsistency certificate

Carrier: D66.2, u in Row(p).

Hypotheses: valid input shape; D66.2 returns Refused(u).

Statement:

    u*A=0 in Row(n)
    u*t!=0 in Q

For any supplied x in Vec(n), A*x!=t. In conjunction with C6.6c and
the finite termination result, the solver returns either a valid
solution or a valid inconsistency witness, never both. For p=0 the
refusal branch is impossible.

Proof sketch:
1. Choose the first inconsistent transformed row by finite scan.
2. C6.6a identifies that row with u*[A|t].
3. Its coefficient block is zero and its last entry is nonzero.
4. If A*x=t then u*A*x=u*t, giving zero equal to a nonzero value.
5. A solved output and this refusal witness cannot coexist.
6. With p=0 there are no rows to witness inconsistency.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo); weld/E.06.v1 for noncollapse motivation.
Tier: PROPOSAL.

## 7. RMA-C6.6e — Greedy basis selection preserves span and independence

Carrier: supplied W in Mat(m,s), m,s>=0. Its rows are w_i in Row(s).
For i in [0,...,m], let W_i be the first i rows. Greedy algorithm:

    selected := []
    B := empty matrix (0,s)
    for i in Idx(m):
        solve B^T*c = w_i^T using D66.2
        if Refused:
            append i to selected
            append w_i to B
        if Solved:
            keep B and selected unchanged

This is the selection loop in basis_certificate and query_basis.
The solver's input dimensions are p=s, n=current number of selected rows.
Define R_i as the selection matrix of the current ordered indices,
with shape (r_i,i). Let B_i be the current selected matrix (r_i,s).

Hypotheses: exact elimination contract C6.6a-C6.6d.

Statement: for every prefix i, selected is strictly increasing with
entries in Idx(i), B_i=R_i*W_i, and there exist finite matrices
L_i:(i,r_i), Jstar_i:(s,r_i) satisfying

    W_i=L_i*B_i
    B_i*Jstar_i=I_(r_i)

The witnesses are explicitly constructible by the updates below.
The selected rows are independent: for any supplied c in Row(r_i),
c*B_i=0 implies c=0. Furthermore, r_i<=min(i,s), using C6.4's
accepted finite factorization bound (or its auxiliary rank lemma).

Constructive update (proof-only witness, not the current returned J):
- Empty prefix: B_0:(0,s), R_0:(0,0), L_0:(0,0), Jstar_0:(s,0).
- Solved(c): append c^T as a row of L_i; extend R_i by a zero column;
  leave B_i and Jstar_i unchanged.
- Refused(u): set v=u^T/(u*w_i^T); then B_i*v=0 and w_i*v=1.
  Append w_i to B_i; extend L_i by a zero column and append the row
  (0,...,0,1). Extend R_i by a zero column and append the same row
  selecting the new index. Define

    Jstar_(i+1) = [Jstar_i - v*(w_i*Jstar_i) | v]

  with shape (s,r_i+1).

Proof sketch:
1. The initial empty matrices satisfy the identities.
2. In the Solved branch C6.6c represents the new row as c^T*B_i.
3. In the Refused branch C6.6d gives u*B_i^T=0 and u*w_i^T!=0.
4. Thus the normalized v satisfies B_i*v=0 and w_i*v=1.
5. Multiplying the extended B by the displayed Jstar yields block identity I_(r_i+1).
6. The updated selection and span matrices represent all old rows and the new row.
7. A row relation c*B_i=0 multiplied by Jstar_i gives c=0.
8. The rank bound follows from B_i*Jstar_i=I and r_i<=i.
9. Finite induction on i proves the invariant.

Parent: C6.4 (accepted formal result, registry PROPOSAL); C6.6c-C6.6d (local PROPOSAL); none in Toledo for greedy construction.
Tier: PROPOSAL.

## 8. RMA-C6.6f — Total constructor and minimum factorization dimension

Carrier: W:(m,s) as above, B:(r,s), L:(m,r), R:(r,m), J:(s,r).

Hypotheses: valid input shape; exact execution of D66.2 and the greedy
loop; C6.6e. Define the remaining steps, matching basis_certificate:

    R := row selection matrix of selected indices
    for i in Idx(m):
        c_i := solve B^T*c=w_i^T
        row i of L := c_i^T
    for h in Idx(r):
        x_h := solve B*x=e_h in Vec(r)
        column h of J := x_h
    return (W,B,L,R,J)

Statement A: every solve in these two final loops returns Solved;
therefore the constructor returns without an arithmetic failure.

Statement B: the returned certificate satisfies

    W=L*B
    B=R*W
    B*J=I_r
    R*L=I_r
    0<=r<=min(m,s)

Statement C: given any supplied E:(t,s), F:(m,t), t>=0, with W=F*E,
then r<=t. The constructed factorization attains the minimum such
dimension. In the RMA lift, the same holds for competing factorizations
agreeing on the finite Seeds(d) list, by accepted C6.5.

Proof sketch:
1. C6.6e gives a supplied constructive span witness for each w_i.
2. C6.6c excludes failure of the L solves and guarantees W=L*B.
3. The columns of Jstar_m supply solutions to every B*x=e_h.
4. C6.6c excludes failure of the J solves and gives B*J=I_r.
5. Selection gives B=R*W=R*L*B.
6. Multiply by J to obtain R*L=I_r.
7. Apply the accepted C6.4/C6.5 bounds for minimality.

Formal boundary: the Jstar proof witness need not equal the J returned
by elimination. The latter is determined by the zero-free-coordinate
rule. The claim concerns exact rational arithmetic and valid finite
shapes, not host memory exhaustion or interpreter failure.

Parent: C6.4-C6.5 (accepted formal results, registry PROPOSAL); C6.6e (local PROPOSAL).
Tier: PROPOSAL.

## 9. RMA-C6.6g — Constructor resource bounds and degenerate shapes

Carrier: same as C6.6f, m,s>=0. Let r be final basis size.

Hypotheses: run the specified greedy selection and final solve loops.

Statement A: exactly 2*m+r solver calls occur, of which m are
selection, m are decoder construction and r are right inverse
construction. Each selection call has p=s, n<=min(m,s). The decoder
calls have p=s,n=r; right-inverse calls have p=r,n=s.

Thus the total number of successful pivots is at most

    (2*m+r)*min(m,s)

The sharper count uses the actual prefix ranks. A safe bound on
outer iterations of D66.2 across all calls is 2*m*r+r*s.
The validator additionally performs three finite products, whose
shapes are explicit in C6.6f. These counts exclude rational bit costs.

Statement B: when W is zero (including m=0 or s=0), r=0, with

    B=O_(0,s), L=O_(m,0), R=O_(0,m), J=O_(s,0)

and the identities of C6.6f remain well-defined. Conversely r=0
implies W=O_(m,s). No positive-rank input assumption is required.

Statement C: if a supplied factorization W=F*E has inner dimension
t<min(m,s), then r<=t<min(m,s). The same algorithm and identities
apply to these rank-deficient inputs without any extra branch.

Statement D: for D66.2 with p=0, any supplied n>=0 yields
Solved([0 for j in Idx(n)]). For n=0
and p>=0, the result is Solved([]) iff t is the length-p zero vector;
otherwise it is Refused(e_i^T), where i is the first index with
t[i]!=0. The empty vector is the only candidate solution when n=0.

Proof sketch:
1. Count the three explicit finite solve loops.
2. At every prefix the selected-row count is bounded by final r.
3. Use C6.6b for the pivot and scan bounds of each call.
4. A zero row is represented by zero coefficients and never selected.
5. If r=0, W=L*B is the zero matrix by the empty-sum rule.
6. The stated empty shapes satisfy all identities by finite multiplication.
7. Apply C6.6f to the supplied deficient factorization.
8. With p=0 no pivot or refusal row exists; with n=0 no column is processed.
9. In the latter case E=I_p, so the first nonzero t entry yields e_i^T.

Parent: C6.6b, C6.6e-C6.6f (local PROPOSAL); IDM:FOLD (IDM axiom, not yet in Toledo).
Tier: PROPOSAL.

## 10. RMA-C6.6h — Section construction, including reflexive identity

Carrier: P:(a,b), a,b>=0, and its C6.6f certificate (P,B,L,R,J).

Hypotheses: the certificate identities P=L*B, B=R*P, B*J=I_r.
Define D=J*R:(b,a), exactly as section(p) in v0.3.1.

Statement:

    R*L=I_r
    P*D*P=P
    D*P*D=D

For N=I_b-D*P:

    P*N=0
    N*N=N

All identities include rank-deficient and zero-shape cases.
For P=0, the constructed D is zero with shape (b,a).

Proof sketch:
1. B=R*L*B; multiply by J to get R*L=I_r.
2. P*D*P=L*B*J*R*P=L*B=P.
3. D*P*D=J*R*P*J*R=J*B*J*R=J*R=D.
4. P*N=P-P*D*P=0.
5. Expand N*N and substitute (D*P)*(D*P)=D*P.
6. Zero rank gives the empty inner product defining D.

Parent: C5.1 (accepted formal result, registry PROPOSAL); C6.6f (local PROPOSAL); none in Toledo for this constructor.
Tier: PROPOSAL.

This is a reflexive generalized inverse over Q. It is not a claim of
uniqueness or of a particular Euclidean orthogonality condition.

## 11. RMA-C6.6i — Validator correctness versus constructor correctness

Carrier: five supplied explicit-shape rational matrices W,B,L,R,J.
The declared shape of W is (m,s); r is the row count of B.

Define Valid(W,B,L,R,J) to be the finite predicate that all declared
shapes match C6.6f and the three matrix equalities hold:

    L*B=W and R*W=B and B*J=I_r

Define the executable Boolean validator to return false on shape
mismatch and otherwise compare those products entrywise over Q.
This is the mathematical contract of BasisCertificate.valid.

Statement A: the validator returns true iff Valid holds. A supplied
certificate accepted by the validator satisfies C6.4, whether or not
it was constructed by this algorithm.

Statement B: the C6.6f constructor returns a certificate that the
validator accepts, without relying on the validator to repair it.

Statement C: the validator alone does not certify row-selection order
or the code that produced the matrices. For the finite witness
W=[[1]], B=[[2]], L=[[1/2]], R=[[2]], J=[[1/2]], Valid holds but B is
not an original selected row of W.

Proof sketch:
1. Exact multiplication and entrywise comparison decide the three equalities.
2. Product compatibility and equal output shapes enforce all specified dimensions.
3. The accepted C6.4 result applies to any valid certificate.
4. C6.6f establishes the equalities before the validation call.
5. Multiply the four scalar witness products to check C.

Parent: C6.4 (accepted formal result, registry PROPOSAL); C6.6f (local PROPOSAL); IDM:DECISION (IDM axiom, not yet in Toledo).
Tier: PROPOSAL.

## 12. RMA-C6.6j — Exact row-span admission discharges the C5.7 caveat

Carrier: d>=1, P:(a,d), a>=0, Hlist of m symmetric (d,d) forms.
Let D=section(P) and N=I_d-D*P. For each i in Idx(m) and j in Idx(d),
apply D66.2 to P^T*c=(H_i[j,:])^T. This is the row-span predicate
implemented by linear_sufficient(projection,forms,d).

Hypotheses: valid shapes, C6.6h and exact solver contract.

Statement: all these finite solves succeed iff H_i*N=0 for each
form index i. If they succeed, put the coefficient rows c^T into
L_i:(d,a); then H_i=L_i*P. If any solve refuses, the corresponding
refusal row gives a vector v in Vec(d) with P*v=0 but H_i*v!=0.

Proof sketch:
1. Successful row solves are equivalent to a finite row-factor witness L_i.
2. H_i=L_i*P implies H_i*N=0 by P*N=0.
3. Conversely H_i*N=0 gives H_i=(H_i*D)*P, supplying solutions to every row solve.
4. C6.6c therefore excludes a false refusal.
5. A refusal gives u*P^T=0 but u*(H_i[j,:])^T!=0.
6. With v=u^T, P*v=0 and component j of H_i*v is nonzero.
7. C5.2-C5.4 then apply to reconstruct or exhibit unequal required quadratic readouts.

Parent: C5.2-C5.4/C5.7 (accepted formal results, registry PROPOSAL); weld/E.06.v1; C6.6c-C6.6h (local PROPOSAL).
Tier: PROPOSAL.

The historical caveat in STATEMENTS.md remains unchanged. This is the
proposed new proof obligation resolving it for the declared solver and
section, not a retroactive alteration of the accepted contract.

## 13. RMA-C6.6k — Ordered form constructor and legacy API correspondence

Carrier: supplied d>=1; m>=0; ordered list Hlist of symmetric forms;
s=d*(d+1)/2; W formed from row(H_i) in original order.

Hypotheses: row flattening uses C6.1's lexicographic order and doubled
off-diagonal coefficients; both greedy routines use D66.2 with the
same pivot ordering and zero free coefficients.

Statement A: form_certificate(Hlist,d) returns C6.6f's certificate
for W. Its selected forms, at the indices determined by R, are
exactly the ordered list returned by query_basis(Hlist,d).
The decoder returned by query_basis equals L entrywise.

Statement B: for any supplied z in Vec(d), the selected quadratic
query values equal B*lift(z), and

    L*(B*lift(z)) = [quad(H_i,z) for i in Idx(m)]

The reconstructed list has length m and the original order, including
zeros and duplicates. This does not overwrite or shorten the original
Tape. The dimension r is minimal only for the declared linear query
and linear reconstruction class of C6.4-C6.5.

Proof sketch:
1. Both routines traverse identical coefficient rows in the same order.
2. They invoke the same deterministic solver on each selected prefix.
3. Thus the retained row indices agree by finite induction.
4. The final decoder solves are identical, hence L agrees entrywise.
5. C6.1 identifies selected quadratic queries with B*lift(z).
6. C6.6f gives W=L*B, and C6.2 reconstructs all m outputs.
7. C6.4-C6.5 provide the restricted minimum dimension.

Parent: C6.1-C6.5 (accepted formal results, registry PROPOSAL); C6.6f (local PROPOSAL); EQ-009/E.01.v1 for append-only semantics.
Tier: PROPOSAL.

## 14. RMA-C6.6l — Fixed exact degenerate and deficient witnesses

Carrier: explicit finite matrices over Q, as in D66.1.
Hypotheses: deterministic constructor and solver above.

Statement: the specified constructor and solver produce the following
finite results (matrix shapes shown explicitly when empty):

    A:(0,2), t=[] -> Solved([0,0])
    A:(2,0), t=[0,0] -> Solved([])
    A:(2,0), t=[0,1] -> Refused([0,1])
    A=[[0,1],[0,2]], t=[3,6] -> Solved([0,3])
    A=[[0,1],[0,2]], t=[3,7] -> Refused([-2,1])

    W=[[1,2],[2,4]]
    B=[[1,2]], L=[[1],[2]], R=[[1,0]], J=[[1],[0]]
    D=J*R=[[1,0],[0,0]]
    W*D*W=W, D*W*D=D, R*L=[[1]]

    W=[[0,1,2],[0,2,4]]
    B=[[0,1,2]], L=[[1],[2]], R=[[1,0]], J=[[0],[1],[0]]

    W:(0,3) -> r=0 and B:(0,3),L:(0,0),R:(0,0),J:(3,0)
    W:(2,0) -> r=0 and B:(0,0),L:(2,0),R:(0,2),J:(0,0)

Negative controls: A=[ [1] ],t=[1],x=[0] is not a solution;
u=[1] is not a refusal witness because u*A!=0. Replacing J by zero
in the first deficient certificate violates B*J=I_1. A validator
must not accept that certificate. Dividing by zero is never a legal
row operation; shape errors refuse admission before elimination.

Proof sketch:
1. Apply the given pivot scan and clearing rules to the displayed systems.
2. The first nonzero coefficient determines the pivot; free coordinates remain zero.
3. The inconsistent rows are unchanged or formed by subtracting twice the pivot row.
4. Greedy selection retains the first nonzero row of each deficient W.
5. Remaining rows are twice that row; solve B*x=1 by first nonzero pivot.
6. Multiply the displayed certificates; use empty-sum identities for empty shapes.

Parent: IDM:DECISION (IDM axiom, not yet in Toledo); C6.6c-C6.6i (local PROPOSAL).
Tier: PROPOSAL.

## 15. Bounded diagnostic evidence (separate from formal claims)

Freeze: 2026-12-08T17:56:47+07:00. Acceptance frozen before the run.
Synthetic fixtures only; exact integer and Fraction arithmetic.

- Linear systems: all p,n in [0,1,2], all A entries and t entries
  in [-1,0,1]. Require shadow solver and accepted Python solver to
  agree exactly on the returned solution or refusal status; independently
  multiply each solution or each left-null refusal witness.
- Constructors: all m,s in [0,1,2,3] with m*s<=6, all W entries
  in [-1,0,1]. Require valid certificate, P*D*P=P, D*P*D=D, R*L=I_r.
- No physical measurements, comparison criterion or tolerance.

Actual maker execution (RELAYED until custodian rerun):

    linear_systems: 861
    solved: 591
    refused_with_witness: 270
    basis_and_section: 1621
    zero_rank_subset: 15
    failures: 0

Proof pointer: none; finite_diagnostic. The standalone supplemental
check is scripts/check_c66.py, supplied separately. It imports the
accepted v0.3.1 Python package; it is not an extracted formal program.
Its shadow tracks E only, not the inverse or per-prefix pivot assertions.
No diagnostic claims universal algorithm correctness.

## 16. Axiom Guardian and acceptance boundary

| Construct | Declared premise | Class | Status | Effect if changed |
|---|---|---|---|---|
| Rational row operations | Nonzero pivot, finite explicit dimensions | B | Finite algebraic construction | Different scalar domain requires new closure proof |
| Greedy pivot ordering | First nonzero row, free coordinates zero | B | Declared deterministic choice | Different choice may change returned witnesses, not certified identities |
| Generalized inverse | PDP=P and constructed DPD=D | B | Finite algebraic certificate | No uniqueness or orthogonal metric is imposed |
| Minimum factorization | Linear query and linear decoder | B | Declared comparison class | Nonlinear or bit-minimum claims are not covered |
| Physical access | No access inferred from a mathematical matrix | D | Rejected as an automatic inference | Physical agency remains OPEN |

No external physical premise, continuous approximation, unbounded
history or limiting operation is used. Standard finite elimination is
a declared mathematical implementation, not a new physical axiom.

## 17. Custodian acceptance inventory

| ID | Proposed independent proof identifier | Required scope |
|---|---|---|
| C6.6a | rma_c6_6a_row_invariant | Each operation and inverse |
| C6.6b | rma_c6_6b_pivot_bound | Pivot invariant and bounded execution |
| C6.6c | rma_c6_6c_solver_success | Soundness and completeness on valid inputs |
| C6.6d | rma_c6_6d_refusal | Explicit left-null witness |
| C6.6e | rma_c6_6e_greedy_invariant | Prefix span and constructed right inverse |
| C6.6f | rma_c6_6f_constructor | Total returned certificate and minimality |
| C6.6g | rma_c6_6g_bounds_empty | Solver-call bound and zero/deficient shapes |
| C6.6h | rma_c6_6h_section | Both generalized-inverse identities |
| C6.6i | rma_c6_6i_validator | Validator soundness/completeness, not provenance |
| C6.6j | rma_c6_6j_row_span | Solver decision iff residual annihilation |
| C6.6k | rma_c6_6k_form_constructor | Order and decoder correspondence |
| C6.6l | rma_c6_6l_finite_witnesses | Exact explicit cases |

All are PROPOSAL until the checker accepts the matching declarations.
No formal file is supplied. Proof of a different constructive algorithm
or proof of certificate existence alone does not close the specified
constructor's correctness. A theorem that validates a supplied
certificate does not prove that the constructor always returns one.
The checker may split identifiers to cover all conclusions.

Definition of done for C6.6/O02/O03:
- C6.6a-i and C6.6k accepted at the stated scope (C6.6j resolves the
  additional row-span/section correspondence, C6.6l the finite witnesses).
- All assumptions closed, no additional mathematical axiom.
- Exact bounded diagnostics independently reproduced.
- Algorithm-to-source correspondence inspected against v0.3.1.
- Axiom audit and lineage accepted per M04.

If any construction proof remains incomplete, name the specific
unproved invariant or solver lemma. Keep C6.6 OPEN for that constructor;
retain already accepted certificate-validation and reconstruction
results as a narrower closed core. Formal correctness of Python itself
is not claimed by a proof of its mathematical algorithm. Physical
agency access and full IFP factorization remain separate OPEN problems.

Provenance note for the next archive: add the requested errata table
row for the relocation of the historical SRC/RSN/EVAL footer; no
historical statement is to be modified for this addendum.
