<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Retained Matrix Algebra

## Finite rational dynamics, ordered retention, and certified readout

**Yaoharee Lahtee** — sole author

Release: rma 1.0.0 | Acceptance: accepted by author 2026-12-08  
Accepted executable baseline: v0.3.1 | Evidence cutoff: 2026-12-08  
Repository: <https://github.com/morrocwi/rma> (PRIVATE)

### Core Epistemic Structure (CES)

- Core Respondent: Yaoharee Lahtee.
- Interactional Expert: None declared.
- AI instruments: ChatGPT — mathematical specification, executable implementation and reconciliation; Claude — independent custodian formalization, checking and reproduction.

## Abstract

Retained Matrix Algebra (RMA) represents a finite rational state transformation together with an ordered list of quadratic record forms. Its composition is a semidirect-product instance: subsequent record forms are pulled back to the initial coordinates while the active-state matrices are multiplied in execution order. Endpoint, aggregate and ordered equality are distinguished by explicit finite witnesses. In a declared scalar Reader realization, local retention balances yield exact fixed-metric and changing-metric ledgers. Finite elimination constructs query bases, decoders, generalized inverses and inconsistency certificates. A supplied history-mode machine and residual matrix conditions give a restricted adaptive representation preserving required readouts and the append-only Tape. Mode-indexed invariant query spaces are constructed by finite saturation with proved termination, provenance and minimum linear query dimensions; exact operation and storage counts are derived from declared counting definitions. All 19 M05/M06 groups are accepted. The custodian reports 57 baseline proposition groups, 12 constructor groups and nine restricted adaptive-field groups accepted in Coq 8.20.1, with 59, 27 and nine assumption-closed declarations respectively in their designated branches. The M05/M06 branch adds 29 assumption-closed declarations, giving 97 proposition groups and 124 distinct primary declarations in the original branch inventories. The measured integrated v1.0-rc build had 124/124 Closed, zero errors and zero warnings. The later A4 re-audit identifies one narrower public theorem boundary (C6.6b); the custodian reports an additional column-invariant export, bringing the revised inventory to 125 declarations, pending push and integrated verification. A rational Lean core subset and the completed MathComp cross-check (57/57 baseline groups EXACT, 71/71 declarations Closed) provide additional, separately scoped evidence. The executable baseline reproduces 1,807 counted exact diagnostic cases; constructor diagnostics independently reproduce 2,482 cases. All workloads are synthetic. The full IFP successor factorization and physical agency access remain open. RMA is the finite rational retention/Tape algebra developed from the Retained Difference root. Its Tape and ordered-retention rules have native lineage in EQ-009 and the registered append-only record step EQ-009/E.01.v1. Matching algebra in existing mathematics is credited through the M07 comparators. Its scope is mathematical; the full physical translation remains open.

**Keywords:** finite rational dynamics; ordered records; semidirect products; generalized inverses; readout sufficiency; finite observability; exact arithmetic.

## 1. Objects and scope

### 1.1 Finite carrier and evidence contract

Fix a supplied natural number $d\geq 1$. Write $\operatorname{Vec}(d)=\mathbb Q^d$, $\operatorname{Mat}(p,q)=\mathbb Q^{p\times q}$, and $\operatorname{Sym}(d)=\{H:H^T=H\}$. These notations describe finite shapes over exact rationals. Empty auxiliary shapes are explicit; empty sums are zero. Every sum, word, index scan and execution horizon used here has a supplied finite bound. Rational equality is equality of values, not equality of arbitrary numerator-denominator encodings. In the primary formalization, functions representing matrices and vectors are read only on their declared finite shapes.

The root is Retained Difference. The native retained-distinction record unit `EQ-009` (root definition) and its Toledo append-only record reading `EQ-009/E.01.v1` (Definition) supply the lineage of the RMA Tape and its ordered-retention rules. The finite rational operator and quadratic append realizations have their own declared carriers and local registry status. The active lineage uses `EQ-015/M.01.v1` and `EQ-015/M.02.v1` for that interface; `weld/M.02.v1` for commuting admission; `weld/M.03.v1` for question-relative equivalence; `weld/E.06.v1` for sufficiency and noncollapse; and `EQ-009/E.01.v1` for append-only record semantics. The IDM named axioms READOUT, FOLD and DECISION are identified as IDM axioms, not as Toledo codes. The normalized scalar Reader equation is a declared restriction of IFP ME v2.6, page 3. Its coefficients are supplied, not inferred from a root axiom. Local RMA objects are not registered Toledo equations; their registry status remains PROPOSAL even where formal acceptance has occurred. Full contamination clearance and duplicate resolution remain registry gates.

The normative sources are `STATEMENTS_v0.3.1.md`, `STATEMENTS_C6_6.md`, `docs/STATEMENTS_C10_5.md` and `STATEMENTS_M05_M06.md`, read with `docs/STATEMENTS_ERRATA.md`. The historical `STATEMENTS.md` is preserved. Later addenda retain their original proposal labels as historical records; the acceptance inventory below records the subsequent custodian findings. All formulas in this paper are summaries or direct restatements of those contracts, not replacements for their full hypotheses.

Evidence labels: **Definition** specifies a carrier or procedure; **Th_coqc** records independently accepted, assumption-closed formal statements; **finite_diagnostic** records execution of declared bounded cases; **PROPOSAL** records statements awaiting acceptance; **OPEN** records unresolved obligations. A measured computation is not promoted to a universal theorem. A formal theorem does not establish its physical applicability.

### 1.2 Active state and ordered Tape

An operator at dimension $d$ is a pair $p=P(A,\mathcal H)$ with $A\in\operatorname{Mat}(d,d)$ and $\mathcal H=[H_1,\ldots,H_m]$ a supplied finite ordered list in $\operatorname{Sym}(d)$. Define

$$q_H(z)=z^THz,\qquad R_{\mathcal H}(z)=[q_{H_i}(z)]_{i=1}^m.$$

For a supplied finite Tape $T$ (the RMA ordered retention object, with append lineage `EQ-009/E.01.v1`), the action is

$$\operatorname{run}(p,z,T)=(Az,T\mathbin{++}R_{\mathcal H}(z)).$$

Here $++$ denotes ordered concatenation. Zero-valued entries are retained. The unrestricted algebra permits signed forms; nonnegative append in the scalar realization is a separate condition. The scalar Tape representation does not identify all node-labelled physical records with scalar sums. The active state can be transformed or reduced without deleting retained records.

For $q=P(B,\mathcal K)$, define execution-ordered composition

$$p\star q=P(BA,\mathcal H\mathbin{++}[A^T K A:K\in\mathcal K]),\qquad e_d=P(I_d,[]).$$

The list comprehension preserves list order and multiplicity. For a supplied word with one form per tick, set $U_0=I_d$, $U_i=A_iU_{i-1}$ and $J_i=U_{i-1}^TH_iU_{i-1}$. Its folded operator is $P(U_n,[J_1,\ldots,J_n])$. These are Definitions D01–D06 and the accepted composition contract C1.

### 1.3 Readout coordinates

The quadratic lift has $s=d(d+1)/2$ coordinates indexed lexicographically by $0\leq i\leq j<d$:

$$v(z)_{ij}=z_i z_j,\qquad \operatorname{row}(H)_{ij}=\begin{cases}H_{ii}&i=j,\\2H_{ij}&i<j.\end{cases}$$

For a required form list, stack its coefficient rows into $W$. The requested ordered values equal $Wv(z)$. A query state is not automatically a physical agency's accessible state. The known word, coefficient matrices and reconstruction metadata remain part of its declared context.

## 2. Theorems and formal evidence

### 2.1 Acceptance and citation convention

The table in Appendix A identifies every accepted Coq declaration by exact name, source file and branch. Throughout this section, `RMA-C...` refers to the full statement and hypotheses of that ID, with its declaration(s) in Appendix A. The key assertions below also give direct proof pointers. The independent checker wrote the formal source; this paper does not certify a local recompilation of it.

| Branch | Groups accepted | Declarations Closed | Errors | Warnings | Tier |
|---|---:|---:|---:|---:|---|
| `main` | 57/57 EXACT | 59/59 | 0 | 0 | Th_coqc |
| `c6-6-check` | 12/12 EXACT | 27/27 | 0 | 0 | Th_coqc |
| `c10-5-check` | 9/9 EXACT | 9/9 | 0 | 0 | Th_coqc |
| `m05-m06-check` | 19/19 EXACT | 29/29 | 0 | 0 | Th_coqc |

These are the original branch-specific inventories, preserved separately from the integrated v1.0-rc build reported in Section 6.4. The 124 distinct inventoried declarations comprise 59 + 27 + 9 + 29; overlapping baseline, constructor and restricted adaptive declarations on the M05/M06 branch are not counted again. The in-scope formal group inventory is 97 (57 + 12 + 9 + 19). The revised declaration inventory is 125 (124 historical declarations plus one C6.6b export, pushed; measured Coq 125/125 Closed (C66 28), coqchk no axioms, MathComp 71, Lean 20, pytest 88). The M05/M06 inventory includes the three completed saturation conclusions and the additional application of C14.7 to the constructed output. The baseline's 59 declarations include the auxiliary rank bound and a closed rotation fixture in addition to its 57 groups. The common positive-word-length carrier of C4 is part of C4.3; the custodian resolved its earlier isolated reading as EXACT. Formal sources and reports use Coq 8.20.1, standard library, rational scalars and natural-number indices. No additional axiom or classical logic is reported in the accepted primary proofs. The proof status is separate from lineage clearance.

### 2.2 Ordered composition and equivalence

**Composition (C1.1–C1.6, Th_coqc).** For compatible supplied operators, composition acts as sequential execution, is structurally associative, has the identity $e_d$, preserves symmetric forms under pullback, and admits the finite prefix-product representation. In particular,

$$\operatorname{run}(p\star q,z,T)=\operatorname{run}(q,\operatorname{run}(p,z,T)).$$

The endpoint identity is $B(Az)=(BA)z$ and the record identity is $q_K(Az)=q_{A^TKA}(z)$. Their combination with ordered list concatenation gives the action. If the appended form list of $p$ has positive length, neither $p\star q$ nor $q\star p$ equals the identity: concatenation adds lengths. This is noninvertibility within the append-bearing monoid, not a claim that the active matrix or the action on a known image is noninjective. Proof pointers: `main:rma_c1_1_compose_run`, `main:rma_c1_2_assoc`, `main:rma_c1_3_identity`, `main:rma_c1_4_append_noninverse`, `main:rma_c1_5_word_fold`, `main:rma_c1_6_symmetry`.

**Equivalence (C2.1–C2.6, Th_coqc).** For a pair $p,q$ of common dimension define $E_0$ as equality of endpoint matrices, $E_1$ as endpoint plus aggregate form equality, and $E_2$ as endpoint plus ordered list equality. With $S=\sum\mathcal H$ and $R=\sum\mathcal K$,

$$\operatorname{aggregate}(p\star q)=S+A^TRA.$$

Consequently $E_2\Rightarrow E_1\Rightarrow E_0$; each is a composition congruence. The implications are strict on the declared unrestricted carrier. For example, with $X=\operatorname{diag}(1,0)$ and $Y=\operatorname{diag}(0,1)$, the operators $P(I,[X,Y])$ and $P(I,[Y,X])$ have equal endpoints and aggregates but different ordered forms. In contrast, $P(I,[0])$ and $P(I,[I])$ agree on endpoints alone. This does not classify every external physical history. Evaluation on the $d(d+1)/2$ seeds $e_i$ and $e_i+e_j$ ($i<j$) identifies a symmetric form; adding endpoint readouts on those seeds identifies an ordered operator of the declared shape and list length. The diagonal values and the polarization difference recover all entries over $\mathbb Q$. Proof pointers: `main:rma_c2_1_equivalence_chain`, `main:rma_c2_2_aggregate_compose`, `main:rma_c2_3_congruence`, `main:rma_c2_4_form_witness`, `main:rma_c2_5_operator_witness`, `main:rma_c2_6_strictness`.

**Coordinate transport (C3.1–C3.3, Th_coqc).** With supplied $S,V$ satisfying $SV=VS=I$, transport is $P(VAS,[S^TH_iS])$. It intertwines the action, respects composition, and transports back to the original operator with $V,S$ exchanged. These are changes of coordinates, not a physical gauge derivation. Proof pointers: `main:rma_c3_1_coordinate_action`, `main:rma_c3_2_coordinate_compose`, `main:rma_c3_3_coordinate_roundtrip`.

### 2.3 Restricted Reader and retention ledger

**Scalar realization (C9.1–C9.7, Th_coqc).** For supplied rational $k,\lambda$ with $0<k<4$, $0\leq\lambda<1$, declare unit normalized mass and zero source. For successive scalar coordinates $(x,y)$, the next coordinate $u$ satisfies

$$(1+\lambda)(u-x)=(1-\lambda)(x-y)-kx.$$

Set $a=(2-k)/(1+\lambda)$, $b=-(1-\lambda)/(1+\lambda)$, $c=b-1$, and

$$A=\begin{pmatrix}a&b\\1&0\end{pmatrix},\quad H=\lambda\begin{pmatrix}a^2&ac\\ac&c^2\end{pmatrix},\quad G_k=\begin{pmatrix}1&(k-2)/2\\(k-2)/2&1\end{pmatrix}.$$

The successor $u=ax+by$ is unique and the append is $\rho=\lambda(u-y)^2\geq0$. For $z=(x,y)^T$ the metric satisfies

$$z^TG_kz=\frac{k}{4}(x+y)^2+\frac{4-k}{4}(x-y)^2,$$

so it is positive on nonzero rational vectors in the declared domain. The balance is $q_{G_k}(z)=q_{G_k}(Az)+\rho$, equivalently $H=G_k-A^TG_kA$. The active matrix has explicit inverse $\begin{pmatrix}0&1\\1/b&-a/b\end{pmatrix}$; this does not erase a Tape. C9.1–C9.7 are class K: elementary rational identity (public algebra); proved in Coq, see theorem names in Appendix A. Appending the loss to the ordered Tape follows the RMA retention rule with parent `EQ-009/E.01.v1`. The loss identity is elementary public algebra; the particular scalar realization is not yet in Toledo. The scalar equation and its domain are assumptions of this restricted realization, not an autonomous derivation of all coupled sectors. Proof pointers: all seven C9 declarations in `main:coq/RMA_M01_Scalar.v`, individually named in Appendix A.

**Finite ledger (C4.1–C4.4, Th_coqc).** If each local form obeys $H_i=G_i-A_i^TG_iA_i$, with supplied symmetric metrics and prefix products as above, the pulled-back forms satisfy, for $n\geq1$,

$$\sum_{i=1}^n J_i=G_1-U_n^TG_nU_n+\sum_{i=1}^{n-1}U_i^T(G_{i+1}-G_i)U_i.$$

At fixed $G$, the interior sum vanishes and $\sum_iJ_i=G-U_n^TGU_n$, including the empty-word extension. Fixed-metric words with equal endpoints have equal aggregates. In the varying-metric case the interior terms are not discarded. Evaluating on the initial vector gives the corresponding scalar balance, including its work terms. This is a finite Lyapunov-difference identity, not global conservation in the complete IFP dynamics. Proof pointers: `main:rma_c4_1_fixed_ledger`, `main:rma_c4_2_endpoint_aggregate`, `main:rma_c4_3_variable_ledger`, `main:rma_c4_4_evaluated_ledger`.

**Ordered collision (C11.1–C11.3, Th_coqc).** Let $Q_0=\operatorname{scalar\_step}(2,0)$, $L_0=\operatorname{scalar\_step}(2,1/2)$. The words $[L_0,Q_0,Q_0,Q_0]$ and $[Q_0,Q_0,L_0,Q_0]$ both have endpoint $\operatorname{diag}(1,1/3)$ and aggregate $\operatorname{diag}(0,8/9)$. At $z=(1,1)^T$ their records are respectively $[8/9,0,0,0]$ and $[0,0,8/9,0]$. Hence no deterministic decoder of the common endpoint/aggregate value can return both ordered outputs. Proof pointers: `main:rma_c11_1_collision_aggregate`, `main:rma_c11_2_collision_order`, `main:rma_c11_3_collision_decoder`.

### 2.4 Sufficient readout and finite dimension

**Section certificate (C5.1–C5.7, Th_coqc).** Supply $P\in\operatorname{Mat}(r,d)$, $D\in\operatorname{Mat}(d,r)$, $PDP=P$, and put $N=I_d-DP$. Here $P$ denotes the projection rather than the operator constructor. Then $PN=0$, $Nw=w$ for any supplied $w$ with $Pw=0$, and $z=DPz+Nz$. For symmetric $H$, the condition $HN=0$ yields

$$q_H(z)=q_{D^THD}(Pz),\qquad H=P^TD^THDP.$$

Necessity is certified on finitely many equal-readout pairs: if $w_j$ is column $j$ of $N$, test $(0,w_j)$ and $(e_i,e_i+w_j)$. Agreement on those pairs yields $HN=0$ by polarization; any nonzero entry of $HN$ supplies a disagreement witness from that list. The condition is equivalent to $H=(HD)P$. A linear endpoint readout $M=CA$ is recoverable by $MDPz$ under $MN=0$; a nonzero residual gives a column witness to failure. When $C=I_d$ and $A$ has a supplied two-sided inverse, $MN=0$ forces $DP=I_d$. Apply the quadratic identity form by form for ordered records. Proof pointers: C5.1–C5.7 in `main:coq/RMA_M04_Readout.v`, exact names in Appendix A.

**Lift and minimum linear dimension (C6.1–C6.5, Th_coqc).** For $W$ the coefficient matrix of the requested forms, a certificate with $W=LB$, $B=RW$, $BJ=I_r$ reconstructs the required values from $Bv(z)$ via $L$. Any competing factorization $W=FE$ through dimension $t$ satisfies

$$I_r=BJ=(RF)(EJ),\qquad r\leq t.$$

The finite right-inverse bound is proved, not assumed. The finite identifying seeds also reduce agreement of linear lifted queries to equality of their coefficient rows. This is minimum dimension among the specified linear factorizations, not minimum nonlinear encoding, bit storage or physical observation count. Proof pointers: `main:rma_c6_1_quadratic_lift`, `main:rma_c6_2_linear_decode`, `main:rma_c6_3_coefficient_witness`, `main:rma_c6_4_minimum_dimension`, `main:rma_c6_4_aux_rank_bound`, `main:rma_c6_5_finite_seed_minimum`.

### 2.5 Constructive certificate algorithm

**C6.6a–l (prior Th_coqc acceptance; public C6.6b export repair noted below).** D66.2 specifies elimination for a supplied $p\times n$ rational system $Ax=t$. Form $[A\mid t]$ and a proof-only shadow $E=I_p$. Process exactly $n$ columns. In column $c$, search rows $k,\ldots,p-1$ in ascending order for a nonzero pivot. If found, swap into row $k$, divide by the pivot, clear all other rows in that column, and increase $k$. Apply the same operations to $E$; it does not select pivots. Each call reduces column fuel, and each auxiliary scan consumes a supplied finite list. At a zero coefficient row with nonzero augmented entry return its shadow row $u$; otherwise set free coordinates to zero and assign pivot coordinates from the final augmented column.

The invariant is $M=E[A\mid t]$ with explicit two-sided inverse for $E$. A successful return solves the system; every supplied solution excludes refusal. A refusal gives $uA=0$ and $ut\ne0$, which cannot coexist with $Ax=t$. There are at most $\min(p,n)$ swaps and row divisions, and at most $\min(p,n)\max(p-1,0)$ clearing additions in the specified counting convention. The result depends only on the $p\times(n+1)$ augmented entries. Empty rows admit the zero free-coordinate solution; empty columns either admit the empty solution or produce an inconsistency witness. The validator returns false on declared shape mismatch; the solver itself is shape-typed in the formal model.

The greedy constructor scans supplied rows of $W$, retaining a row exactly when it lies outside the existing span. It constructs $B$ from those rows, selection $R$, decoder $L$ and right inverse $J$, including rank zero and deficient shapes. The certificate obeys

$$W=LB,\quad B=RW,\quad BJ=I_r,\quad RL=I_r.$$

For $P=W$, its constructed generalized inverse $D=JR$ obeys

$$PDP=P,\qquad DPD=D.$$

These are inner and reflexive generalized-inverse conditions. They do not assert the remaining orthogonality conditions of a Moore–Penrose inverse, uniqueness or a least-squares rule. For $N=I-DP$, $PN=0$ and $N^2=N$. The constructor makes exactly $2m+r$ solver calls for $m$ rows of width $s$ and resulting basis size $r$; a safe bound on their outer column iterations is $2mr+rs$. The proof covers successful return, minimality, certificates, termination and refusal, not just validation of an already supplied witness. Row-span admission agrees with the residual annihilation test. The query-basis decoder and original row selection agree with the specified constructor. The Coq proofs formalize the mathematical algorithms, not the Python interpreter. The Python solver omits the proof-only shadow and returns `None` for inconsistency rather than exposing the refusal row.

Proof pointers: `c6-6-check:coq/RMA_C66.v`, all 27 named declarations in Appendix A (notably `rma_c6_6c_solver_success`, `rma_c6_6d_refusal`, `rma_c6_6f_constructor`, `rma_c6_6g_bounds_a`, `rma_c6_6h_section`, `rma_c6_6i_validator_b`, `rma_c6_6j_linear_sufficient`). The independent A4 re-audit found the public C6.6b coverage narrower than the frozen column invariant. The custodian reports the additional public theorem `rma_c6_6b_column_invariant` in `coq/RMA_C66.v` on the intended integrated branch `v1.0-rc` (pushed); the frozen statement is unchanged. The finite-input extensionality clarification also uses the named supporting result `solve_ext` in the same branch/file, as reported by the checker. No claim of a machine-verified Python implementation follows.

### 2.6 Adaptive execution and finite quotient admission

**Supplied selectors and tables (C10.1–C10.4, C12.1–C12.3, C13.1–C13.3; Th_coqc).** A deterministic supplied selector returns the next operator from its current mathematical state, accessible Tape and context. Folding the executed finite word reproduces the actual trajectory; concatenating context lists preserves execution with the returned state and Tape passed into the subsequent run. The original Tape remains a prefix. A finite-table quotient with supplied representatives is admitted when equal quotient labels give equal successor labels, required observations and (for the ordered task) equal append lists at each supplied context. These conditions preserve the finite-horizon outputs by induction. A conflicting pair refuses admission; state-only or endpoint-only agreement does not authorize merging unequal append lists. Proof pointers: the corresponding C10, C12 and C13 declarations on `main` in Appendix A.

**Restricted adaptive certificate (C10.5a–i, Th_coqc).** Supply a finite branch family $A_k,\mathcal H_k$, finite modes and context indices, a total mode-update table $\delta$, and a total branch table $\beta$. A supplied sign alphabet maps a rational to negative, zero or positive. Fold it over the ordered Tape from a declared initial mode to obtain $a=\operatorname{mode}(T)$; appending a list advances the cached mode by that same list. Branch selection is $k=\beta[a,j]$. This is a finite transducer, not an inferred physical rule.

With the section certificate of C5 and a supplied required observation family $(C_a,\mathcal K_a)$, check for every declared branch, mode and indicated form index:

$$P A_k N=0,\quad H_{k,i}N=0,\quad C_aN=0,\quad K_{a,i}N=0.$$

Together with $PDP=P$ these define admission. The reduced matrices are $\bar A_k=PA_kD$, $\bar H_{k,i}=D^TH_{k,i}D$, $\bar C_a=C_aD$ and $\bar K_{a,i}=D^TK_{a,i}D$. The reduced state is $(Pz,a,T)$ with the same Tape, initialized on the image of $P$. The reduced step preserves its projected successor, selected branch, ordered append, mode and specified observations. Finite-horizon replay includes the initial observations. No general global linear matrix for an adaptive selector is asserted.

Nonzero residuals produce finite column or polarized-pair refusal witnesses in the appropriate selected branch or mode. A reduced rule is understood to respect rational equality of its retained vector. The admission scan uses the order in the reconciled C10.5g contract and returns the earliest failing equality with its finite certificate; its number of tests is bounded by $1+b+\sum_k h_k+m+\sum_a |\mathcal K_a|$, where $b$ is branch count, $m$ mode count and $h_k$ append-list length. Rank-deficient and zero-dimensional retained coordinates are covered; zero-valued records may still change the mode. The explicit three-dimensional-to-two-dimensional fixture, including modified families that preserve the carrier and refuse the specified residual tests, is checked in Q. Proof pointers: `c10-5-check:coq/RMA_C105.v`, all nine names in Appendix A (notably `rma_c10_5d_commute`, `rma_c10_5e_horizon`, `rma_c10_5f_refusal`, `rma_c10_5g_decision`). The unrestricted original C10.5 is not discharged by these restricted results.

### 2.7 Restricted rotation

**C7.1–C7.6 (Th_coqc).** For any rational $q$ the matrix $A(q)=\begin{pmatrix}0&-q\\1&0\end{pmatrix}$ obeys $A(q)^2=-qI_2$ and $A(q)^4=q^2I_2$. For the scalar realization at $k=2$, $q=(1-\lambda)/(1+\lambda)$ is positive on its declared domain. At $\lambda=0$ the matrix is orthogonal and its square is $-I_2$; at $\lambda=1/2$ the factor is $1/3$. This is a parameter instance, not a universal contraction. The supplied variable-damping rotation prefixes alternate between nonzero diagonal and antidiagonal patterns. Pulled-back append forms stay diagonal, giving a two-coordinate quadratic reconstruction. The diagonal two-query construction and parity-rank classification are established elementary matrix consequences (M07 class K for C7.4 and C7.5). Their minimum linear factorization dimension equals the number of parities of step index with positive damping (0, 1 or 2). A specific three-step mixed word, with $(k,\lambda)=(2,1/4),(2,1/2),(1,1/2)$, has coefficient matrix

$$W=\begin{pmatrix}0&0&16/25\\8/9&0&0\\2/81&-8/45&8/25\end{pmatrix},\quad \det W=-1024/10125.$$

Its rank is three via the checked explicit inverse and finite rank bound, without an extra rank premise. Proof pointers: `main:rma_c7_1_two_tick`, `main:rma_c7_2_prefix_parity`, `main:rma_c7_3_diagonal_history`, `main:rma_c7_4_two_queries`, `main:rma_c7_5_parity_rank`, `main:rma_c7_6_mixed_rank_witness`. The specialized three-parameter rotation fixture also has the closed declaration `main:rma_c8_6_rotation_fixtures`; the corresponding Python executions retain their diagnostic tier.

### 2.8 M05 and M06 — accepted statements

The authoritative statements are C14.1–C14.12 and C15.1–C15.7 in `STATEMENTS_M05_M06.md`. The custodian reports 19/19 EXACT, 29/29 Closed, zero errors and zero warnings on `m05-m06-check`. Appendix A records the actual declarations, including the four additional declarations in `RMA_M05_Sat.v` reported by the custodian on 2026-12-08. Section 3 records separate bounded runs.

For a quadratic task, $T(A)$ denotes the finite transfer on the $s=d(d+1)/2$ lifted coordinates, defined by multiplying the appropriate entries of $A$ and pairing off-diagonal terms. C14.1 (Th_coqc) establishes the identities $v(Az)=T(A)v(z)$ and $T(BA)=T(B)T(A)$. A declared graph of allowed edges $e=(a,k,c)$ specifies which branch $k$ can take mode $a$ to mode $c$. Each mode has supplied required coefficient rows $W_a$. The query-space certificate is

$$B_aJ_a=I_{r_a},\qquad W_a=L_aB_a,\qquad B_cT(A_k)=D_eB_a.$$

C14.2–C14.3 (Th_coqc) establish one-edge and finite path closure by successive edge transfer. C14.4 (Th_coqc): membership of a row $w$ in the span of $B_a$ is checked by $(wJ_a)B_a=w$; a failed check gives a residual witness on the ambient coordinate carrier. The saturation procedure begins with independent rows of each $W_a$ and sweeps the supplied edge list, using snapshots of the target basis. Append $wT(A_k)$ at the source only if it is outside the current span. For initial total dimension $R_0$, $m$ modes and lifted width $s$, C14.5 (Th_coqc) proves that D56.4, implemented as `saturate`, returns a certificate with

$$N_{\mathrm{ins}}\le ms-R_0,\qquad 1\le N_{\mathrm{sweep}}\le ms-R_0+1,\qquad N_{\mathrm{test}}\le |E|s(ms-R_0+1).$$

These count insertions, sweeps and edge membership tests, excluding constructor internals. BASIS and OBS hold for every mode, EDGE holds for every allowed edge, and $r_a\le s$. The constructor and rank hypotheses are discharged by the accepted C6.6e–f and C6.4 theorems. C14.6A (Th_coqc) proves finite row provenance for actual saturation output: every returned row comes from a required row transported along an allowed path of length at most the insertion count. C14.6B (Th_coqc) proves span containment for supplied certificates. C14.6C (Th_coqc) proves the initial-sweep characterization in the frozen contract. C14.7 (Th_coqc) proves minimum dimension and mutual span containment under its stated hypotheses, and the additional theorem `rma_c14_7_on_output` applies C14.7 to the actual algorithm output. Proof pointers for the completed constructor and its consequences: `m05-m06-check:coq/RMA_M05_Sat.v`, `rma_c14_5_saturation`, `rma_c14_6A_provenance`, `rma_c14_6C_degenerate`, `rma_c14_7_on_output`. D56.4 is unchanged.

C14.8 (Th_coqc) includes purely linear and combined linear/quadratic tasks, using the block diagonal transfer $\operatorname{diag}(A,T(A))$ in the combined case. C14.9 (Th_coqc) establishes adaptive replay over the abstract C10.5 interface only when the actual mode/branch transitions are covered by the graph and required rows include the actual ordered append and requested observations. The mode advance must respect rational equality of the ordered append list: equal length and entrywise equal rational values imply equal next mode for the same starting mode. The C10.5 sign advance satisfies this condition. No concrete RMA_C105 table instantiation is asserted by this abstract-interface theorem. C14.10 (Th_coqc) supplies an actual rational-seed noncollapse witness for the mixed family. No arbitrary ambient lifted vector is assumed to be realizable by a rational seed. For C14.11, the accepted fixed-$q$ return classification for nonzero $z=(x,y)^T$ and positive tick $n$ is: return exactly when $q=1$ and $4$ divides $n$, or $q=-1$ and either $n$ is even or $x=y$. It concerns this particular matrix family, not general rational recurrence or classification of numbers. C14.12 (Th_coqc) establishes the stated results for repeated supplied words and finite coordinate identity/refusal tests. An active endpoint return does not erase appended records.

C15.1–C15.7 (Th_coqc) use finite dense arithmetic definitions, supplied coordinate selections and exact recurrence outputs. C15.4 requires k=2 and the C9 domain for the rotation word, and the C9 domain for the mixed word; no further damping restriction is introduced beyond the declared generator domain. The formal proof cites the actual rotdom and c9dom predicates. C15.7 checks all 60 table rows against the definitions. Their formulas, fixtures and separate execution results are described in Sections 3.4–3.5.

### 2.9 Independent standard-library and kernel cross-checks

The following records are independent of the primary Coq acceptance. They do not expand its scope or replace its closed-assumption gate.

| Cross-check | Toolchain / carrier | Measured scope | Outcome / assumptions | Status |
|---|---|---|---|---|
| Lean core | Lean 4.36.0, Mathlib v4.36.0, rational matrices over `Fin` | 17 baseline IDs plus C6.4 auxiliary; 20 printed declaration reports | 17/17 EXACT and auxiliary EXACT; 0 elaboration errors/warnings; `propext`, `Classical.choice`, `Quot.sound` | Recorded core subset |
| MathComp final (`mathcomp-crosscheck`) | Rocq 9.1.1, MathComp 2.5.0, `rat` matrices | 57/57 baseline groups, auxiliary and representation bridges; 71 declarations | 57/57 EXACT; 71/71 Closed; 0 errors | Final measured cross-check |

Lean evidence is in `lean-crosscheck:lean/LEAN_REPORT.md`. The 17 checked IDs are C1.1–C1.4, C1.6, C2.6, C9.1–C9.4, C9.6, C5.1, C5.2, C5.7, C6.4, C7.1 and C7.2; C6.4's auxiliary has two reported proofs. The subset was independently formalized; no proof was ported from Coq. The three listed standard Lean axioms are reported for every printed declaration. `Classical.choice` is a library-foundation dependency and is not part of the primary Coq closure. The report records no Real, Topology or Analysis modules in its stated scan; `Order.Filter` and `Cardinal` are present transitively but not named by RMA definitions or proof steps. The alternate auxiliary proof uses `RankCondition` without `Matrix.rank`. The report also records eight Lake import advisories separately from zero Lean elaboration warnings. These library choices are comparison translations, not additional RMA derivational premises.

MathComp evidence is in `mathcomp-crosscheck:coq_mathcomp/MC_REPORT.md` and `ASSUMPTIONS.txt`. The final measured result is 57/57 baseline groups EXACT, 71/71 declarations Closed, zero errors, Rocq 9.1.1 and MathComp 2.5.0, with rational scalars `rat` only. This supersedes the earlier 48-group/62-declaration snapshot. The representation bridge in `RMA_MC_Bridge.v` establishes correspondence of the hand-rolled finite carrier with standard MathComp operations, including `bridge_mmul`, `bridge_mv`, `bridge_quad`, `bridge_meq` and `bridge_rank` (the RMA minimum factorization dimension equals MathComp matrix rank). The report records a `From Coq` deprecation warning for the baseline base files compiled under Rocq 9.1.1; no zero-warning claim is made for MathComp. These cross-checks do not extend to the later addenda unless separately reported. No combined cross-check total is inferred.

## 3. Finite diagnostics

### 3.1 Baseline executable reproduction (independent MEASURED)

The accepted v0.3.1 package uses exact `Fraction` arithmetic and integer indices. Its fixture contract and counts are C8.1–C8.8; the historical freeze is 2026-12-08 16:39:26 ICT. The four restoring coefficients are $1/2,1,2,5/2$ and the three damping values are $0,1/4,1/2$. State seeds, order, branch rules and all expected readouts are given in the corrected contract. No diagnostic residual is evaluated with floating-point arithmetic.

| Diagnostic | Count passed |
|---|---:|
| Scalar recurrence, append and balance | 300 |
| Ordered composition | 1,296 |
| Associativity | 64 |
| Coordinate covariance | 108 |
| Fixed-metric aggregate ledger | 4 |
| Rotation | 3 |
| Ordered-history, readout and adaptive controls | 32 |
| Total counted cases | 1,807 |

The 32 controls contain the ordered-history separation, 27 known-word reconstruction cases, two sufficiency controls and two adaptive controls with initial Tapes `[]` and `[2]`. The corrected C8.7 specifies all expected ordered outputs. Normal and optimized diagnostic outputs agree. Independent reproduction reports 86 pytest tests, 435/435 covered statements (100% statement coverage), 66 passing indexed diagnostic rows and one NOT RUN row for the original C10.5. Ruff reports zero findings, REUSE 29/29, citation validation passes, manifest passes and the leak scan is clean. These measurements apply to the accepted baseline; the independent integrated v1.0-rc results are reported separately in Section 6.4.

### 3.2 C6.6 constructor diagnostics (independent MEASURED)

| Fixture class | Count passed |
|---|---:|
| Solved rational systems | 591 |
| Refused systems with certified inconsistency | 270 |
| Basis/section constructions | 1,621 |
| Included zero-rank constructions | 15 (subset) |
| Total (nonoverlapping categories) | 2,482 |

The custodian reproduced these numbers with the supplemental exact checker against v0.3.1. Empty shapes, dependent rows, explicit inverse certificates and refusal are included. For instance, $A=[[0,1],[0,2]]$ with $t=[3,7]$ gives a refusal row $[-2,1]$; with $t=[3,6]$ the returned solution is $[0,3]$. The Coq contract additionally checks the fixed finite witnesses. The Python count is a finite diagnostic, not the constructor theorem.

### 3.3 Restricted adaptive witness and M05 replay

The C10.5i fixture uses a three-dimensional source, a two-dimensional projection and two modes. The independent Coq report reproduces all displayed rational values, branch indices, observations and specified refusal controls. At the supplied starting vector the following final projected values and full Tapes occur:

| Initial Tape | Final projected state | Final Tape |
|---|---|---|
| `[]` | `(1,-1)` | `[0,0,0]` |
| `[1]` | `(1/9,-1/3)` | `[1,8/9,8/9,8/81]` |

This is a formal finite fixture and a restricted mathematical example, not a physical measurement. The complete adaptive certificate is not yet integrated into the released Python baseline.

M05 maker execution is **MEASURED, relayed**; an independent rerun of the supplemental Python suite has not been reported. The frozen families use $d=2$ and coordinates $xx,xy,yy$. The rotation and mixed graph families have a single mode; the alternating graph has two modes. All allowed paths of length 0 through 4 from each mode are evaluated on the nine supplied rational seeds.

| Family | Retained query dimensions | Path/seed replay cases | Insertions | Sweeps |
|---|---|---:|---:|---:|
| Rotation | 2 | 1,089 | 1 | 2 |
| Mixed | 3 | 3,069 | 2 | 2 |
| Zero required rows | 0 | 3,069 | 0 | 1 |
| Alternating modes | 1,1 | 90 | 0 | 1 |
| Total replay cases | — | 7,317 | — | — |

Maker results: 7,317/7,317 path/seed cases pass; 448/448 bounded rational rotation cases pass; one actual-seed noncollapse control passes. The independent C14 result is recorded in Section 2.8. In addition, the custodian reports an exact Coq run of `saturate` at $d=2$ on `m05-m06-check:coq/RMA_M05_Sat.v`: 2 sweeps, 1 insertion and 3 membership tests, confirming the snapshot rule for a mode-to-itself edge. This is a bounded formal-side execution record, not a rerun of the full Python diagnostic suite. The executed saturation diagnostic does not export the formal row-provenance list; combined-query and adaptive ordered replay integration remain separate tasks.

### 3.4 M06 — Exact operation and storage measurements

The workload and its counting convention were frozen on 2026-12-08 at 11:21:29 UTC in `M05_M06_FREEZE.md`. The two supplied patterns are `LQRQ` and `LQMR`, where Q, L, R and M denote scalar parameters $(2,0)$, $(2,1/2)$, $(2,1/4)$ and $(1,1/2)$ respectively. Truncate repeated patterns to lengths $n\in\{0,1,4,16,64\}$ and use batch size $b\in\{1,9\}$: seed $(1,1)$ or the lexicographic nine seeds in $\{-1,0,1\}^2$. All methods receive the same materialized input word, with $2n$ scalar parameters, $8n$ rational matrix entries and $2b$ seed coordinates. Output is the two endpoint coordinates and all $n$ ordered records per seed, including zeros. The reference independently evaluates the declared scalar recurrence and its local append; it is not a comparator column.

D is the direct dense comparator; F is the full precomposed quadratic-lift comparator; S is the supplied-coordinate RMA query method. F uses $r=3$ query coordinates; S uses $r=2$ in the rotation family and $r=3$ for the mixed family. These are retained query widths, not fitted parameter counts. Preprocessing constructs pulled-back forms and the endpoint matrix; S checks every omitted coefficient is zero. The dense dot starts at zero and counts one multiplication and one addition for each term, including zero terms. No division or subtraction occurs in the counted kernels.

The accepted C15.1–C15.6 count identities (Th_coqc) are (pairs denote multiplications and additions):

| Quantity | D | F | S |
|---|---|---|---|
| Preprocessing | $(0,0)$ | $(25n,24n)$ | $(25n,24n)$ |
| Evaluation | $(10nb,10nb)$ | $(b(4+r+nr),b(4+nr))$ | $(b(4+r+nr),b(4+nr))$ |
| Prepared rational slots | 0 | $4+nr$ | $4+nr$ |
| Input rational slots | $8n+2b$ | $8n+2b$ | $8n+2b$ |
| Output rational slots | $b(n+2)$ | $b(n+2)$ | $b(n+2)$ |
| Coordinate-pair integer slots | 0 | $2r$ | $2r$ |
| Omission zero comparisons | 0 | 0 | $n(3-r)$ |

The retained rational-slot total is input + prepared + output. The canonical payload convention for reduced rational $a/c$ with $c>0$ counts $1+\operatorname{bitlen}(|a|)+\operatorname{bitlen}(c)$ bits, with $\operatorname{bitlen}(0)=0$; sum over retained lists. The coordinate metadata payload independently sums $\max(1,\operatorname{bitlen}(i))$ for the stored pair indices. Two common integer slots record $n,b$. These are defined logical quantities, not claims of actual object-memory size, wall-clock duration or optimal bit encoding.

### 3.5 Measured count records (maker execution, relayed)

The supplemental script returned 60/60 matching method/workload records over 20 workloads; the independent C15.7 formal check confirms that all 60 rows match the count definitions. An independent rerun of the supplemental Python script has not been reported; the accepted C15.7 formal computation is separate evidence. The two tables below display the supplied length-64, batch-9 cases. All three columns in each comparison use the same 128 scalar coefficient entries, 512 materialized matrix entries and 18 seed entries. Each entry in a rational storage pair is (slots, canonical payload bits); operation pairs are (multiplications, additions). No fitted parameter is used by any method. The counts include all ordered output records and the endpoint. Neither the scalar coefficient entries nor the common two integer metadata slots are double-counted in the materialized rational input.

**Pattern `LQRQ`, n=64, b=9.**

| Quantity | D: direct comparator | F: full-lift comparator | S: RMA supplied coordinates |
|---|---:|---:|---:|
| Supplied scalar parameters | 128 | 128 | 128 |
| Materialized matrix parameters | 512 | 512 | 512 |
| Seed coordinates | 18 | 18 | 18 |
| Query width | 0 | 3 | 2 |
| Preprocessing operations | (0, 0) | (1600, 1536) | (1600, 1536) |
| Evaluation operations | (5760, 5760) | (1791, 1764) | (1206, 1188) |
| Input slots / bits | (530, 1520) | (530, 1520) | (530, 1520) |
| Prepared slots / bits | (0, 0) | (196, 1849) | (132, 1721) |
| Output slots / bits | (594, 9930) | (594, 9930) | (594, 9930) |
| Total retained slots / bits | (1124, 11450) | (1320, 13299) | (1256, 13171) |
| Coordinate metadata slots / bits | (0, 0) | (6, 6) | (4, 4) |
| Common integer metadata slots | 2 | 2 | 2 |
| Omitted-coefficient checks | 0 | 0 | 64 |
| Exact output error | 0 | 0 | 0 |

**Pattern `LQMR`, n=64, b=9.**

| Quantity | D: direct comparator | F: full-lift comparator | S: RMA supplied coordinates |
|---|---:|---:|---:|
| Supplied scalar parameters | 128 | 128 | 128 |
| Materialized matrix parameters | 512 | 512 | 512 |
| Seed coordinates | 18 | 18 | 18 |
| Query width | 0 | 3 | 3 |
| Preprocessing operations | (0, 0) | (1600, 1536) | (1600, 1536) |
| Evaluation operations | (5760, 5760) | (1791, 1764) | (1791, 1764) |
| Input slots / bits | (530, 1968) | (530, 1968) | (530, 1968) |
| Prepared slots / bits | (0, 0) | (196, 11774) | (196, 11774) |
| Output slots / bits | (594, 42816) | (594, 42816) | (594, 42816) |
| Total retained slots / bits | (1124, 44784) | (1320, 56558) | (1320, 56558) |
| Coordinate metadata slots / bits | (0, 0) | (6, 6) | (6, 6) |
| Common integer metadata slots | 2 | 2 | 2 |
| Omitted-coefficient checks | 0 | 0 | 0 |
| Exact output error | 0 | 0 | 0 |

The complete 60 records are in `M05_M06_RESULTS.json`, including the empty-word cases. These measurements are descriptive counts under the specified conventions. The supplied-coordinate workload does not charge an automatic discovery algorithm: M05 saturation is a separate computation and its insertion and sweep counts are reported separately. Rational arithmetic operations have variable bit costs; the measured counts are not bit-complexity bounds. Elapsed time and peak memory are not measured by these tables.

## 4. Related mathematics and exact scope

RMA is the retention/Tape algebra of our own Retained Difference root. The Tape and ordered-retention rules are RMA objects with native lineage in `EQ-009` and the registered Toledo append-only record step `EQ-009/E.01.v1`. Existing mathematical results are credited here as comparators where their finite algebra corresponds to RMA; they are not the source of the Tape or the derivational parents of RMA objects.

The comparison table is drawn from `docs/M07_RECONCILIATION.md`, covering 107/107 statement groups. K credits identical known results; E denotes our object (Toledo parent named) with the stated delta and comparator overlap credited; F is a specific fixture, D a diagnostic or counting record, and O an open proposition group. The reconciled counts remain K=65, E=23, F=9, D=9, O=1. These correspondence labels are independent of formal proof tier and registration. M07 names direct registered parents and inherited Tape lineage separately; where the particular construction is not yet in Toledo, it says so explicitly.

| RMA family | Credited comparator correspondence | Exact RMA scope |
|---|---|---|
| C1–C3 | Semidirect products of monoids, matrix congruence, list monoids, polarization [S1, Q1] | Matrix endpoint composed with ordered quadratic forms under pullback; distinguish ordered equality from its aggregate and endpoint quotients. |
| C4 | Finite discrete Lyapunov/Stein differences and telescoping [A1, A2] | Retain the individual local forms and metric-change terms as declared data. |
| C5–C6 | Generalized inverses, kernel factorization, rank factorization, quadratic lifting [G1, Q1, Q2] | Finite section and reconstruction certificates, ordered query outputs and explicit noncollapse witnesses. |
| C6.6 | Gaussian elimination, independent row selection, reflexive generalized inverses [G1, G2] | Deterministic pivot order, explicit finite fuel, proof-only shadow, empty shapes, refusal certificates and checked basis construction. |
| C7, C9 | Companion matrices, centered damping, discrete energy balance, elementary diagonal/parity rank [R1]; elementary rational identities (public algebra) | Specified rational scalar realization and exact ordered loss records. C7.4, C7.5 and C9.1–C9.7 are K; Coq proof pointers in Appendix A. |
| C10–C13 | Deterministic output transducers, stable quotient partitions, future distinguishability [S2, W1] | RMA finite history-mode rule and residual certificate preserve the ordered Tape, not only the successor label. |
| C14 | Quadratic lift, constrained switched-system observability, invariant row-space saturation [Q2, A4, W1] | Supplied finite allowed-edge graph, mode-indexed certificates, finite provenance and explicit actual-seed refusal. All C14 conclusions are accepted under their stated hypotheses; actual saturation output is certified by C14.5, C14.6A/C and `rma_c14_7_on_output`. |
| C15 | Finite dense arithmetic loop accounting [A5] | Fixed workloads, explicit storage convention and exact output agreement. C15.1–C15.7 formally accepted; 60 table rows checked. |

For the ordered operator, define the matrix monoid with execution-ordered product $A\mathbin{\circ}B=BA$ and the list monoid with concatenation. Pullback acts by list endomorphisms, and the RMA multiplication is a semidirect-product instance. The use of an ordered form list rather than a sum is part of the carrier, so loss of order under aggregation is expected and is witnessed concretely by C11. A finite quadratic lift is the degree-two coordinate representation of the linear action. The construction of a minimal invariant row space by adding independent propagated rows is related to standard finite observability span calculations; its mode and edge restrictions are explicitly supplied. RMA does not assert controllability, a minimal realization of the full physical source, or equality with a statistical estimation method.

C9.1–C9.7 are class K: elementary rational identity (public algebra); proved in Coq, see theorem names in Appendix A. The centered recurrence gives the quadratic value $q_{G_k}(z)=(x-y)^2+kxy$ by expansion. Subtracting the value at the successor $(u,x)$ and substituting the recurrence gives the loss $\lambda(u-y)^2$. The sum-of-squares decomposition in Section 2.3 proves positivity on the declared domain. These rational identities require no author-specific attribution or external physical premise. Appending the loss in order is the RMA retention rule, with native parent `EQ-009/E.01.v1`.

### 4.1 Library reconciliation

The independent Lean/Mathlib report gives the following precise search results, all on its declared subset. KNOWN: C1.4 (`List.length_append`, with length of map); C1.6 (`Matrix.isHermitian_conjTranspose_mul_mul` over rational trivial star); and C6.4 auxiliary (`RankCondition`, `Matrix.rank_mul_le_left`). These are credited as existing mathematics. EXTENDS: C1.1–C1.3, C5.1–C5.2, C6.4 and C9.6, with the local library-interface differences documented in M07. NOT-FOUND: C2.6, C5.7, C7.1–C7.2, C9.1–C9.4. NOT-FOUND describes that particular library search, not absence from mathematical literature. In particular the discrete energy balance is K despite the Mathlib search result, and the explicit positivity certificate remains K despite the library-interface EXTENDS label. No conflict follows.

The Toledo comparison in M07 includes `weld/M.63.v1` and `weld/M.64.v1` as duplicate candidates for dynamic congruence and sufficiency-kernel inclusion. The maker's 1,352-entry named snapshot and the custodian's 1,344-entry snapshot are not assumed identical. Exact statement correspondence and contamination clearance on the accepted registry snapshot remain registration requirements. Neither candidate is invoked as a proof of an RMA proposition. The standard mathematical comparisons are Class A or C, not load-bearing physical axioms.

### 4.2 References

The reference keys and citation scope are retained from M07. External works are comparisons only. Where a source was not available in full, the reconciliation limits its claim to the bibliographic or abstract-level correspondence and the stated finite algebraic mapping.

- **[S1]** Tesson and Thérien, *Logic Meets Algebra: the Case of Regular Languages* (2007), section 3.2, semidirect products of monoids: https://doi.org/10.2168/LMCS-3(1:4)2007 . General construction; RMA uses finite lists of rational forms and an action of the matrix monoid with execution order reversed.
- **[S2]** E. F. Moore, *Gedanken-Experiments on Sequential Machines* (1956), in Automata Studies, pp. 129–154: https://doi.org/10.1515/9781400882618-006 . Output distinguishability and state equivalence; compare deterministic Moore/Mealy transducers, stable partitions and Myhill–Nerode style future distinguishability.
- **[Q1]** *Polarization identity*, Encyclopedia of Mathematics: https://encyclopediaofmath.org/wiki/Polarization_identity . Symmetric bilinear reconstruction in characteristic not two. Standard congruence and coordinate change are finite matrix algebra.
- **[Q2]** Shipley, *State Estimation in Discrete-Time Linear Systems with Quadratic Form Observers* (1973): https://digitalrepository.unm.edu/ece_etds/471/ ; A. Fasano, A. Germani and A. Monteriù, *Reduced-Order Quadratic Kalman-Like Filtering of Non-Gaussian Systems*, IEEE Transactions on Automatic Control 58(7), 1744–1757 (2013), https://doi.org/10.1109/TAC.2013.2246474 . Related second-Kronecker-power observable system; noise and estimation claims are not used. DOI and bibliographic metadata verified against institutional and bibliographic records; publisher full text not retrieved.
- **[G1]** R. Penrose, *A generalized inverse for matrices* (1955), Math. Proc. Cambridge Philos. Soc. 51, 406–413: https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/generalized-inverse-for-matrices/5F4516D6B9989BB6563A4B267CC7D615 ; Ben-Israel and Greville, *Generalized Inverses: Theory and Applications*, 2nd ed. (2003). Standard rank factorization and inner/reflexive generalized inverses.
- **[G2]** G. Strang, *Elimination and Factorization* (2023): https://arxiv.org/abs/2304.02659 . Standard row elimination, independent columns and row/null spaces. RMA's explicit shadow, fuel and empty-shape contracts specify its algorithm, not a different linear algebra.
- **[A1]** Standard finite discrete Lyapunov (Stein) differences and telescoping; see Kalman [A2] for linear-system context. Exact finite identity shown in section 4, not a claim that these sources state C4 verbatim.
- **[A2]** R. E. Kalman, *Mathematical Description of Linear Dynamical Systems* (1963): https://doi.org/10.1137/0301010 . Observability, controllability, irreducible realizations. RMA does not assert reachability or a minimal realization of an entire physical system.
- **[A4]** M. Baştuğ, M. Petreczky, R. Wisniewski, J. Leth, *Reachability and observability reduction for linear switched systems with constrained switching*, Automatica 74, 162–170 (2016), https://doi.org/10.1016/j.automatica.2016.08.002 . Related arXiv manuscript has a different title, *Model Reduction of Linear Switched Systems by Restricting Discrete Dynamics*, https://arxiv.org/abs/1409.1444 . Comparison for mode/edge-constrained invariant query spaces.
- **[A5]** Standard exact arithmetic loop counting and dense matrix multiplication; counts in C15 follow directly from the explicit kernels, not a cited performance bound. Integer payload convention is a declared finite definition.
- **[R1]** Standard companion-matrix recurrence representation; e.g. Charles M. Fiduccia, *An Efficient Formula for Linear Recurrences*, SIAM Journal on Computing 14(1), 106–112 (1985), https://doi.org/10.1137/0214007 ; University of Puget Sound, *Linear Recurrence Relations*, https://linear.pugetsound.edu/scla/html/section-recurrence-relations.html . Elementary powers and monomial matrices.
- **[W1]** S. Kiefer, *Notes on Equivalence and Minimization of Weighted Automata* (2020), https://arxiv.org/abs/2009.01217 ; S. Kiefer, A. S. Murawski, J. Ouaknine, B. Wachter and J. Worrell, *On the Complexity of Equivalence and Minimisation for Q-weighted Automata*, Logical Methods in Computer Science 9(1), article 8 (2013), https://doi.org/10.2168/LMCS-9(1:8)2013 . Compare finite span exploration and rank minimality.
- **[L1]** Custodian Lean 4.36.0 / Mathlib v4.36.0 results; public documentation for Hermitian congruence https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Hermitian.html and rank porting index https://leanprover-community.github.io/mathlib-port-status/file/data/matrix/rank . Library names reported by checker are version-specific.
- **[X1]** Elimelech et al., *Algorithm-assisted discovery of an intrinsic order among mathematical constants* (2024): https://doi.org/10.1073/pnas.2321440121 . Conservative matrix fields inspired earlier RMA exploration; only finite ordered products are compared. No conservative/path-independent field axiom or constant-limit construction is adopted.

## 5. Limits and declared choices

| Boundary | Status and exact remaining obligation |
|---|---|
| O-IFP-BRIDGE.1 | OPEN: provide an admissible full finite source-state carrier and a licensed representation with defined context, observations and labelled Tape. |
| O-IFP-BRIDGE.2 | OPEN: derive the finite operator family and autonomous branch rule from the retained source state. A supplied branch table does not discharge it. |
| O-IFP-BRIDGE.3 | OPEN: prove the commuting successor and preservation of the required licensed observations and ordered labelled append for every admitted source input. |
| Physical agency access | OPEN: establish that the required sufficient coordinates are obtainable from the agency's licensed accessible records. A mathematical projection does not prove access. |
| O-M05-FULL | OPEN: derive a finite edge cover and commuting representation from the full IFP source domain. |
| O-M05-RETURN | OPEN: a complete finite certificate procedure for a separately specified general-family return question. The scalar classification and supplied-word test do not settle it. |
| O-M05-NUMBER | OPEN: identify the specified number-theoretic object from licensed retained structure and a sufficient readout. Bounded nonreturn alone is not such identification. |
| Implementation | The Coq mathematical constructor is accepted; Python interpreter correctness is not proved. The full adaptive certificate, C14 combined-query/adaptive integration and a unified v1.0 reproduction entrypoint remain integration requirements. |
| M05–M06 | 19/19 groups EXACT; actual saturation output satisfies the proved provenance and certificate conditions needed by C14.7. C14.9 is accepted on its abstract interface; concrete instantiation is not asserted. Independent supplemental Python rerun has not been reported. Counts are descriptive under the declared conventions, and finite diagnostics are not theorems. |
| Registry | Duplicate resolution and registration remain release requirements. Internal RMA parents remain registration PROPOSAL even where their proof tier is Th_coqc. |
| Release | Release candidate; acceptance HOLD. The integrated formal build, Python tests, coverage, Ruff, citation validation and leak checks are reported complete. Integrated REUSE lint is compliant. The independent A4 audit reproduced every paper number and confirmed formal fidelity; bookkeeping reconciliation, final manifest and author release decision remain required. |
| Integration build | Earlier v1.0-rc, custodian MEASURED: four formal branches merged without .v or STATEMENTS conflicts; Coq 124/124 Closed (59 + 9 + 27 + 29), 0 errors, 0 warnings; MathComp 71/71 Closed; Lean lake build OK, 20 theorems with the standard three axioms only, no sorryAx; historical pytest 86 passed, 100% statement coverage; Ruff and cffconvert pass; leak checks clean. Integrated REUSE lint: compliant. |

The work begins from declared finite retained differences and representations, not from an externally imposed physical ontology. The unit-mass normalization, zero source, supplied coefficients, sign classifier, finite mode machine, allowed edge list, observations and comparison workload are declared choices. Changing any of them requires checking the appropriate certificate. Generalized inverses need not be orthogonal. The reduced representation does not delete the universal Tape. Neither minimum linear query dimension nor exact reconstruction implies a minimum number of nonlinear observations, minimum bit storage, a particular physical agency, or a global physical conservation law.

## 6. Reproduction

The repository is currently private. A person with authorized access and the specified tools can reproduce the reported computations; the complete release is subject to the author's publication decision. Reproducibility is an execution and statement-checking requirement, not endorsement by another party.

### 6.1 Accepted executable baseline

The accepted maker archive `rma-0.3.1.zip` has SHA-256 `eb59c7d01383b7e8d5b7788d7ac651a02f425724316070ef359db8d65f3400b2`. Verify the archive manifest in a clean extraction before installing or adding other files. The following commands reproduce the baseline Python results with Python 3.10 or later (the minimum-version run itself remains to be recorded if not supplied by the custodian):

```sh
sha256sum -c MANIFEST.sha256
python -m pip install -e '.[dev]'
python scripts/reproduce.py
coverage erase
coverage run -m pytest -q
coverage report --fail-under=100
ruff check .
reuse lint
cffconvert --validate
```

Expected independent baseline record: 86 tests, 435/435 package statements, 1,807 frozen diagnostic cases, 66 PASS and one NOT RUN in the indexed ledger, zero Ruff findings, REUSE 29/29, valid citation. The baseline NOT RUN row remains an accurate historical record of the unrestricted C10.5 obligation.

The supplemental scripts are supplied as separate maker artifacts; run them against the installed accepted baseline, using their preserved freeze and result records. Their inclusion in an integrated v1.0 tree must be verified at the release gate.

```sh
python check_c66.py
python -O check_c66.py
python check_m05_m06.py > normal.json
python -O check_m05_m06.py > optimized.json
cmp normal.json optimized.json
cmp normal.json M05_M06_RESULTS.json
```

C6.6 expected independent counts: 591 solved, 270 refused, 1,621 basis/section cases (15 zero-rank included). M05/M06 expected maker counts: 7,317 path/seed replay cases, 448 scalar rotation cases, one noncollapse control, 60 method/workload records. The supplemental M05/M06 Python rerun has not been reported independently; the custodian separately reports the Coq saturation run and the 60-row formal count verification.

### 6.2 Primary formal branches

Use Coq 8.20.1 with the standard library and the branch-specific source/report. The following commands illustrate separate clean worktrees of the recorded branches, not a merged release build. The branch names and theorem identifiers in Appendix A were read from the independent checker reports. Preserve each branch's assumption output and compare against its own inventory.

```sh
git clone https://github.com/morrocwi/rma.git
cd rma
git fetch origin
git worktree add --detach ../rma-base origin/main
git worktree add --detach ../rma-c66 origin/c6-6-check
git worktree add --detach ../rma-c105 origin/c10-5-check
git worktree add --detach ../rma-m0506 origin/m05-m06-check
make -C ../rma-base/coq
make -C ../rma-base/coq assumptions
make -C ../rma-c66/coq
make -C ../rma-c66/coq assumptions_c66
make -C ../rma-c105/coq
make -C ../rma-c105/coq assumptions_c105
make -C ../rma-m0506/coq
make -C ../rma-m0506/coq assumptions_m0506
```

The expected independent records are 59/59, 27/27, 9/9 and 29/29 Closed respectively, with zero compilation errors and warnings in each reported primary build. See `coq/CHECK_REPORT.md`, `coq/CHECK_REPORT_C66.md`, `coq/CHECK_REPORT_C105.md` and `coq/CHECK_REPORT_M0506.md` on the corresponding branches, and `ASSUMPTIONS.txt`, `ASSUMPTIONS_C66.txt`, `ASSUMPTIONS_C105.txt` and `ASSUMPTIONS_M0506.txt` under `coq/`. Exact branch references should be recorded by the custodian in the release manifest; mutable branches alone are not an immutable release identifier. The M05/M06 branch also contains the reconciled C10.5 material and the C6.6 constructor; shared declarations are not counted again. The four additional M05 declarations are identified in Appendix A from the final custodian report. These are the separate branch inventories. The custodian subsequently measured the merged build independently; its results are reported in Section 6.4.

### 6.3 Standard-library and kernel cross-checks

Lean: use branch `lean-crosscheck`, Lean 4.36.0, Mathlib v4.36.0. The measured invocation in `lean/LEAN_REPORT.md` is:

```sh
cd lean
lake exe cache get
lake env lean RMA/Core.lean
```

Expected: 20 printed reports with the three stated library axioms, zero elaboration errors and warnings. The eight Lake advisories are separately reported. This is not an axiom-free Lean result.

MathComp: use branch `mathcomp-crosscheck`, Rocq 9.1.1, MathComp 2.5.0 (`rat`), and the environment described in `coq_mathcomp/MC_REPORT.md`. With the matching `coqc` on PATH, run its `make assumptions` target (or supply the documented `COQC` command). The final measured result is 57/57 baseline groups EXACT and 71/71 Closed declarations, with zero errors. The representation bridge includes rank. The reported deprecation warning is recorded separately from the primary Coq gate.

### 6.4 Release acceptance

The custodian reports the following measured integrated v1.0-rc results. The four primary formal branches were merged without conflicts in .v or STATEMENTS files. This is a separate execution record, not an addition to the original branch inventories.

| Integrated check | Custodian result |
|---|---|
| Coq 8.20.1 | Measured clean-clone: 124 Closed (59 + 9 + 27 + 29), coqchk no axioms; revised inventory 125 including the column-invariant export, pushed; integrated rerun measured: Coq 125/125 Closed (C66 28), coqchk no axioms, MathComp 71, Lean 20, pytest 88 |
| MathComp / Rocq | 71/71 Closed |
| Lean / Mathlib | lake build OK; 20 theorems with the standard three axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx` |
| Python | pytest 88 passed; 100% statement and branch coverage |
| Clean-clone make all | Exit 0 in 274 s (independent A4 re-audit) |
| Ruff | PASS |
| cffconvert | PASS |
| Leak checks | Clean |
| Integrated REUSE lint | Compliant |

The maker has not rerun the merged build. Independent A4 re-audit (MEASURED, reported): 13 of 17 previous FAILs now PASS; clean-clone `make all` exit 0 in 274 s; Coq 124 Closed, coqchk no axioms; MathComp 71; Lean 20; pytest 88 passed, 100% statement and branch coverage. The independent A4 re-audit read 97/107 groups directly (all groups with formal theorems): 96 were EXACT or STRONGER and C6.6b was narrower at its public theorem boundary. The custodian reports the repair `rma_c6_6b_column_invariant` (in `coq/RMA_C66.v`, intended integrated branch `v1.0-rc`, pushed). This exports the frozen column invariant; no proposition or group count changes. Revised inventory: 125 primary declarations in 97 groups; measured clean-clone inventory before that repair: 124 Closed. The 125-declaration integrated assumptions/build rerun is measured: Coq 125/125 Closed (C66 28), coqchk no axioms, MathComp 71, Lean 20, pytest 88. The reported checks satisfy their respective measured gates; they do not imply that the integrated manifest, one-command reproduction of all supplemental diagnostics, minimum Python-version check, remaining executable interface integration or registry reconciliation has been completed. Preserve the integrated logs and the immutable release reference in the final manifest. A failed run remains in the evidence history. The independent A4 audit reports 25/25 sampled theorems EXACT with quoted carriers, seven compiling vacuity witnesses, coqchk with no axioms, reproduction of every number in the previously audited paper, byte-identical frozen statement files and retirement of all eight historical root-weld parent citations. Acceptance remains HOLD for bookkeeping reconciliation, final manifest and author decision. No release authorization is inferred.

## Appendix A — Accepted Coq declaration index

Rows are transcribed from the independent checker reports named in section 6.2, except the explicitly marked custodian-reported C6.6b export repair awaiting push. `Closed` means the checker reported `Closed under the global context`; the maker has not recompiled these sources. The grouped statement identifiers refer to the frozen contracts and their errata, including the C4 carrier clarification. The auxiliary rank proof and the formal C8.6 fixture are additional baseline declarations, not additional inventory groups. The C8 execution records remain finite_diagnostic. Every mathematical theorem summarized in section 2 is linked to its full statement ID and actual declaration name(s) below.

| Statement | Coq declaration(s) | Branch | Source under coq/ | Tier |
|---|---|---|---|---|
| C1.1 | `rma_c1_1_compose_run` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C1.2 | `rma_c1_2_assoc` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C1.3 | `rma_c1_3_identity` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C1.4 | `rma_c1_4_append_noninverse` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C1.5 | `rma_c1_5_word_fold` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C1.6 | `rma_c1_6_symmetry` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C2.1 | `rma_c2_1_equivalence_chain` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C2.2 | `rma_c2_2_aggregate_compose` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C2.3 | `rma_c2_3_congruence` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C2.4 | `rma_c2_4_form_witness` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C2.5 | `rma_c2_5_operator_witness` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C2.6 | `rma_c2_6_strictness` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C3.1 | `rma_c3_1_coordinate_action` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C3.2 | `rma_c3_2_coordinate_compose` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C3.3 | `rma_c3_3_coordinate_roundtrip` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C4.1 | `rma_c4_1_fixed_ledger` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C4.2 | `rma_c4_2_endpoint_aggregate` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C4.3 | `rma_c4_3_variable_ledger` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C4.4 | `rma_c4_4_evaluated_ledger` | `main` | `RMA_M02_Compose.v` | Th_coqc |
| C5.1 | `rma_c5_1_residual_certificate` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C5.2 | `rma_c5_2_quadratic_decoder` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C5.3 | `rma_c5_3_finite_necessity` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C5.4 | `rma_c5_4_noncollapse_witness` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C5.5 | `rma_c5_5_ordered_decoder` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C5.6 | `rma_c5_6_endpoint_decoder` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C5.7 | `rma_c5_7_row_factor` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C6.1 | `rma_c6_1_quadratic_lift` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C6.2 | `rma_c6_2_linear_decode` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C6.3 | `rma_c6_3_coefficient_witness` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C6.4 | `rma_c6_4_minimum_dimension` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C6.4 auxiliary | `rma_c6_4_aux_rank_bound` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C6.5 | `rma_c6_5_finite_seed_minimum` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C7.1 | `rma_c7_1_two_tick` | `main` | `RMA_M05_Rotation.v` | Th_coqc |
| C7.2 | `rma_c7_2_prefix_parity` | `main` | `RMA_M05_Rotation.v` | Th_coqc |
| C7.3 | `rma_c7_3_diagonal_history` | `main` | `RMA_M05_Rotation.v` | Th_coqc |
| C7.4 | `rma_c7_4_two_queries` | `main` | `RMA_M05_Rotation.v` | Th_coqc |
| C7.5 | `rma_c7_5_parity_rank` | `main` | `RMA_M05_Rotation.v` | Th_coqc |
| C7.6 | `rma_c7_6_mixed_rank_witness` | `main` | `RMA_M05_Rotation.v` | Th_coqc |
| C9.1 | `rma_c9_1_scalar_residual` | `main` | `RMA_M01_Scalar.v` | Th_coqc |
| C9.2 | `rma_c9_2_scalar_unique` | `main` | `RMA_M01_Scalar.v` | Th_coqc |
| C9.3 | `rma_c9_3_quadratic_append` | `main` | `RMA_M01_Scalar.v` | Th_coqc |
| C9.4 | `rma_c9_4_tape_balance` | `main` | `RMA_M01_Scalar.v` | Th_coqc |
| C9.5 | `rma_c9_5_matrix_balance` | `main` | `RMA_M01_Scalar.v` | Th_coqc |
| C9.6 | `rma_c9_6_positive_metric` | `main` | `RMA_M01_Scalar.v` | Th_coqc |
| C9.7 | `rma_c9_7_scalar_inverse` | `main` | `RMA_M01_Scalar.v` | Th_coqc |
| C10.1 | `rma_c10_1_replay` | `main` | `RMA_M03_Adaptive.v` | Th_coqc |
| C10.2 | `rma_c10_2_tape_prefix` | `main` | `RMA_M03_Adaptive.v` | Th_coqc |
| C10.3 | `rma_c10_3_execution_append` | `main` | `RMA_M03_Adaptive.v` | Th_coqc |
| C10.4 | `rma_c10_4_history_sensitive` | `main` | `RMA_M03_Adaptive.v` | Th_coqc |
| C11.1 | `rma_c11_1_collision_aggregate` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C11.2 | `rma_c11_2_collision_order` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C11.3 | `rma_c11_3_collision_decoder` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C12.1 | `rma_c12_1_quotient_step` | `main` | `RMA_M03_Adaptive.v` | Th_coqc |
| C12.2 | `rma_c12_2_quotient_horizon` | `main` | `RMA_M03_Adaptive.v` | Th_coqc |
| C12.3 | `rma_c12_3_quotient_refusal` | `main` | `RMA_M03_Adaptive.v` | Th_coqc |
| C13.1 | `rma_c13_1_append_admission` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C13.2 | `rma_c13_2_ordered_replay` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C13.3 | `rma_c13_3_append_refusal` | `main` | `RMA_M04_Readout.v` | Th_coqc |
| C8.6 | `rma_c8_6_rotation_fixtures` | `main` | `RMA_M05_Rotation.v` | Th_coqc |
| C6.6a | `rma_c6_6a_row_invariant`, `rma_c6_6a_elementary` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6b | `rma_c6_6b_pivot_bound`, `rma_c6_6b_scan_bounds` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6b (export repair; same group) | `rma_c6_6b_column_invariant` | `v1.0-rc` (pushed) | `RMA_C66.v` (reported) | Pushed; integrated verification measured: Coq 125/125 Closed (C66 28), coqchk no axioms, MathComp 71, Lean 20, pytest 88 |
| C6.6c | `rma_c6_6c_solver_success` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6d | `rma_c6_6d_refusal`, `rma_c6_6d_empty_rows`, `rma_c6_6d_dichotomy` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6e | `rma_c6_6e_greedy_invariant` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6f | `rma_c6_6f_constructor`, `rma_c6_6f_seed_minimum` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6g | `rma_c6_6g_bounds_a`, `rma_c6_6g_zero_rank_b`, `rma_c6_6g_deficient_c`, `rma_c6_6g_solver_no_rows_d`, `rma_c6_6g_solver_no_columns_d` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6h | `rma_c6_6h_identities`, `rma_c6_6h_section` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6i | `rma_c6_6i_validator_a`, `rma_c6_6i_validator_b`, `rma_c6_6i_validator_c` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6j | `rma_c6_6j_row_span`, `rma_c6_6j_linear_sufficient` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6k | `rma_c6_6k_form_constructor_a`, `rma_c6_6k_form_constructor_b` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C6.6l | `rma_c6_6l_finite_witnesses`, `rma_c6_6l_negative_controls` | `c6-6-check` | `RMA_C66.v` | Th_coqc |
| C10.5a | `rma_c10_5a_mode_append` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C10.5b | `rma_c10_5b_successor` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C10.5c | `rma_c10_5c_readout` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C10.5d | `rma_c10_5d_commute` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C10.5e | `rma_c10_5e_horizon` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C10.5f | `rma_c10_5f_refusal` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C10.5g | `rma_c10_5g_decision` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C10.5h | `rma_c10_5h_empty_image` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C10.5i | `rma_c10_5i_fixture` | `c10-5-check` | `RMA_C105.v` | Th_coqc |
| C14.1 | `rma_c14_1_lift_transfer` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.2 | `rma_c14_2_edge_intertwine` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.3 | `rma_c14_3_path_closure` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.4 | `rma_c14_4_membership_refusal` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.5 | `rma_c14_5_saturation` | `m05-m06-check` | `RMA_M05_Sat.v` | Th_coqc |
| C14.6A | `rma_c14_6A_provenance` | `m05-m06-check` | `RMA_M05_Sat.v` | Th_coqc |
| C14.6B | `rma_c14_6B_span` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.6C | `rma_c14_6C_degenerate` | `m05-m06-check` | `RMA_M05_Sat.v` | Th_coqc |
| C14.7 | `rma_c14_7_minimal_space`, `rma_c14_7_mutual` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.7 (application to output) | `rma_c14_7_on_output` | `m05-m06-check` | `RMA_M05_Sat.v` | Th_coqc |
| C14.8 | `rma_c14_8_combined_transfer`, `rma_c14_8_combined_closure`, `rma_c14_8_seed_identification` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.9 | `rma_c14_9_adaptive_replay` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.10 | `rma_c14_10_seed_refusal` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.11 | `rma_c14_11_return_classification`, `rma_c14_11_trivial_cases` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C14.12 | `rma_c14_12_repeated_word`, `rma_c14_12_tape` | `m05-m06-check` | `RMA_M05.v` | Th_coqc |
| C15.1 | `rma_c15_1_primitive_counts` | `m05-m06-check` | `RMA_M06.v` | Th_coqc |
| C15.2 | `rma_c15_2_direct_counts` | `m05-m06-check` | `RMA_M06.v` | Th_coqc |
| C15.3 | `rma_c15_3_precomposed_counts` | `m05-m06-check` | `RMA_M06.v` | Th_coqc |
| C15.4 | `rma_c15_4_coordinate_admission` | `m05-m06-check` | `RMA_M06.v` | Th_coqc |
| C15.5 | `rma_c15_5_storage_slots` | `m05-m06-check` | `RMA_M06.v` | Th_coqc |
| C15.6 | `rma_c15_6_bitlen`, `rma_c15_6_payload` | `m05-m06-check` | `RMA_M06.v` | Th_coqc |
| C15.7 | `rma_c15_7_alphabet`, `rma_c15_7_frozen_table` | `m05-m06-check` | `RMA_M06.v` | Th_coqc |

**End of paper.**
