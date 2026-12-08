(* SPDX-License-Identifier: MIT *)
(* RMA common carrier D01-D07 restated on MathComp primitives.
   Scalars: rat.  Matrices: 'M[rat]_(m,n).  Vectors: 'cV[rat]_d (columns).
   Tape: seq rat.  Form lists: seq 'M[rat]_d.
   Operator composition: matrix product plus seq concatenation (D05).
   No real numbers, no limits, no axioms. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* D01/D02 *)
Definition sym d (H : 'M[rat]_d) : bool := H^T == H.
Definition pull d (A H : 'M[rat]_d) : 'M[rat]_d := A^T *m H *m A.

(* D03: quad(H,z) = SUM_i SUM_j z[i]*H[i,j]*z[j] *)
Definition quad d (H : 'M[rat]_d) (z : 'cV[rat]_d) : rat :=
  \sum_(i < d) \sum_(j < d) z i 0 * H i j * z j 0.
Definition Tape := seq rat.
Definition read d (Hl : seq 'M[rat]_d) (z : 'cV[rat]_d) : seq rat :=
  [seq quad H z | H <- Hl].
Definition total d (Hl : seq 'M[rat]_d) : 'M[rat]_d := \sum_(H <- Hl) H.

(* D04 *)
Record op d := P { opA : 'M[rat]_d; opH : seq 'M[rat]_d }.
Arguments P {d}.
Definition forms d (p : op d) := opH p.
Definition endpoint d (p : op d) := opA p.
Definition aggregate d (p : op d) := total (opH p).
Definition run d (p : op d) (z : 'cV[rat]_d) (T : Tape) : 'cV[rat]_d * Tape :=
  (opA p *m z, T ++ read (opH p) z).

(* D05 *)
Definition pull_list d (A : 'M[rat]_d) (Kl : seq 'M[rat]_d) := [seq pull A K | K <- Kl].
Definition star d (p q : op d) : op d :=
  P (opA q *m opA p) (opH p ++ pull_list (opA p) (opH q)).
Definition unit d : op d := P 1%:M [::].
Definition fold d (w : seq (op d)) : op d := foldl (@star d) (unit d) w.

Lemma fold_nil d : fold [::] = unit d. Proof. by []. Qed.
Lemma fold_rcons d (w : seq (op d)) p : fold (rcons w p) = star (fold w) p.
Proof. by rewrite /fold foldl_rcons. Qed.

(* D06: steps indexed 1..n by functions As, Hs *)
Fixpoint Upre d (As : nat -> 'M[rat]_d) (i : nat) : 'M[rat]_d :=
  if i is i'.+1 then As i *m Upre As i' else 1%:M.
Definition Jf d (As Hs : nat -> 'M[rat]_d) (i : nat) : 'M[rat]_d :=
  (Upre As i.-1)^T *m Hs i *m Upre As i.-1.
Definition word d (As Hs : nat -> 'M[rat]_d) (n : nat) : seq (op d) :=
  [seq P (As i) [:: Hs i] | i <- iota 1 n].

(* D07 *)
Definition ev d (i : 'I_d) : 'cV[rat]_d := delta_mx i 0.
Definition Seeds d : seq 'cV[rat]_d :=
  [seq ev i | i <- enum 'I_d] ++
  [seq ev i + ev j | i <- enum 'I_d, j <- [seq j <- enum 'I_d | (nat_of_ord i < nat_of_ord j)%N]].

(* ---------- generic lemmas ---------- *)
Lemma quadE d (H : 'M[rat]_d) z : quad H z = (z^T *m H *m z) 0 0.
Proof.
rewrite /quad exchange_big mxE; apply: eq_bigr => j _; rewrite mxE mulr_suml.
by apply: eq_bigr => i _; rewrite !mxE.
Qed.

Definition bil d (x : 'cV[rat]_d) (H : 'M[rat]_d) (y : 'cV[rat]_d) : rat :=
  (x^T *m H *m y) 0 0.

Lemma bil_ev d (H : 'M[rat]_d) i j : bil (ev i) H (ev j) = H i j.
Proof.
rewrite /bil /ev trmx_delta -rowE -colE !mxE.
by [].
Qed.

Lemma bilDl d (x y z : 'cV[rat]_d) H : bil (x + y) H z = bil x H z + bil y H z.
Proof. by rewrite /bil linearD /= !mulmxDl mxE. Qed.
Lemma bilDr d (x y z : 'cV[rat]_d) H : bil x H (y + z) = bil x H y + bil x H z.
Proof. by rewrite /bil mulmxDr mxE. Qed.

Lemma quad_bil d (H : 'M[rat]_d) z : quad H z = bil z H z.
Proof. by rewrite quadE. Qed.

Lemma quad_pull d (A H : 'M[rat]_d) z : quad (pull A H) z = quad H (A *m z).
Proof. by rewrite !quadE /pull trmx_mul !mulmxA. Qed.

Lemma read_pull d (A : 'M[rat]_d) Kl z : read (pull_list A Kl) z = read Kl (A *m z).
Proof. by rewrite /read /pull_list -map_comp; apply: eq_map => K /=; rewrite quad_pull. Qed.

Lemma pull1 d (H : 'M[rat]_d) : pull 1%:M H = H.
Proof. by rewrite /pull trmx1 mul1mx mulmx1. Qed.

Lemma pull_mul d (A B H : 'M[rat]_d) : pull (B *m A) H = pull A (pull B H).
Proof. by rewrite /pull trmx_mul !mulmxA. Qed.

Lemma total_cat d (H1 H2 : seq 'M[rat]_d) : total (H1 ++ H2) = total H1 + total H2.
Proof. by rewrite /total big_cat. Qed.

Lemma total_pull d (A : 'M[rat]_d) Kl : total (pull_list A Kl) = A^T *m total Kl *m A.
Proof.
rewrite /total /pull_list big_map /pull.
by rewrite -mulmx_suml -mulmx_sumr.
Qed.

Lemma quad_sum d (Hl : seq 'M[rat]_d) z : quad (total Hl) z = \sum_(H <- Hl) quad H z.
Proof.
elim: Hl => [|H Hl IH]; first by rewrite quadE /total !big_nil mulmx0 mul0mx mxE.
by rewrite /total !big_cons -/(total Hl) -IH !quadE mulmxDr mulmxDl mxE.
Qed.

Lemma quadD d (H K : 'M[rat]_d) z : quad (H + K) z = quad H z + quad K z.
Proof. by rewrite !quadE mulmxDr mulmxDl mxE. Qed.
Lemma quadN d (H : 'M[rat]_d) z : quad (- H) z = - quad H z.
Proof. by rewrite !quadE mulmxN mulNmx mxE. Qed.
Lemma quadB d (H K : 'M[rat]_d) z : quad (H - K) z = quad H z - quad K z.
Proof. by rewrite quadD quadN. Qed.

(* Seeds identify symmetric forms (used by C2.4, C2.5) *)
Lemma seeds_ev d (i : 'I_d) : ev i \in Seeds d.
Proof. by rewrite mem_cat; apply/orP; left; apply: map_f; rewrite mem_enum. Qed.
Lemma seeds_pair d (i j : 'I_d) : (nat_of_ord i < nat_of_ord j)%N -> ev i + ev j \in Seeds d.
Proof.
move=> lt; rewrite mem_cat; apply/orP; right.
apply/allpairsPdep; exists i, j; split => //; first by rewrite mem_enum.
by rewrite mem_filter lt mem_enum.
Qed.
