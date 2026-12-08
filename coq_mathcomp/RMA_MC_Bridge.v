(* SPDX-License-Identifier: MIT *)
(* Bridge: the hand-rolled matrix library over stdlib Q (RMA_M00_Base,
   RMA_M00_Rank) agrees with MathComp's 'M[rat]_(m,n). *)

From Stdlib Require Import QArith ZArith Lia.
From RMA Require Import RMA_M00_Base RMA_M00_Rank.
From mathcomp Require Import all_boot all_order all_algebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(* ------------------------------------------------------------------ *)
(* Z <-> int                                                           *)
(* ------------------------------------------------------------------ *)

Definition int_of_Z (z : Z) : int :=
  (Z.to_nat z)%:Z - (Z.to_nat (Z.opp z))%:Z.

Definition Z_of_int (i : int) : Z :=
  match i with
  | Posz n => Z.of_nat n
  | Negz n => Z.opp (Z.of_nat (S n))
  end.

Lemma nat_sub_int (a b c d : nat) :
  (a + d = c + b)%N -> (a%:Z - b%:Z = c%:Z - d%:Z).
Proof.
move=> H.
have H' : (a%:Z + d%:Z = c%:Z + b%:Z) by rewrite -!PoszD H.
have -> : a%:Z = c%:Z + b%:Z - d%:Z by rewrite -H' addrK.
by rewrite addrAC addrK.
Qed.

Lemma int_of_Z_add (z w : Z) : int_of_Z (Z.add z w) = int_of_Z z + int_of_Z w.
Proof.
rewrite /int_of_Z.
have H : Nat.add (Z.to_nat (Z.add z w)) (Nat.add (Z.to_nat (Z.opp z)) (Z.to_nat (Z.opp w)))
          = Nat.add (Nat.add (Z.to_nat z) (Z.to_nat w)) (Z.to_nat (Z.opp (Z.add z w))) by lia.
rewrite (nat_sub_int H) PoszD PoszD opprD.
by rewrite addrACA.
Qed.

Lemma int_of_Z_opp (z : Z) : int_of_Z (Z.opp z) = - int_of_Z z.
Proof.
by rewrite /int_of_Z Z.opp_involutive opprB.
Qed.

Lemma int_of_Z_of_nat n : int_of_Z (Z.of_nat n) = n%:Z.
Proof.
rewrite /int_of_Z Nat2Z.id.
have -> : Z.to_nat (- Z.of_nat n) = 0%N by case: n => [|n]; [done | lia].
by rewrite subr0.
Qed.

Lemma Z_sign (z : Z) : exists n, z = Z.of_nat n \/ z = Z.opp (Z.of_nat n).
Proof.
case: (Z_le_dec 0 z) => H.
- by exists (Z.to_nat z); left; lia.
- by exists (Z.to_nat (- z)); right; lia.
Qed.

Lemma int_of_Z_mul (z w : Z) : int_of_Z (Z.mul z w) = int_of_Z z * int_of_Z w.
Proof.
case: (Z_sign z) => n [->|->]; case: (Z_sign w) => m [->|->];
  rewrite ?Z.mul_opp_l ?Z.mul_opp_r ?Z.opp_involutive
          -?Nat2Z.inj_mul ?int_of_Z_opp ?int_of_Z_of_nat ?PoszM ?mulNr ?mulrN
          ?opprK //.
Qed.

Lemma int_of_Z_inj (z w : Z) : int_of_Z z = int_of_Z w -> z = w.
Proof.
move=> H.
have H0 : int_of_Z (Z.add z (Z.opp w)) = 0.
  by rewrite int_of_Z_add int_of_Z_opp H subrr.
move: H0; rewrite /int_of_Z => /subr0_eq/eqP.
rewrite eqz_nat => /eqP Hn.
lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Scalars Q <-> rat                                                   *)
(* ------------------------------------------------------------------ *)

Definition Q2rat (x : Q) : rat :=
  (int_of_Z (Qnum x))%:~R / (Pos.to_nat (Qden x))%:R.

Definition rat2Q (x : rat) : Q :=
  Qmake (Z_of_int (numq x)) (Pos.of_nat (absz (denq x))).

Lemma int_of_Z_of_int i : int_of_Z (Z_of_int i) = i.
Proof.
case: i => [n|n]; rewrite /Z_of_int.
- exact: int_of_Z_of_nat.
- by rewrite int_of_Z_opp int_of_Z_of_nat NegzE.
Qed.

Lemma Q2rat_rat2Q x : Q2rat (rat2Q x) = x.
Proof.
rewrite /Q2rat /rat2Q /= int_of_Z_of_int.
have hd : (0 < absz (denq x))%N by rewrite absz_gt0; exact: lt0r_neq0 (denq_gt0 x).
rewrite Nat2Pos.id; last by move=> h; move: hd; rewrite h.
have e : ((absz (denq x))%:R : rat) = (denq x)%:~R
  by rewrite -{2}(gez0_abs (denq_ge0 x)) pmulrn.
rewrite e.
exact: divq_num_den.
Qed.

Lemma int_of_Z_pos (p : positive) : int_of_Z (Z.pos p) = (Pos.to_nat p)%:Z.
Proof.
by rewrite -positive_nat_Z int_of_Z_of_nat.
Qed.

Lemma Qden_neq0 (x : Q) : ((Pos.to_nat (Qden x))%:R : rat) != 0.
Proof.
rewrite pnatr_eq0.
rewrite -lt0n; apply/ltP.
exact: Pos2Nat.is_pos.
Qed.

Lemma Q2rat_add (x y : Q) : Q2rat (Qplus x y) = Q2rat x + Q2rat y.
Proof.
rewrite /Q2rat /Qplus /=.
rewrite addf_div ?Qden_neq0 //.
rewrite int_of_Z_add !int_of_Z_mul !int_of_Z_pos Pos2Nat.inj_mul.
by rewrite rmorphD !rmorphM /= !pmulrn.
Qed.

Lemma Q2rat_mul (x y : Q) : Q2rat (Qmult x y) = Q2rat x * Q2rat y.
Proof.
rewrite /Q2rat /Qmult /= mulf_div.
by rewrite int_of_Z_mul Pos2Nat.inj_mul rmorphM /= natrM.
Qed.

Lemma Q2rat_opp (x : Q) : Q2rat (Qopp x) = - Q2rat x.
Proof.
rewrite /Q2rat /Qopp /= int_of_Z_opp.
by rewrite -mulNr mulrNz.
Qed.

Lemma Q2rat_0 : Q2rat (Qmake Z0 xH) = 0.
Proof. by rewrite /Q2rat /= mul0r. Qed.

Lemma Q2rat_1 : Q2rat (Qmake (Zpos xH) xH) = 1.
Proof. by rewrite /Q2rat /= divr1. Qed.

Lemma Q2rat_eq (x y : Q) : Qeq x y <-> Q2rat x = Q2rat y.
Proof.
rewrite /Q2rat /Qeq; split => H.
- apply/eqP; rewrite eqr_div ?Qden_neq0 //.
  have := f_equal int_of_Z H.
  rewrite !int_of_Z_mul !int_of_Z_pos => H'.
  have E := congr1 (fun i : int => (i%:~R : rat)) H'.
  rewrite !rmorphM /= -!pmulrn in E.
  by rewrite E eqxx.
- have /eqP := H; rewrite eqr_div ?Qden_neq0 // => /eqP H'.
  apply: int_of_Z_inj.
  rewrite !int_of_Z_mul !int_of_Z_pos.
  apply: (@intr_inj rat).
  by rewrite !intrM -!pmulrn.
Qed.

(* ------------------------------------------------------------------ *)
(* Matrices                                                            *)
(* ------------------------------------------------------------------ *)

Definition toM (r c : nat) (A : mat) : 'M[rat]_(r, c) :=
  \matrix_(i, j) Q2rat (A i j).

Definition toV (n : nat) (z : vec) : 'cV[rat]_n :=
  \col_i Q2rat (z i).

Definition fromM (r c : nat) (A : 'M[rat]_(r, c)) : mat :=
  fun i j =>
    match insub i : option 'I_r, insub j : option 'I_c with
    | Some a, Some b => rat2Q (A a b)
    | _, _ => Qmake Z0 xH
    end.

Lemma toM_fromM r c (A : 'M[rat]_(r, c)) : toM r c (fromM A) = A.
Proof.
apply/matrixP => i j; rewrite !mxE /fromM.
rewrite (insubT (fun k : nat => (k < r)%N) (ltn_ord i)).
rewrite (insubT (fun k : nat => (k < c)%N) (ltn_ord j)).
rewrite /= Q2rat_rat2Q.
by congr (A _ _); apply: val_inj.
Qed.

(* ------------------------------------------------------------------ *)
(* Commutation theorems                                                *)
(* ------------------------------------------------------------------ *)

Theorem bridge_sum (n : nat) (f : nat -> Q) :
  Q2rat (RMA_M00_Base.sum n f) = \sum_(i < n) Q2rat (f i).
Proof.
elim: n => [|n IH].
- by rewrite big_ord0 /= Q2rat_0.
- by rewrite big_ord_recr /= -IH Q2rat_add.
Qed.

Theorem bridge_mmul r c s (A B : mat) :
  toM r s (mmul c A B) = toM r c A *m toM c s B.
Proof.
apply/matrixP => i j; rewrite !mxE /mmul bridge_sum.
by apply: eq_bigr => k _; rewrite !mxE Q2rat_mul.
Qed.

Theorem bridge_mv r c (A : mat) (z : vec) :
  toV r (mv c A z) = toM r c A *m toV c z.
Proof.
apply/matrixP => i j; rewrite !mxE /mv bridge_sum.
by apply: eq_bigr => k _; rewrite !mxE Q2rat_mul.
Qed.

Theorem bridge_iden d : toM d d Iden = 1%:M.
Proof.
apply/matrixP => i j; rewrite !mxE /Iden.
case: (Nat.eqb_spec i j) => [E|E].
- have -> : i == j by apply/eqP/val_inj.
  by rewrite Q2rat_1.
- have -> : (i == j) = false by apply/negbTE/eqP => Hij; apply: E; rewrite Hij.
  by rewrite Q2rat_0.
Qed.

Theorem bridge_zero r c : toM r c Ozero = 0.
Proof.
by apply/matrixP => i j; rewrite !mxE /Ozero Q2rat_0.
Qed.

Theorem bridge_madd r c (A B : mat) :
  toM r c (madd A B) = toM r c A + toM r c B.
Proof.
by apply/matrixP => i j; rewrite !mxE /madd Q2rat_add.
Qed.

Theorem bridge_mscale r c (a : Q) (A : mat) :
  toM r c (mscale a A) = Q2rat a *: toM r c A.
Proof.
by apply/matrixP => i j; rewrite !mxE /mscale Q2rat_mul.
Qed.

Theorem bridge_tr r c (A : mat) :
  toM c r (RMA_M00_Base.tr A) = (toM r c A)^T.
Proof.
by apply/matrixP => i j; rewrite !mxE /RMA_M00_Base.tr.
Qed.

Theorem bridge_meq r c (A B : mat) :
  meq r c A B <-> toM r c A = toM r c B.
Proof.
split => H.
- apply/matrixP => i j; rewrite !mxE.
  by apply (proj1 (Q2rat_eq _ _)); exact: H _ _ (elimT ltP (ltn_ord i)) (elimT ltP (ltn_ord j)).
- move=> i j Hi Hj.
  have := congr1 (fun M : 'M[rat]_(r, c) => M (Ordinal (introT ltP Hi)) (Ordinal (introT ltP Hj))) H.
  rewrite /= !mxE => E.
  exact: (proj2 (Q2rat_eq _ _) E).
Qed.

Theorem bridge_quad d (H : mat) (z : vec) :
  Q2rat (quad d H z) = ((toV d z)^T *m toM d d H *m toV d z) 0 0.
Proof.
rewrite /quad bridge_sum mxE.
under eq_bigr => i _ do rewrite bridge_sum.
under [RHS]eq_bigr => k _ do rewrite mxE.
under [RHS]eq_bigr => k _ do rewrite mxE big_distrl /=.
rewrite exchange_big /=.
apply: eq_bigr => i _; apply: eq_bigr => j _.
by rewrite !mxE !Q2rat_mul.
Qed.

(* ------------------------------------------------------------------ *)
(* Rank                                                                *)
(* ------------------------------------------------------------------ *)

Lemma factors_rank_le m s t (W : mat) :
  factors_through m s t W -> (\rank (toM m s W) <= t)%N.
Proof.
move=> [E [F HW]].
move/bridge_meq: HW => HW.
rewrite HW bridge_mmul.
exact: leq_trans (mxrankM_maxl _ _) (rank_leq_col _).
Qed.

Lemma factors_through_rank m s (W : mat) :
  factors_through m s (\rank (toM m s W)) W.
Proof.
set M := toM m s W.
exists (fromM (row_base M)), (fromM (col_base M)).
apply/bridge_meq.
rewrite bridge_mmul !toM_fromM.
by rewrite mulmx_base.
Qed.

Theorem bridge_rank m s (W : mat) r :
  rank_is m s W r <-> \rank (toM m s W) = r.
Proof.
split.
- move=> [Hf Hmin].
  have H1 := @factors_rank_le m s r W Hf.
  have H2 := Hmin _ (@factors_through_rank m s W).
  apply/eqP; rewrite eqn_leq H1 /=; exact/leP.
- move=> <-.
  split; first exact: (@factors_through_rank m s W).
  move=> t Ht; apply/leP; exact: (@factors_rank_le m s t W Ht).
Qed.
