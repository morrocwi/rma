(* SPDX-License-Identifier: MIT *)
(* RMA C7.6 on MathComp matrices over rat: the sharp three-query witness. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac RMA_MC_Base RMA_MC_C1_C4 RMA_MC_C5_C6
  RMA_MC_C9 RMA_MC_C7_C11 RMA_MC_C6L RMA_MC_C7R.
Import Order.Theory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* ---------- C7.6 ---------- *)
Definition Mn (M : 'M[rat]_3) (a b : nat) := M (inord a) (inord b).
Lemma MnE (M : 'M[rat]_3) (i j : 'I_3) : M i j = Mn M i j.
Proof. by rewrite /Mn !inord_val. Qed.

Lemma det3 (M : 'M[rat]_3) : \det M =
  Mn M 0 0 * (Mn M 1 1 * Mn M 2 2 - Mn M 1 2 * Mn M 2 1)
  - Mn M 0 1 * (Mn M 1 0 * Mn M 2 2 - Mn M 1 2 * Mn M 2 0)
  + Mn M 0 2 * (Mn M 1 0 * Mn M 2 1 - Mn M 1 1 * Mn M 2 0).
Proof.
rewrite (expand_det_row _ 0) !big_ord_recl big_ord0 /cofactor.
rewrite !(expand_det_row _ 0) !big_ord_recl !big_ord0 /cofactor !det_mx11 !mxE /=.
rewrite !MnE /= /bump /= ?expr0 ?expr1 ?expr2 ?addn0 ?add0n (_ : (1 + 1 = 2)%N) //.
rring.
Qed.

(* word [(k=2,lambda=1/4), (k=2,lambda=1/2), (k=1,lambda=1/2)] of C9 scalar steps *)
Definition word76 : seq (op 2) :=
  [:: scalar_step 2%:R (1 / 4%:R); scalar_step 2%:R (1 / 2%:R); scalar_step 1 (1 / 2%:R)].
Definition mx3 (r0 r1 r2 : seq rat) : 'M[rat]_3 :=
  \matrix_(i < 3, j < 3) nth 0 (nth [::] [:: r0; r1; r2] i) j.
Definition W76 : 'M[rat]_3 :=
  mx3 [:: 0; 0; 16%:R / 25%:R] [:: 8%:R / 9%:R; 0; 0]
      [:: 2%:R / 81%:R; - (8%:R / 45%:R); 8%:R / 25%:R].
Definition V76 : 'M[rat]_3 :=
  mx3 [:: 0; 9%:R / 8%:R; 0] [:: 45%:R / 16%:R; 5%:R / 32%:R; - (45%:R / 8%:R)]
      [:: 25%:R / 16%:R; 0; 0].

Lemma forms76 : forms (fold word76) =
  [:: sH 2%:R (1 / 4%:R); pull (sA 2%:R (1 / 4%:R)) (sH 2%:R (1 / 2%:R));
      pull (sA 2%:R (1 / 2%:R) *m sA 2%:R (1 / 4%:R)) (sH 1 (1 / 2%:R))].
Proof. by rewrite /word76 /fold /= /star /= /pull_list /= !mulmx1 pull1. Qed.

(* 1024 = 2^10 and 10125 = 3^4 * 5^3, so the exact rational check does not
   iterate 10125 unary additions. *)
Lemma n1024 : (1024%:R : rat) = 2%:R ^+ 10.
Proof. by rewrite -natrX. Qed.
Lemma n10125 : (10125%:R : rat) = 3%:R ^+ 4 * 5%:R ^+ 3.
Proof. by rewrite -!natrX -natrM. Qed.

Lemma W76_word : Wof (forms (fold word76)) = W76.
Proof.
apply/matrixP => a k; rewrite WofE rowH2 mxE.
move: (nat_of_ord a) (ltn_ord a) => i hi; rewrite forms76 in hi *.
case: i hi => [|[|[|//]]] _; case: (k3E k) => [->|[->|->]];
  rewrite /= /pull /sA /sH; do 3 rewrite ?tr2 ?mul2;
  by rewrite !mxE /= /sa /sb /sc; apply/eqP.
Qed.

Lemma W76_det_pow : \det W76 = - (2%:R ^+ 10 / (3%:R ^+ 4 * 5%:R ^+ 3)).
Proof. by rewrite det3 /Mn !mxE !inordK //=. Qed.

Lemma W76_det_nz : \det W76 != 0.
Proof. by rewrite W76_det_pow. Qed.

Lemma W76_V76 : W76 *m V76 = 1%:M.
Proof.
apply/matrixP => i j; rewrite !mxE !big_ord_recl big_ord0 !mxE.
by case: i j => [[|[|[|//]]] hi] [[|[|[|//]]] hj]; rewrite /= ?mxE /=; apply/eqP.
Qed.

Lemma V76_W76 : V76 *m W76 = 1%:M.
Proof.
apply/matrixP => i j; rewrite !mxE !big_ord_recl big_ord0 !mxE.
by case: i j => [[|[|[|//]]] hi] [[|[|[|//]]] hj]; rewrite /= ?mxE /=; apply/eqP.
Qed.

Lemma W76_min t (F : 'M[rat]_(3, t)) (E : 'M[rat]_(t, sdim 2)) : W76 = F *m E -> (3 <= t)%N.
Proof.
move=> eW; apply: (@mc_C6_4_aux 3 t F (E *m V76)).
by rewrite mulmxA -eW W76_V76.
Qed.

Lemma W76_rank : \rank W76 = 3.
Proof.
apply: (@minfac_rank 3 3 W76); last exact: W76_min.
by exists 1%:M, W76; rewrite mul1mx.
Qed.

Theorem mc_C7_6 :
  [/\ Wof (forms (fold word76)) = W76,
      \det W76 = - (1024%:R / 10125%:R) /\ \det W76 != 0,
      W76 *m V76 = 1%:M /\ V76 *m W76 = 1%:M,
      (forall t (F : 'M[rat]_(3, t)) (E : 'M[rat]_(t, sdim 2)), W76 = F *m E -> (3 <= t)%N) &
      \rank W76 = 3].
Proof.
have hD : \det W76 = - (1024%:R / 10125%:R) by rewrite n1024 n10125 W76_det_pow.
exact: (And5 W76_word (conj hD W76_det_nz) (conj W76_V76 V76_W76) W76_min W76_rank).
Qed.
