(* SPDX-License-Identifier: MIT *)
(* RMA C9 (restricted scalar generator) on MathComp 2x2 matrices over rat. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac RMA_MC_Base RMA_MC_C1_C4.
Import Order.Theory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Definition v2 (x y : rat) : 'cV[rat]_2 := \col_(i < 2) nth 0 [:: x; y] i.

Lemma ord2 (i : 'I_2) : i = 0 \/ i = 1.
Proof. by case: i => [[|[|//]] h]; [left|right]; apply: val_inj. Qed.

Lemma eq_mx2 (M : 'M[rat]_2) a b c e :
  M 0 0 = a -> M 0 1 = b -> M 1 0 = c -> M 1 1 = e -> M = mx2 a b c e.
Proof.
move=> h1 h2 h3 h4; apply/matrixP => i j; rewrite mxE.
by case: (ord2 i) => ->; case: (ord2 j) => ->.
Qed.

Lemma eq_v2 (v : 'cV[rat]_2) x y : v 0 0 = x -> v 1 0 = y -> v = v2 x y.
Proof.
move=> h1 h2; apply/matrixP => i j; rewrite mxE (ord1 j).
by case: (ord2 i) => ->.
Qed.

Lemma mul2 a b c e a' b' c' e' :
  mx2 a b c e *m mx2 a' b' c' e' =
  mx2 (a * a' + b * c') (a * b' + b * e') (c * a' + e * c') (c * b' + e * e').
Proof. by apply: eq_mx2; rewrite mxE big2 !mxE. Qed.

Lemma mulv2 a b c e x y : mx2 a b c e *m v2 x y = v2 (a * x + b * y) (c * x + e * y).
Proof. by apply: eq_v2; rewrite mxE big2 !mxE. Qed.

Lemma tr2 a b c e : (mx2 a b c e)^T = mx2 a c b e.
Proof. by apply: eq_mx2; rewrite !mxE. Qed.

Lemma quad2 a b c e x y :
  quad (mx2 a b c e) (v2 x y) = x * a * x + x * b * y + (y * c * x + y * e * y).
Proof. by rewrite /quad big2 !big2 !mxE. Qed.

Lemma one2 : (1%:M : 'M[rat]_2) = mx2 1 0 0 1.
Proof. by apply: eq_mx2; rewrite mxE. Qed.

(* C9 carrier: x,y,k,lambda in Q with 0<k<4, 0<=lambda<1. *)
Definition C9dom (k l : rat) := 0 < k /\ k < 4%:R /\ 0 <= l /\ l < 1.

Definition sa (k l : rat) := (2%:R - k) / (1 + l).
Definition sb (l : rat) := - (1 - l) / (1 + l).
Definition sc (l : rat) := sb l - 1.
Definition sA (k l : rat) := mx2 (sa k l) (sb l) 1 0.
Definition sH (k l : rat) :=
  mx2 (l * sa k l * sa k l) (l * sa k l * sc l) (l * sa k l * sc l) (l * sc l * sc l).
Definition sG (k : rat) := mx2 1 ((k - 2%:R) / 2%:R) ((k - 2%:R) / 2%:R) 1.
Definition su (k l x y : rat) := sa k l * x + sb l * y.
Definition srho (k l x y : rat) := l * (su k l x y - y) ^+ 2.

Definition scalar_step (k l : rat) : op 2 := P (sA k l) [:: sH k l].

Lemma onepl_neq0 (l : rat) : 0 <= l -> 1 + l != 0.
Proof. by move=> h; rewrite lt0r_neq0 // (lt_le_trans ltr01) // lerDl. Qed.

Lemma neq0_neg (x : rat) : x != 0 -> ~ x = 0. Proof. by move/eqP. Qed.

Theorem mc_C9_1 k l x y : C9dom k l ->
  [/\ 1 + l != 0, sA k l *m v2 x y = v2 (su k l x y) x &
      (1 + l) * (su k l x y - x) = (1 - l) * (x - y) - k * x].
Proof.
move=> [_ [_ [l0 _]]]; have nz := onepl_neq0 l0; split=> //.
  by rewrite /sA mulv2 mul1r mul0r addr0 /su.
rewrite /su /sa /sb; rfield; exact: neq0_neg.
Qed.

Ltac side := repeat split; apply: neq0_neg; assumption.
Lemma two_neq0 : (1 + 1 : rat) != 0. Proof. by []. Qed.
Lemma four_neq0 : (1 + 1 + 1 + 1 : rat) != 0. Proof. by []. Qed.

Theorem mc_C9_2 k l x y v : C9dom k l ->
  (1 + l) * (v - x) = (1 - l) * (x - y) - k * x -> v = su k l x y.
Proof.
move=> D hv; have [nz _ hu] := mc_C9_1 x y D.
have e := mulfI nz (etrans hv (esym hu)).
by rewrite -(subrK x v) e subrK.
Qed.

Theorem mc_C9_3 k l x y : C9dom k l ->
  [/\ (sH k l)^T = sH k l, quad (sH k l) (v2 x y) = srho k l x y & 0 <= srho k l x y].
Proof.
move=> [_ [_ [l0 _]]]; split.
- by rewrite /sH tr2.
- by rewrite /sH quad2 /srho /su /sc; rring.
- by rewrite /srho mulr_ge0 // sqr_ge0.
Qed.

Theorem mc_C9_4 k l x y : C9dom k l ->
  quad (sG k) (v2 x y) = quad (sG k) (v2 (su k l x y) x) + srho k l x y.
Proof.
move=> [_ [_ [l0 _]]]; have nz := onepl_neq0 l0; have n2 := two_neq0.
rewrite /sG !quad2 /srho /su /sa /sb; rfield; side.
Qed.

Lemma sub2 a b c e a' b' c' e' :
  mx2 a b c e - mx2 a' b' c' e' = mx2 (a - a') (b - b') (c - c') (e - e').
Proof. by apply: eq_mx2; rewrite !mxE. Qed.

Theorem mc_C9_5 k l : C9dom k l -> sH k l = sG k - (sA k l)^T *m sG k *m sA k l.
Proof.
move=> [_ [_ [l0 _]]]; have nz := onepl_neq0 l0; have n2 := two_neq0.
rewrite /sH /sG /sA tr2 !mul2 sub2 /sc /sa /sb.
congr mx2; rfield; side.
Qed.

Theorem mc_C9_6 k l x y : C9dom k l -> v2 x y != 0 ->
  0 < quad (sG k) (v2 x y) /\
  quad (sG k) (v2 x y) = (k / 4%:R) * (x + y) ^+ 2 + ((4%:R - k) / 4%:R) * (x - y) ^+ 2.
Proof.
move=> [k0 [k4 _]] nz0; have n2 := two_neq0; have n4 := four_neq0.
have cert : quad (sG k) (v2 x y) =
    (k / 4%:R) * (x + y) ^+ 2 + ((4%:R - k) / 4%:R) * (x - y) ^+ 2.
  by rewrite /sG quad2; rfield; side.
split=> //; rewrite cert.
have ka : 0 < k / 4%:R by rewrite divr_gt0.
have kb : 0 < (4%:R - k) / 4%:R by rewrite divr_gt0 // subr_gt0.
have [hs|hs] : (x + y != 0) \/ (x - y != 0).
  case: (boolP (x + y == 0)) => [/eqP s0|]; last by left.
  case: (boolP (x - y == 0)) => [/eqP d0|]; last by right.
  exfalso; move/eqP: nz0; apply; apply/matrixP => i j; rewrite !mxE.
  have hx : x = 0.
    have : (1 + 1) * x = (x + y) + (x - y) by rring.
    rewrite s0 d0 addr0 => /eqP; rewrite mulf_eq0 (negbTE n2) /= => /eqP //.
  have hy : y = 0 by move/eqP: s0; rewrite hx add0r => /eqP.
  by case: (ord2 i) => ->; rewrite /= ?hx ?hy.
- have h : 0 < k / 4%:R * (x + y) ^+ 2 by rewrite mulr_gt0 // lt_def sqrf_eq0 hs sqr_ge0.
  by apply: (lt_le_trans h); rewrite lerDl mulr_ge0 // ?sqr_ge0 // ltW.
- have h : 0 < (4%:R - k) / 4%:R * (x - y) ^+ 2 by rewrite mulr_gt0 // lt_def sqrf_eq0 hs sqr_ge0.
  by rewrite addrC; apply: (lt_le_trans h); rewrite lerDl mulr_ge0 // ?sqr_ge0 // ltW.
Qed.

Definition sV k l := mx2 0 1 (1 / sb l) (- sa k l / sb l).

Theorem mc_C9_7 k l : C9dom k l ->
  sb l != 0 /\ sA k l *m sV k l = 1%:M /\ sV k l *m sA k l = 1%:M.
Proof.
move=> [_ [_ [l0 l1]]]; have nz := onepl_neq0 l0.
have n1 : 1 - l != 0 by rewrite subr_eq0 eq_sym lt_eqF.
have nb : sb l != 0 by rewrite /sb mulf_neq0 ?oppr_eq0 ?invr_eq0.
have nm : - (1 - l) != 0 by rewrite oppr_eq0.
have nb2 : - (1 - l) / (1 + l) != 0 by [].
split=> //; rewrite /sA /sV !mul2 one2; split; congr mx2; rewrite /sb /sa; rfield; side.
Qed.
