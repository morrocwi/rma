(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check, milestone M01: RMA-C9 restricted scalar generator.
   Carrier d=2, all scalars in Q.  Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base.
Import ListNotations.
Open Scope Q_scope.

(* 2-by-2 matrices and 2-vectors given by their entries. *)
Definition m2 (a b c d0 : Q) : mat := fun i j =>
  match i, j with
  | O, O => a | O, S O => b | S O, O => c | S O, S O => d0 | _, _ => 0
  end.
Definition v2 (x y : Q) : vec := fun i =>
  match i with O => x | S O => y | _ => 0 end.

(* RMA-C9 declared realization (statement section 11). *)
Definition sa (k lam : Q) : Q := (2 - k) / (1 + lam).
Definition sb (lam : Q) : Q := - (1 - lam) / (1 + lam).
Definition sc (lam : Q) : Q := sb lam - 1.
Definition sA (k lam : Q) : mat := m2 (sa k lam) (sb lam) 1 0.
Definition sH (k lam : Q) : mat :=
  m2 (lam * sa k lam * sa k lam) (lam * sa k lam * sc lam)
     (lam * sa k lam * sc lam) (lam * sc lam * sc lam).
Definition sG (k : Q) : mat := m2 1 ((k - 2) / 2) ((k - 2) / 2) 1.
Definition su (k lam x y : Q) : Q := sa k lam * x + sb lam * y.
Definition srho (k lam x y : Q) : Q := lam * ((su k lam x y - y) * (su k lam x y - y)).
Definition sV (k lam : Q) : mat := m2 0 1 (1 / sb lam) (- sa k lam / sb lam).

(* scalar_step(k,lambda) = P(A,[H]). *)
Definition scalar_step (k lam : Q) : op := mkOp (sA k lam) [sH k lam].

(* Premises of RMA-C9: 0<k<4 and 0<=lambda<1. *)
Definition c9_domain (k lam : Q) : Prop := 0 < k /\ k < 4 /\ 0 <= lam /\ lam < 1.

Lemma c9_den : forall k lam, c9_domain k lam -> ~ (1 + lam == 0).
Proof.
  intros k lam [_ [_ [Hl _]]] H.
  assert (Hp : 0 < 1 + lam).
  { apply Qlt_le_trans with (1 + 0); [reflexivity|].
    apply Qplus_le_compat; [apply Qle_refl|exact Hl]. }
  rewrite H in Hp. apply (Qlt_irrefl 0 Hp).
Qed.

Lemma sq_nonneg : forall t : Q, 0 <= t * t.
Proof.
  intros t. destruct (Qlt_le_dec t 0) as [H|H].
  - setoid_replace (t * t) with ((- t) * (- t)) by ring.
    assert (H' : 0 <= - t).
    { apply Qlt_le_weak in H. apply Qopp_le_compat in H. exact H. }
    apply Qmult_le_0_compat; exact H'.
  - apply Qmult_le_0_compat; exact H.
Qed.

Ltac fin2 := intros i j Hi Hj;
  destruct i as [|[|i]]; [| |lia]; destruct j as [|[|j]]; [| |lia| | |lia].

Theorem rma_c9_1_scalar_residual : forall k lam x y,
  c9_domain k lam ->
  ~ (1 + lam == 0)
  /\ veq 2 (mv 2 (sA k lam) (v2 x y)) (v2 (su k lam x y) x)
  /\ (1 + lam) * (su k lam x y - x) == (1 - lam) * (x - y) - k * x.
Proof.
  intros k lam x y Hd. pose proof (c9_den k lam Hd) as Hn.
  split; [exact Hn|]. split.
  - intros i Hi. destruct i as [|[|i]]; [| |lia];
      unfold mv, sA, su, v2, m2; simpl; ring.
  - unfold su, sa, sb. field. exact Hn.
Qed.

Theorem rma_c9_2_scalar_unique : forall k lam x y v,
  c9_domain k lam ->
  (1 + lam) * (v - x) == (1 - lam) * (x - y) - k * x ->
  v == su k lam x y.
Proof.
  intros k lam x y v Hd Hv. pose proof (c9_den k lam Hd) as Hn.
  destruct (rma_c9_1_scalar_residual k lam x y Hd) as [_ [_ Hu]].
  assert (H0 : (1 + lam) * (v - su k lam x y) == 0).
  { setoid_replace ((1 + lam) * (v - su k lam x y))
      with ((1 + lam) * (v - x) - (1 + lam) * (su k lam x y - x)) by ring.
    rewrite Hv, Hu. ring. }
  apply Qmult_integral in H0. destruct H0 as [H0|H0]; [contradiction|].
  setoid_replace v with ((v - su k lam x y) + su k lam x y) by ring.
  rewrite H0. ring.
Qed.

Theorem rma_c9_3_quadratic_append : forall k lam x y,
  c9_domain k lam ->
  meq 2 2 (tr (sH k lam)) (sH k lam)
  /\ quad 2 (sH k lam) (v2 x y) == srho k lam x y
  /\ 0 <= srho k lam x y.
Proof.
  intros k lam x y Hd. split; [|split].
  - fin2; unfold tr, sH, m2; reflexivity.
  - unfold quad, sH, srho, su, sc, m2, v2. simpl. ring.
  - unfold srho. apply Qmult_le_0_compat.
    + destruct Hd as [_ [_ [Hl _]]]. exact Hl.
    + apply sq_nonneg.
Qed.

Theorem rma_c9_4_tape_balance : forall k lam x y,
  c9_domain k lam ->
  quad 2 (sG k) (v2 x y) == quad 2 (sG k) (v2 (su k lam x y) x) + srho k lam x y.
Proof.
  intros k lam x y Hd. pose proof (c9_den k lam Hd) as Hn.
  unfold quad, sG, srho, su, sa, sb, m2, v2. simpl. field. exact Hn.
Qed.

Theorem rma_c9_5_matrix_balance : forall k lam,
  c9_domain k lam ->
  meq 2 2 (sH k lam) (msub (sG k) (pull 2 (sA k lam) (sG k))).
Proof.
  intros k lam Hd. pose proof (c9_den k lam Hd) as Hn.
  fin2; unfold msub, pull, mmul, tr, sH, sG, sA, sc, sa, sb, m2; simpl; field; exact Hn.
Qed.

Theorem rma_c9_6_positive_metric : forall k lam x y,
  c9_domain k lam ->
  ~ veq 2 (v2 x y) vzero ->
  0 < quad 2 (sG k) (v2 x y)
  /\ quad 2 (sG k) (v2 x y)
     == (k / 4) * ((x + y) * (x + y)) + ((4 - k) / 4) * ((x - y) * (x - y)).
Proof.
  intros k lam x y Hd Hz.
  assert (Hcert : quad 2 (sG k) (v2 x y)
     == (k / 4) * ((x + y) * (x + y)) + ((4 - k) / 4) * ((x - y) * (x - y))).
  { unfold quad, sG, m2, v2. simpl. field. }
  split; [|exact Hcert].
  destruct Hd as [Hk0 [Hk4 _]].
  assert (Ha : 0 < k / 4).
  { apply Qlt_shift_div_l; [reflexivity|]. setoid_replace (0 * 4) with 0 by ring. exact Hk0. }
  assert (Hb : 0 < (4 - k) / 4).
  { apply Qlt_shift_div_l; [reflexivity|]. setoid_replace (0 * 4) with 0 by ring.
    apply Qlt_minus_iff in Hk4. setoid_replace (4 - k) with (4 + - k) by ring. exact Hk4. }
  set (p := (x + y) * (x + y)). set (s := (x - y) * (x - y)).
  assert (Hp : 0 <= p) by apply sq_nonneg.
  assert (Hs : 0 <= s) by apply sq_nonneg.
  assert (Hp' : 0 <= k / 4 * p) by (apply Qmult_le_0_compat; [apply Qlt_le_weak|]; assumption).
  assert (Hs' : 0 <= (4 - k) / 4 * s) by (apply Qmult_le_0_compat; [apply Qlt_le_weak|]; assumption).
  rewrite Hcert.
  destruct (Qlt_le_dec 0 (k / 4 * p + (4 - k) / 4 * s)) as [Hpos|Hle]; [exact Hpos|].
  exfalso. apply Hz.
  assert (Hp0 : k / 4 * p == 0).
  { apply Qle_antisym; [|exact Hp'].
    apply Qle_trans with (k / 4 * p + (4 - k) / 4 * s); [|exact Hle].
    setoid_replace (k / 4 * p) with (k / 4 * p + 0) at 1 by ring.
    apply Qplus_le_compat; [apply Qle_refl|exact Hs']. }
  assert (Hs0 : (4 - k) / 4 * s == 0).
  { apply Qle_antisym; [|exact Hs'].
    apply Qle_trans with (k / 4 * p + (4 - k) / 4 * s); [|exact Hle].
    setoid_replace ((4 - k) / 4 * s) with (0 + (4 - k) / 4 * s) at 1 by ring.
    apply Qplus_le_compat; [exact Hp'|apply Qle_refl]. }
  apply Qmult_integral in Hp0. destruct Hp0 as [Hp0|Hp0].
  { rewrite Hp0 in Ha. exfalso. apply (Qlt_irrefl 0 Ha). }
  apply Qmult_integral in Hs0. destruct Hs0 as [Hs0|Hs0].
  { rewrite Hs0 in Hb. exfalso. apply (Qlt_irrefl 0 Hb). }
  unfold p in Hp0. unfold s in Hs0.
  apply Qmult_integral in Hp0. apply Qmult_integral in Hs0.
  assert (Hxy : x + y == 0) by (destruct Hp0; assumption).
  assert (Hxy' : x - y == 0) by (destruct Hs0; assumption).
  intros i Hi. destruct i as [|[|i]]; [| |lia]; unfold v2, vzero.
  - setoid_replace x with (((x + y) + (x - y)) / 2) by field.
    rewrite Hxy, Hxy'. reflexivity.
  - setoid_replace y with (((x + y) - (x - y)) / 2) by field.
    rewrite Hxy, Hxy'. reflexivity.
Qed.

Theorem rma_c9_7_scalar_inverse : forall k lam,
  c9_domain k lam ->
  ~ (sb lam == 0)
  /\ meq 2 2 (mmul 2 (sA k lam) (sV k lam)) Iden
  /\ meq 2 2 (mmul 2 (sV k lam) (sA k lam)) Iden.
Proof.
  intros k lam Hd. pose proof (c9_den k lam Hd) as Hn.
  assert (Hb : ~ (sb lam == 0)).
  { unfold sb. intro H.
    destruct Hd as [_ [_ [_ Hl1]]].
    assert (H1 : 1 - lam == 0).
    { setoid_replace (1 - lam) with (- (- (1 - lam) / (1 + lam)) * (1 + lam)) by (field; exact Hn).
      rewrite H. ring. }
    apply Qlt_minus_iff in Hl1.
    setoid_replace (1 + - lam) with (1 - lam) in Hl1 by ring.
    rewrite H1 in Hl1. apply (Qlt_irrefl 0 Hl1). }
  split; [exact Hb|]. split.
  - fin2; unfold mmul, sA, sV, Iden, m2; simpl; field; exact Hb.
  - fin2; unfold mmul, sA, sV, Iden, m2; simpl; field; exact Hb.
Qed.
