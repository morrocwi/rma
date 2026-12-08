(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check: finite rank machinery over Q.
   Main result: for U in Mat(r,t), V in Mat(t,r), U*V = I_r implies r <= t.
   Proof route: a homogeneous rational system with t equations and
   r > t unknowns has a nonzero rational solution (finite elimination
   by induction on the number of equations).
   Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base.
Open Scope Q_scope.

(* Finite decidable search for a nonzero entry. *)
Lemma exists_nonzero_dec : forall n (f : nat -> Q),
  {k | (k < n)%nat /\ ~ f k == 0} + {forall k, (k < n)%nat -> f k == 0}.
Proof.
  induction n as [|n IH]; intros f.
  - right. intros k Hk. lia.
  - destruct (IH f) as [[k [Hk Hf]]|Hall].
    + left. exists k. split; [lia|assumption].
    + destruct (Qeq_dec (f n) 0) as [H0|Hn].
      * right. intros k Hk. destruct (Nat.eq_dec k n) as [->|Hne]; [assumption|].
        apply Hall. lia.
      * left. exists n. split; [lia|assumption].
Defined.

Lemma Q1_neq_0 : ~ (1 == 0).
Proof. intro H. apply Q_apart_0_1. exact H. Qed.

(* t homogeneous equations in r > t unknowns have a nonzero solution. *)
Lemma kernel_nontrivial : forall t r (V : mat), (t < r)%nat ->
  exists x : vec, (exists b, (b < r)%nat /\ ~ x b == 0) /\
    forall a, (a < t)%nat -> sum r (fun b => V a b * x b) == 0.
Proof.
  induction t as [|t IH]; intros r V Hr.
  - exists (e 0). split.
    + exists 0%nat. split; [lia|]. unfold e. simpl. exact Q1_neq_0.
    + intros a Ha. lia.
  - destruct (exists_nonzero_dec r (V t)) as [[k [Hk Hak]]|Hall].
    + (* pivot column k in the last equation t *)
      set (a := V t).
      set (V' := fun a' b' => V a' (skip k b') - (V a' k / a k) * a (skip k b')).
      destruct (IH (Nat.pred r) V') as [y [[b0 [Hb0 Hy0]] Hy]]; [lia|].
      set (Sa := sum (Nat.pred r) (fun b' => a (skip k b') * y b')).
      set (x := fun b => if Nat.ltb b k then y b
                         else if Nat.eqb b k then - Sa / a k else y (Nat.pred b)).
      assert (Hxs : forall b', x (skip k b') = y b').
      { intros b'. unfold x, skip. destruct (Nat.ltb_spec b' k) as [Hlt|Hge].
        - destruct (Nat.ltb_spec b' k); [reflexivity|lia].
        - destruct (Nat.ltb_spec (S b') k); [lia|].
          destruct (Nat.eqb_spec (S b') k); [lia|]. reflexivity. }
      assert (Hxk : x k = - Sa / a k).
      { unfold x. rewrite Nat.ltb_irrefl, Nat.eqb_refl. reflexivity. }
      assert (Hsk : forall a', sum (Nat.pred r) (fun b => V a' (skip k b) * x (skip k b))
                               == sum (Nat.pred r) (fun b => V a' (skip k b) * y b)).
      { intros a'. apply sum_ext. intros b _. rewrite Hxs. reflexivity. }
      exists x. split.
      * exists (skip k b0). split.
        -- destruct r as [|r']; [lia|]. apply skip_lt; simpl in *; lia.
        -- rewrite Hxs. exact Hy0.
      * intros a' Ha'.
        rewrite (sum_skip r k (fun b => V a' b * x b) Hk).
        rewrite Hxk, (Hsk a').
        destruct (Nat.eq_dec a' t) as [->|Hne].
        -- fold a. fold Sa. field. exact Hak.
        -- assert (Ha'' : (a' < t)%nat) by lia.
           pose proof (Hy a' Ha'') as Hya.
           unfold V' in Hya.
           assert (Hexp : sum (Nat.pred r)
                     (fun b' => (V a' (skip k b') - V a' k / a k * a (skip k b')) * y b')
                   == sum (Nat.pred r) (fun b => V a' (skip k b) * y b)
                      - V a' k / a k * Sa).
           { unfold Sa. rewrite <- sum_scal_l. rewrite <- sum_minus.
             apply sum_ext. intros; ring. }
           rewrite Hexp in Hya.
           assert (Hs : sum (Nat.pred r) (fun b => V a' (skip k b) * y b)
                        == V a' k / a k * Sa).
           { rewrite <- (Qplus_0_l (V a' k / a k * Sa)). rewrite <- Hya. ring. }
           rewrite Hs. field. exact Hak.
    + (* the last equation is identically zero *)
      destruct (IH r V) as [x [Hx0 Hx]]; [lia|].
      exists x. split; [exact Hx0|].
      intros a Ha. destruct (Nat.eq_dec a t) as [->|Hne].
      * apply sum_zero. intros b Hb. rewrite (Hall b Hb). ring.
      * apply Hx. lia.
Qed.

(* Required auxiliary obligation of RMA-C6.4:
   U in Mat(r,t), V in Mat(t,r), U*V = I_r implies r <= t. *)
Theorem rank_bound : forall r t (U V : mat),
  meq r r (mmul t U V) Iden -> (r <= t)%nat.
Proof.
  intros r t U V H.
  destruct (Nat.le_gt_cases r t) as [Hle|Hlt]; [exact Hle|exfalso].
  destruct (kernel_nontrivial t r V Hlt) as [x [[b [Hb Hxb]] Hx]].
  assert (Hvx : veq t (mv r V x) vzero).
  { intros a Ha. unfold mv, vzero. apply Hx. exact Ha. }
  apply Hxb.
  rewrite <- (mv_I r x b Hb).
  rewrite <- (mv_m r r (mmul t U V) Iden H x x (reflexivity _) b Hb).
  rewrite (mv_mmul r t r U V x b Hb).
  rewrite (mv_m r t U U (reflexivity _) (mv r V x) vzero Hvx b Hb).
  apply (mv_vzero r t U b Hb).
Qed.

(* Rank of W in Mat(m,s) as the least dimension of a finite linear
   factorization W = F*E with E in Mat(t,s), F in Mat(m,t); this is the
   dimension of the row space of W. *)
Definition factors_through (m s t : nat) (W : mat) : Prop :=
  exists E F : mat, meq m s W (mmul t F E).

Definition rank_is (m s : nat) (W : mat) (r : nat) : Prop :=
  factors_through m s r W /\ (forall t, factors_through m s t W -> (r <= t)%nat).

(* Lower-bound certificate: R in Mat(r,m), J in Mat(s,r) with R*W*J = I_r. *)
Lemma rank_lower_cert : forall m s r (W R J : mat),
  meq r r (mmul s (mmul m R W) J) Iden ->
  forall t, factors_through m s t W -> (r <= t)%nat.
Proof.
  intros m s r W R J HI t [E [F HW]].
  apply (rank_bound r t (mmul m R F) (mmul s E J)).
  transitivity (mmul m R (mmul t F (mmul s E J))).
  { apply mmul_assoc. }
  transitivity (mmul m R (mmul s W J)).
  { apply (mmul_compat r m r); [reflexivity|].
    transitivity (mmul s (mmul t F E) J).
    - symmetry. apply mmul_assoc.
    - apply (mmul_compat m s r); [symmetry; exact HW|reflexivity]. }
  transitivity (mmul s (mmul m R W) J).
  { symmetry. apply mmul_assoc. }
  exact HI.
Qed.
