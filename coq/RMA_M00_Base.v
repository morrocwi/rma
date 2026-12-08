(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check, common carrier: definitions D01-D07 of
   docs/STATEMENTS.md, finite sums over Q, finite matrices over Q.
   Every scalar is an exact rational (Q).  No real numbers are used.
   Matrices are functions nat -> nat -> Q read only on their declared
   finite shape; equality is entrywise rational equality on that shape
   (D01).  Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Finite sums                                                         *)
(* ------------------------------------------------------------------ *)

(* sum n f = f 0 + ... + f (n-1); the empty sum is 0 (D02). *)
Fixpoint sum (n : nat) (f : nat -> Q) : Q :=
  match n with
  | O => 0
  | S n' => sum n' f + f n'
  end.

Lemma sum_ext : forall n f g,
  (forall i, (i < n)%nat -> f i == g i) -> sum n f == sum n g.
Proof.
  induction n as [|n IH]; intros f g H; simpl.
  - reflexivity.
  - rewrite (IH f g) by (intros i Hi; apply H; lia).
    rewrite (H n) by lia. reflexivity.
Qed.

Lemma sum_plus : forall n f g,
  sum n (fun i => f i + g i) == sum n f + sum n g.
Proof.
  induction n as [|n IH]; intros f g; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma sum_minus : forall n f g,
  sum n (fun i => f i - g i) == sum n f - sum n g.
Proof.
  induction n as [|n IH]; intros f g; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma sum_scal_l : forall n c f,
  sum n (fun i => c * f i) == c * sum n f.
Proof.
  induction n as [|n IH]; intros c f; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma sum_scal_r : forall n c f,
  sum n (fun i => f i * c) == sum n f * c.
Proof.
  induction n as [|n IH]; intros c f; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma sum_zero : forall n f,
  (forall i, (i < n)%nat -> f i == 0) -> sum n f == 0.
Proof.
  induction n as [|n IH]; intros f H; simpl.
  - reflexivity.
  - rewrite (IH f) by (intros i Hi; apply H; lia).
    rewrite (H n) by lia. ring.
Qed.

Lemma sum_swap : forall n m (f : nat -> nat -> Q),
  sum n (fun i => sum m (fun j => f i j))
  == sum m (fun j => sum n (fun i => f i j)).
Proof.
  induction n as [|n IH]; intros m f; simpl.
  - symmetry. apply sum_zero. intros; reflexivity.
  - rewrite IH.
    symmetry.
    exact (sum_plus m (fun j => sum n (fun i => f i j)) (fun j => f n j)).
Qed.

Lemma sum_single : forall n k f,
  (k < n)%nat ->
  (forall i, (i < n)%nat -> i <> k -> f i == 0) ->
  sum n f == f k.
Proof.
  induction n as [|n IH]; intros k f Hk H.
  - lia.
  - simpl. destruct (Nat.eq_dec k n) as [->|Hne].
    + rewrite (sum_zero n f) by (intros i Hi; apply H; lia). ring.
    + rewrite (IH k f) by (try lia; intros i Hi Hik; apply H; lia).
      rewrite (H n) by lia. ring.
Qed.

(* Removing one index k < n from a finite sum. *)
Definition skip (k b : nat) : nat := if Nat.ltb b k then b else S b.

Lemma skip_lt : forall k b n, (k < S n)%nat -> (b < n)%nat -> (skip k b < S n)%nat.
Proof.
  intros k b n Hk Hb. unfold skip. destruct (Nat.ltb_spec b k); lia.
Qed.

Lemma skip_neq : forall k b, skip k b <> k.
Proof.
  intros k b. unfold skip. destruct (Nat.ltb_spec b k); lia.
Qed.

Lemma sum_skip : forall n k f,
  (k < n)%nat ->
  sum n f == f k + sum (Nat.pred n) (fun b => f (skip k b)).
Proof.
  induction n as [|n IH]; intros k f Hk.
  - lia.
  - simpl Nat.pred. destruct (Nat.eq_dec k n) as [->|Hne].
    + simpl.
      rewrite (sum_ext n (fun b => f (skip n b)) f).
      * ring.
      * intros b Hb. unfold skip.
        destruct (Nat.ltb_spec b n); [reflexivity|lia].
    + assert (Hkn : (k < n)%nat) by lia.
      destruct n as [|n']; [lia|].
      change (sum (S (S n')) f) with (sum (S n') f + f (S n')).
      rewrite (IH k f Hkn). simpl Nat.pred.
      change (sum (S n') (fun b => f (skip k b)))
        with (sum n' (fun b => f (skip k b)) + f (skip k n')).
      replace (skip k n') with (S n')
        by (unfold skip; destruct (Nat.ltb_spec n' k); lia).
      ring.
Qed.

(* ------------------------------------------------------------------ *)
(* D01, D02: finite vectors and matrices over Q                         *)
(* ------------------------------------------------------------------ *)

Definition vec := nat -> Q.
Definition mat := nat -> nat -> Q.

(* Entrywise rational equality on a declared finite shape (D01). *)
Definition veq (n : nat) (u v : vec) : Prop :=
  forall i, (i < n)%nat -> u i == v i.
Definition meq (r c : nat) (A B : mat) : Prop :=
  forall i j, (i < r)%nat -> (j < c)%nat -> A i j == B i j.

Definition mmul (c : nat) (A B : mat) : mat :=
  fun i j => sum c (fun k => A i k * B k j).
Definition mv (c : nat) (A : mat) (z : vec) : vec :=
  fun i => sum c (fun j => A i j * z j).
Definition tr (A : mat) : mat := fun i j => A j i.
Definition Iden : mat := fun i j => if Nat.eqb i j then 1 else 0.
Definition Ozero : mat := fun _ _ => 0.
Definition madd (A B : mat) : mat := fun i j => A i j + B i j.
Definition msub (A B : mat) : mat := fun i j => A i j - B i j.
Definition mscale (a : Q) (A : mat) : mat := fun i j => a * A i j.
Definition vzero : vec := fun _ => 0.
Definition vadd (u v : vec) : vec := fun i => u i + v i.
Definition vsub (u v : vec) : vec := fun i => u i - v i.
Definition dot (n : nat) (u v : vec) : Q := sum n (fun i => u i * v i).
Definition e (i : nat) : vec := fun j => if Nat.eqb i j then 1 else 0.
(* Column j of a matrix, as a vector. *)
Definition col (A : mat) (j : nat) : vec := fun i => A i j.

(* pull(A,H) = A^T*H*A (D02). *)
Definition pull (d : nat) (A H : mat) : mat := mmul d (mmul d (tr A) H) A.
(* Sym(d): H^T = H on the d-by-d shape (D01). *)
Definition sym (d : nat) (H : mat) : Prop := meq d d (tr H) H.
(* quad(H,z) = SUM_i SUM_j z[i]*H[i,j]*z[j] (D03). *)
Definition quad (d : nat) (H : mat) (z : vec) : Q :=
  sum d (fun i => sum d (fun j => z i * H i j * z j)).

Global Instance veq_equiv n : Equivalence (veq n).
Proof.
  split.
  - intros u i Hi. reflexivity.
  - intros u v H i Hi. symmetry. apply H; exact Hi.
  - intros u v w H1 H2 i Hi. rewrite (H1 i Hi). apply H2; exact Hi.
Qed.

Global Instance meq_equiv r c : Equivalence (meq r c).
Proof.
  split.
  - intros A i j Hi Hj. reflexivity.
  - intros A B H i j Hi Hj. symmetry. apply H; assumption.
  - intros A B C H1 H2 i j Hi Hj. rewrite (H1 i j Hi Hj). apply H2; assumption.
Qed.

Global Instance mmul_m r c s : Proper (meq r c ==> meq c s ==> meq r s) (mmul c).
Proof.
  intros A A' HA B B' HB i j Hi Hj. unfold mmul.
  apply sum_ext. intros k Hk. rewrite (HA i k Hi Hk), (HB k j Hk Hj). reflexivity.
Qed.

Global Instance mv_m r c : Proper (meq r c ==> veq c ==> veq r) (mv c).
Proof.
  intros A A' HA u u' Hu i Hi. unfold mv.
  apply sum_ext. intros k Hk. rewrite (HA i k Hi Hk), (Hu k Hk). reflexivity.
Qed.

Global Instance tr_m r c : Proper (meq r c ==> meq c r) tr.
Proof. intros A A' HA i j Hi Hj. unfold tr. apply HA; assumption. Qed.

Global Instance madd_m r c : Proper (meq r c ==> meq r c ==> meq r c) madd.
Proof.
  intros A A' HA B B' HB i j Hi Hj. unfold madd.
  rewrite (HA i j Hi Hj), (HB i j Hi Hj). reflexivity.
Qed.

Global Instance msub_m r c : Proper (meq r c ==> meq r c ==> meq r c) msub.
Proof.
  intros A A' HA B B' HB i j Hi Hj. unfold msub.
  rewrite (HA i j Hi Hj), (HB i j Hi Hj). reflexivity.
Qed.

Global Instance mscale_m r c : Proper (Qeq ==> meq r c ==> meq r c) mscale.
Proof.
  intros a a' Ha A A' HA i j Hi Hj. unfold mscale.
  rewrite Ha, (HA i j Hi Hj). reflexivity.
Qed.

Global Instance vadd_m n : Proper (veq n ==> veq n ==> veq n) vadd.
Proof.
  intros u u' Hu v v' Hv i Hi. unfold vadd. rewrite (Hu i Hi), (Hv i Hi). reflexivity.
Qed.

Global Instance vsub_m n : Proper (veq n ==> veq n ==> veq n) vsub.
Proof.
  intros u u' Hu v v' Hv i Hi. unfold vsub. rewrite (Hu i Hi), (Hv i Hi). reflexivity.
Qed.

Global Instance dot_m n : Proper (veq n ==> veq n ==> Qeq) (dot n).
Proof.
  intros u u' Hu v v' Hv. unfold dot. apply sum_ext.
  intros i Hi. rewrite (Hu i Hi), (Hv i Hi). reflexivity.
Qed.

Global Instance quad_m d : Proper (meq d d ==> veq d ==> Qeq) (quad d).
Proof.
  intros H H' HH z z' Hz. unfold quad. apply sum_ext. intros i Hi.
  apply sum_ext. intros j Hj.
  rewrite (HH i j Hi Hj), (Hz i Hi), (Hz j Hj). reflexivity.
Qed.

Global Instance pull_m d : Proper (meq d d ==> meq d d ==> meq d d) (pull d).
Proof.
  intros A A' HA H H' HH. unfold pull. rewrite HA, HH. reflexivity.
Qed.

Lemma mmul_compat : forall r c s A A' B B',
  meq r c A A' -> meq c s B B' -> meq r s (mmul c A B) (mmul c A' B').
Proof. intros r c s A A' B B' HA HB. exact (mmul_m r c s A A' HA B B' HB). Qed.

Lemma mv_compat : forall r c A A' u u',
  meq r c A A' -> veq c u u' -> veq r (mv c A u) (mv c A' u').
Proof. intros r c A A' u u' HA Hu. exact (mv_m r c A A' HA u u' Hu). Qed.

Lemma pull_compat : forall d A A' H H',
  meq d d A A' -> meq d d H H' -> meq d d (pull d A H) (pull d A' H').
Proof. intros d A A' H H' HA HH. exact (pull_m d A A' HA H H' HH). Qed.

(* ------------------------------------------------------------------ *)
(* Algebraic identities                                                *)
(* ------------------------------------------------------------------ *)

Lemma mmul_assoc_pt : forall c1 c2 (A B C : mat) i j,
  mmul c2 (mmul c1 A B) C i j == mmul c1 A (mmul c2 B C) i j.
Proof.
  intros c1 c2 A B C i j. unfold mmul.
  transitivity (sum c2 (fun k => sum c1 (fun l => A i l * B l k * C k j))).
  { apply sum_ext. intros k _. rewrite <- sum_scal_r. reflexivity. }
  rewrite sum_swap. apply sum_ext. intros l _.
  rewrite <- sum_scal_l. apply sum_ext. intros k _. ring.
Qed.

Lemma mmul_assoc : forall r s c1 c2 (A B C : mat),
  meq r s (mmul c2 (mmul c1 A B) C) (mmul c1 A (mmul c2 B C)).
Proof. intros. intros i j _ _. apply mmul_assoc_pt. Qed.

Lemma mv_mmul_pt : forall c1 c2 (A B : mat) (z : vec) i,
  mv c2 (mmul c1 A B) z i == mv c1 A (mv c2 B z) i.
Proof.
  intros c1 c2 A B z i. unfold mv, mmul.
  transitivity (sum c2 (fun k => sum c1 (fun l => A i l * B l k * z k))).
  { apply sum_ext. intros k _. rewrite <- sum_scal_r. reflexivity. }
  rewrite sum_swap. apply sum_ext. intros l _.
  rewrite <- sum_scal_l. apply sum_ext. intros k _. ring.
Qed.

Lemma mv_mmul : forall r c1 c2 (A B : mat) (z : vec),
  veq r (mv c2 (mmul c1 A B) z) (mv c1 A (mv c2 B z)).
Proof. intros. intros i _. apply mv_mmul_pt. Qed.

Lemma tr_mmul : forall r s c (A B : mat),
  meq s r (tr (mmul c A B)) (mmul c (tr B) (tr A)).
Proof.
  intros. intros i j _ _. unfold tr, mmul. apply sum_ext. intros; ring.
Qed.

Lemma tr_tr : forall r c (A : mat), meq r c (tr (tr A)) A.
Proof. intros. intros i j _ _. reflexivity. Qed.

Lemma tr_Iden : forall n, meq n n (tr Iden) Iden.
Proof.
  intros n i j _ _. unfold tr, Iden. rewrite Nat.eqb_sym. reflexivity.
Qed.

Lemma mmul_I_l : forall r c (A : mat), meq r c (mmul r Iden A) A.
Proof.
  intros r c A i j Hi Hj. unfold mmul.
  rewrite (sum_single r i (fun k => Iden i k * A k j) Hi).
  - unfold Iden. rewrite Nat.eqb_refl. ring.
  - intros k Hk Hki. unfold Iden.
    destruct (Nat.eqb_spec i k); [lia|]. ring.
Qed.

Lemma mmul_I_r : forall r c (A : mat), meq r c (mmul c A Iden) A.
Proof.
  intros r c A i j Hi Hj. unfold mmul.
  rewrite (sum_single c j (fun k => A i k * Iden k j) Hj).
  - unfold Iden. rewrite Nat.eqb_refl. ring.
  - intros k Hk Hkj. unfold Iden.
    destruct (Nat.eqb_spec k j); [lia|]. ring.
Qed.

Lemma mv_I : forall n (z : vec), veq n (mv n Iden z) z.
Proof.
  intros n z i Hi. unfold mv.
  rewrite (sum_single n i (fun k => Iden i k * z k) Hi).
  - unfold Iden. rewrite Nat.eqb_refl. ring.
  - intros k Hk Hki. unfold Iden.
    destruct (Nat.eqb_spec i k); [lia|]. ring.
Qed.

Lemma mv_e : forall r c (A : mat) j, (j < c)%nat ->
  veq r (mv c A (e j)) (col A j).
Proof.
  intros r c A j Hj i Hi. unfold mv, col.
  rewrite (sum_single c j (fun k => A i k * e j k) Hj).
  - unfold e. rewrite Nat.eqb_refl. ring.
  - intros k Hk Hkj. unfold e.
    destruct (Nat.eqb_spec j k); [lia|]. ring.
Qed.

Lemma mmul_madd_l : forall r s c (A B C : mat),
  meq r s (mmul c (madd A B) C) (madd (mmul c A C) (mmul c B C)).
Proof.
  intros. intros i j _ _. unfold mmul, madd. rewrite <- sum_plus.
  apply sum_ext; intros; ring.
Qed.

Lemma mmul_madd_r : forall r s c (A B C : mat),
  meq r s (mmul c A (madd B C)) (madd (mmul c A B) (mmul c A C)).
Proof.
  intros. intros i j _ _. unfold mmul, madd. rewrite <- sum_plus.
  apply sum_ext; intros; ring.
Qed.

Lemma mmul_msub_l : forall r s c (A B C : mat),
  meq r s (mmul c (msub A B) C) (msub (mmul c A C) (mmul c B C)).
Proof.
  intros. intros i j _ _. unfold mmul, msub. rewrite <- sum_minus.
  apply sum_ext; intros; ring.
Qed.

Lemma mmul_msub_r : forall r s c (A B C : mat),
  meq r s (mmul c A (msub B C)) (msub (mmul c A B) (mmul c A C)).
Proof.
  intros. intros i j _ _. unfold mmul, msub. rewrite <- sum_minus.
  apply sum_ext; intros; ring.
Qed.

Lemma mmul_O_l : forall r s c (A : mat), meq r s (mmul c Ozero A) Ozero.
Proof.
  intros. intros i j _ _. unfold mmul, Ozero. apply sum_zero. intros; ring.
Qed.

Lemma mmul_O_r : forall r s c (A : mat), meq r s (mmul c A Ozero) Ozero.
Proof.
  intros. intros i j _ _. unfold mmul, Ozero. apply sum_zero. intros; ring.
Qed.

Lemma tr_madd : forall r c (A B : mat), meq c r (tr (madd A B)) (madd (tr A) (tr B)).
Proof. intros. intros i j _ _. reflexivity. Qed.

Lemma tr_msub : forall r c (A B : mat), meq c r (tr (msub A B)) (msub (tr A) (tr B)).
Proof. intros. intros i j _ _. reflexivity. Qed.

Lemma mv_madd : forall r c (A B : mat) z,
  veq r (mv c (madd A B) z) (vadd (mv c A z) (mv c B z)).
Proof.
  intros. intros i _. unfold mv, madd, vadd. rewrite <- sum_plus.
  apply sum_ext; intros; ring.
Qed.

Lemma mv_vadd : forall r c (A : mat) u v,
  veq r (mv c A (vadd u v)) (vadd (mv c A u) (mv c A v)).
Proof.
  intros. intros i _. unfold mv, vadd. rewrite <- sum_plus.
  apply sum_ext; intros; ring.
Qed.

Lemma mv_vzero : forall r c (A : mat), veq r (mv c A vzero) vzero.
Proof.
  intros. intros i _. unfold mv, vzero. apply sum_zero. intros; ring.
Qed.

Lemma mv_msub : forall r c (A B : mat) z,
  veq r (mv c (msub A B) z) (vsub (mv c A z) (mv c B z)).
Proof.
  intros. intros i _. unfold mv, msub, vsub. rewrite <- sum_minus.
  apply sum_ext; intros; ring.
Qed.

Lemma mv_Ozero : forall r c z, veq r (mv c Ozero z) vzero.
Proof.
  intros. intros i _. unfold mv, Ozero, vzero. apply sum_zero. intros; ring.
Qed.

Lemma mv_col : forall r c (A B : mat) j, veq r (mv c A (col B j)) (col (mmul c A B) j).
Proof. intros. intros i _. reflexivity. Qed.

(* Quadratic form as a dot product. *)
Lemma quad_dot : forall d H z, quad d H z == dot d z (mv d H z).
Proof.
  intros d H z. unfold quad, dot, mv. apply sum_ext. intros i _.
  rewrite <- sum_scal_l. apply sum_ext. intros; ring.
Qed.

Lemma dot_mv_tr : forall r c (A : mat) (u v : vec),
  dot r u (mv c A v) == dot c (mv r (tr A) u) v.
Proof.
  intros r c A u v. unfold dot, mv, tr.
  transitivity (sum r (fun i => sum c (fun j => u i * A i j * v j))).
  { apply sum_ext. intros i _. rewrite <- sum_scal_l. apply sum_ext; intros; ring. }
  rewrite sum_swap. apply sum_ext. intros j _.
  rewrite <- sum_scal_r. apply sum_ext; intros; ring.
Qed.

(* quad(pull(A,H),z) = quad(H,A*z). *)
Lemma quad_pull : forall d A H z, quad d (pull d A H) z == quad d H (mv d A z).
Proof.
  intros d A H z. rewrite !quad_dot. unfold pull.
  rewrite (mv_mmul d d d (mmul d (tr A) H) A z).
  rewrite (mv_mmul d d d (tr A) H (mv d A z)).
  rewrite (dot_mv_tr d d (tr A) z (mv d H (mv d A z))).
  apply dot_m; [|reflexivity].
  intros i _. unfold mv, tr. reflexivity.
Qed.

(* Rectangular version: A in Mat(d,r), quad over r. *)
Lemma quad_pull_rect : forall d r A H z,
  quad r (pull d A H) z == quad d H (mv r A z).
Proof.
  intros d r A H z. rewrite !quad_dot. unfold pull.
  rewrite (dot_m r z z (reflexivity _) _ _ (mv_mmul r d r (mmul d (tr A) H) A z)).
  rewrite (dot_m r z z (reflexivity _) _ _ (mv_mmul r d d (tr A) H (mv r A z))).
  rewrite (dot_mv_tr r d (tr A) z (mv d H (mv r A z))).
  apply dot_m; [|reflexivity].
  intros i _. unfold mv, tr. reflexivity.
Qed.

Lemma quad_madd : forall d H K z, quad d (madd H K) z == quad d H z + quad d K z.
Proof.
  intros. unfold quad, madd. rewrite <- sum_plus. apply sum_ext. intros i _.
  rewrite <- sum_plus. apply sum_ext. intros; ring.
Qed.

Lemma quad_msub : forall d H K z, quad d (msub H K) z == quad d H z - quad d K z.
Proof.
  intros. unfold quad, msub. rewrite <- sum_minus. apply sum_ext. intros i _.
  rewrite <- sum_minus. apply sum_ext. intros; ring.
Qed.

Lemma quad_Ozero : forall d z, quad d Ozero z == 0.
Proof.
  intros. unfold quad, Ozero. apply sum_zero. intros i _. apply sum_zero. intros; ring.
Qed.

Lemma quad_vzero : forall d H, quad d H vzero == 0.
Proof.
  intros. unfold quad, vzero. apply sum_zero. intros i _. apply sum_zero. intros; ring.
Qed.

(* Bilinear expansion for a symmetric form. *)
Lemma quad_vadd_sym : forall d H u v, sym d H ->
  quad d H (vadd u v) == quad d H u + quad d H v + 2 * dot d u (mv d H v).
Proof.
  intros d H u v Hs.
  assert (Hc : dot d v (mv d H u) == dot d u (mv d H v)).
  { rewrite (dot_mv_tr d d H v u).
    transitivity (dot d u (mv d (tr H) v)).
    { unfold dot. apply sum_ext. intros; ring. }
    apply dot_m; [reflexivity|].
    intros i Hi. unfold mv. apply sum_ext. intros j Hj.
    rewrite (Hs i j Hi Hj). reflexivity. }
  rewrite !quad_dot.
  rewrite (mv_vadd d d H u v).
  unfold dot, vadd at 1. unfold vadd.
  transitivity (sum d (fun i => u i * mv d H u i) + sum d (fun i => v i * mv d H v i)
                + (sum d (fun i => u i * mv d H v i) + sum d (fun i => v i * mv d H u i))).
  { rewrite <- !sum_plus. apply sum_ext. intros; ring. }
  unfold dot in Hc. rewrite Hc. ring.
Qed.

Lemma quad_e : forall d H i, (i < d)%nat -> quad d H (e i) == H i i.
Proof.
  intros d H i Hi. rewrite quad_dot.
  unfold dot.
  rewrite (sum_single d i (fun k => e i k * mv d H (e i) k) Hi).
  - unfold e at 1. rewrite Nat.eqb_refl.
    rewrite (mv_e d d H i Hi i Hi). unfold col. ring.
  - intros k Hk Hki. unfold e at 1. destruct (Nat.eqb_spec i k); [lia|]. ring.
Qed.

Lemma dot_e : forall n u i, (i < n)%nat -> dot n (e i) u == u i.
Proof.
  intros n u i Hi. unfold dot.
  rewrite (sum_single n i (fun k => e i k * u k) Hi).
  - unfold e. rewrite Nat.eqb_refl. ring.
  - intros k Hk Hki. unfold e. destruct (Nat.eqb_spec i k); [lia|]. ring.
Qed.

Lemma pull_mmul : forall d A B H,
  meq d d (pull d (mmul d B A) H) (pull d A (pull d B H)).
Proof.
  intros d A B H. unfold pull.
  rewrite (tr_mmul d d d B A).
  rewrite <- !(mmul_assoc d d d d).
  reflexivity.
Qed.

Lemma pull_Iden : forall d H, meq d d (pull d Iden H) H.
Proof.
  intros d H. unfold pull. rewrite (tr_Iden d).
  rewrite (mmul_I_l d d H). apply mmul_I_r.
Qed.

Lemma pull_msub : forall d A H K,
  meq d d (pull d A (msub H K)) (msub (pull d A H) (pull d A K)).
Proof.
  intros. unfold pull. rewrite (mmul_msub_r d d d). apply mmul_msub_l.
Qed.

Lemma pull_madd : forall d A H K,
  meq d d (pull d A (madd H K)) (madd (pull d A H) (pull d A K)).
Proof.
  intros. unfold pull. rewrite (mmul_madd_r d d d). apply mmul_madd_l.
Qed.

Lemma pull_Ozero : forall d A, meq d d (pull d A Ozero) Ozero.
Proof.
  intros. unfold pull. rewrite (mmul_O_r d d d). apply mmul_O_l.
Qed.

Lemma sym_pull : forall d A H, sym d H -> sym d (pull d A H).
Proof.
  intros d A H Hs. unfold sym in *. unfold pull.
  rewrite (tr_mmul d d d). rewrite (tr_mmul d d d).
  rewrite (tr_tr d d A). rewrite Hs.
  symmetry. apply (mmul_assoc d d d d).
Qed.

(* ------------------------------------------------------------------ *)
(* Lists of rationals and of matrices                                  *)
(* ------------------------------------------------------------------ *)

Definition leq (l1 l2 : list Q) : Prop := Forall2 Qeq l1 l2.

Lemma leq_refl : forall l, leq l l.
Proof. induction l; constructor; [reflexivity|assumption]. Qed.

Lemma leq_app : forall a b c d, leq a b -> leq c d -> leq (a ++ c) (b ++ d).
Proof. intros. apply Forall2_app; assumption. Qed.

Lemma leq_sym : forall a b, leq a b -> leq b a.
Proof. induction 1; constructor; [symmetry|]; assumption. Qed.

Lemma leq_trans : forall a b c, leq a b -> leq b c -> leq a c.
Proof.
  intros a b c H1. revert c. induction H1; intros c H2; inversion H2; subst.
  - constructor.
  - constructor; [rewrite H; assumption| apply IHForall2; assumption].
Qed.

Definition mleq (d : nat) (l1 l2 : list mat) : Prop := Forall2 (meq d d) l1 l2.

Lemma mleq_refl : forall d l, mleq d l l.
Proof. intros d l; induction l; constructor; [reflexivity|assumption]. Qed.

Lemma mleq_app : forall d a b c e', mleq d a b -> mleq d c e' -> mleq d (a ++ c) (b ++ e').
Proof. intros. apply Forall2_app; assumption. Qed.

(* A vector of length m as an ordered list. *)
Definition vlist (m : nat) (v : vec) : list Q := map v (seq 0 m).

(* ------------------------------------------------------------------ *)
(* D03: ordered Tape and quadratic readout                             *)
(* ------------------------------------------------------------------ *)

Definition read (d : nat) (Hl : list mat) (z : vec) : list Q :=
  map (fun H => quad d H z) Hl.

Definition total (Hl : list mat) : mat := fold_right madd Ozero Hl.

Lemma total_app : forall d l1 l2,
  meq d d (total (l1 ++ l2)) (madd (total l1) (total l2)).
Proof.
  intros d l1 l2. induction l1 as [|H l1 IH]; simpl.
  - intros i j _ _. unfold madd, Ozero. ring.
  - rewrite IH. intros i j _ _. unfold madd. ring.
Qed.

Global Instance total_m d : Proper (mleq d ==> meq d d) total.
Proof.
  intros l1 l2 H. induction H; simpl.
  - reflexivity.
  - rewrite H, IHForall2. reflexivity.
Qed.

Lemma read_app : forall d l1 l2 z, read d (l1 ++ l2) z = read d l1 z ++ read d l2 z.
Proof. intros. unfold read. apply map_app. Qed.

Lemma read_m : forall d l1 l2 z z', mleq d l1 l2 -> veq d z z' -> leq (read d l1 z) (read d l2 z').
Proof.
  intros d l1 l2 z z' H Hz. induction H; simpl; constructor.
  - rewrite H, Hz. reflexivity.
  - exact IHForall2.
Qed.

Lemma read_length : forall d l z, length (read d l z) = length l.
Proof. intros. unfold read. apply length_map. Qed.

(* ------------------------------------------------------------------ *)
(* D04-D05: RMA operator, action, composition, fold                    *)
(* ------------------------------------------------------------------ *)

Record op := mkOp { opA : mat; opH : list mat }.

Definition run (d : nat) (p : op) (z : vec) (T : list Q) : vec * list Q :=
  (mv d (opA p) z, T ++ read d (opH p) z).

(* Equality of action results: endpoint entrywise and Tape entrywise. *)
Definition run_eq (d : nat) (x y : vec * list Q) : Prop :=
  veq d (fst x) (fst y) /\ leq (snd x) (snd y).

Definition pull_list (d : nat) (A : mat) (Kl : list mat) : list mat :=
  map (pull d A) Kl.

(* p star q: execute p first, then q (D05). *)
Definition star (d : nat) (p q : op) : op :=
  mkOp (mmul d (opA q) (opA p)) (opH p ++ pull_list d (opA p) (opH q)).

Definition unit : op := mkOp Iden [].

(* fold([]) = unit, fold(word ++ [p]) = fold(word) star p. *)
Definition fold (d : nat) (w : list op) : op := fold_left (star d) w unit.

Lemma fold_snoc : forall d w p, fold d (w ++ [p]) = star d (fold d w) p.
Proof. intros. unfold fold. rewrite fold_left_app. reflexivity. Qed.

Definition forms (p : op) : list mat := opH p.
Definition endpoint (p : op) : mat := opA p.
Definition aggregate (p : op) : mat := total (opH p).

(* RMA-C2 equality predicates. *)
Definition E0 (d : nat) (p q : op) : Prop := meq d d (opA p) (opA q).
Definition E1 (d : nat) (p q : op) : Prop :=
  meq d d (opA p) (opA q) /\ meq d d (total (opH p)) (total (opH q)).
Definition E2 (d : nat) (p q : op) : Prop :=
  meq d d (opA p) (opA q) /\ mleq d (opH p) (opH q).

Lemma pull_list_m : forall d A A' l l', meq d d A A' -> mleq d l l' ->
  mleq d (pull_list d A l) (pull_list d A' l').
Proof.
  intros d A A' l l' HA H. induction H; simpl; constructor.
  - rewrite HA, H. reflexivity.
  - exact IHForall2.
Qed.

Lemma star_E2 : forall d p p' q q', E2 d p p' -> E2 d q q' -> E2 d (star d p q) (star d p' q').
Proof.
  intros d p p' q q' [HA HH] [HB HK]. unfold star; split; simpl.
  - rewrite HA, HB. reflexivity.
  - apply mleq_app; [exact HH|]. apply pull_list_m; assumption.
Qed.

Lemma E2_refl : forall d p, E2 d p p.
Proof. intros. split; [reflexivity|apply mleq_refl]. Qed.

Lemma pull_list_app : forall d A l1 l2,
  pull_list d A (l1 ++ l2) = pull_list d A l1 ++ pull_list d A l2.
Proof. intros. unfold pull_list. apply map_app. Qed.

Lemma pull_list_length : forall d A l, length (pull_list d A l) = length l.
Proof. intros. unfold pull_list. apply length_map. Qed.

Lemma total_pull_list : forall d A l,
  meq d d (total (pull_list d A l)) (pull d A (total l)).
Proof.
  intros d A l. induction l as [|K l IH]; simpl.
  - symmetry. apply pull_Ozero.
  - rewrite IH. symmetry. apply pull_madd.
Qed.

(* ------------------------------------------------------------------ *)
(* D06: finite prefix products for one-form-per-step words             *)
(* ------------------------------------------------------------------ *)

(* Steps are indexed i = 1..n by functions As, Hs. *)
Fixpoint Upre (d : nat) (As : nat -> mat) (i : nat) : mat :=
  match i with
  | O => Iden
  | S i' => mmul d (As (S i')) (Upre d As i')
  end.

Definition Jform (d : nat) (As Hs : nat -> mat) (i : nat) : mat :=
  pull d (Upre d As (Nat.pred i)) (Hs i).

Definition word_of (As Hs : nat -> mat) (n : nat) : list op :=
  map (fun i => mkOp (As i) [Hs i]) (seq 1 n).

Lemma seq_snoc : forall s n, seq s (S n) = seq s n ++ [s + n]%nat.
Proof.
  intros s n. revert s. induction n as [|n IH]; intros s.
  - simpl. rewrite Nat.add_0_r. reflexivity.
  - change (seq s (S (S n))) with (s :: seq (S s) (S n)).
    rewrite IH. simpl. rewrite Nat.add_succ_r. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* D07: finite witness seeds                                           *)
(* ------------------------------------------------------------------ *)

Definition Seeds (d : nat) : list vec :=
  map e (seq 0 d) ++
  flat_map (fun i => map (fun j => vadd (e i) (e j)) (seq (S i) (d - S i))) (seq 0 d).

Lemma Seeds_e : forall d i, (i < d)%nat -> In (e i) (Seeds d).
Proof.
  intros d i Hi. unfold Seeds. apply in_or_app. left.
  apply in_map. apply in_seq. lia.
Qed.

Lemma Seeds_ee : forall d i j, (i < j)%nat -> (j < d)%nat -> In (vadd (e i) (e j)) (Seeds d).
Proof.
  intros d i j Hij Hj. unfold Seeds. apply in_or_app. right.
  apply in_flat_map. exists i. split.
  - apply in_seq. lia.
  - apply (in_map (fun j0 => vadd (e i) (e j0))). apply in_seq. lia.
Qed.

Lemma Seeds_length : forall d, length (Seeds d) = (d * (d + 1) / 2)%nat.
Proof.
  intros d.
  set (g := fun n => fold_right plus 0%nat (map (fun i => d - S i)%nat (seq 0 n))).
  assert (Hfm : forall l, length (flat_map (fun i => map (fun j => vadd (e i) (e j))
                  (seq (S i) (d - S i))) l)
                = fold_right plus 0%nat (map (fun i => d - S i)%nat l)).
  { induction l as [|x l IH]; simpl; [reflexivity|].
    rewrite length_app, length_map, length_seq, IH. reflexivity. }
  assert (Hg : forall n, (n <= d)%nat -> (2 * g n + n * (n + 1) = 2 * n * d)%nat).
  { induction n as [|n IH]; intros Hn; [unfold g; simpl; lia|].
    unfold g. rewrite seq_snoc, map_app, fold_right_app. simpl.
    fold g. rewrite Nat.add_0_r.
    assert (Hn' : (n <= d)%nat) by lia. specialize (IH Hn').
    unfold g in IH.
    replace (fold_right Init.Nat.add (d - S n) (map (fun i : nat => d - S i) (seq 0 n)))%nat
      with (fold_right Init.Nat.add 0 (map (fun i : nat => d - S i) (seq 0 n)) + (d - S n))%nat.
    2:{ generalize (map (fun i : nat => d - S i) (seq 0 n))%nat. intros l.
        induction l as [|x l IHl]; simpl; lia. }
    destruct (Nat.le_exists_sub (S n) d Hn) as [m [Hm _]]. subst d.
    replace (m + S n - S n)%nat with m in * by lia.
    nia. }
  unfold Seeds. rewrite length_app, length_map, length_seq, Hfm. fold (g d).
  apply Nat.div_unique with (r := 0%nat); [lia|].
  specialize (Hg d (le_n d)). nia.
Qed.
