(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check, milestone M04:
   RMA-C5 exact readout sufficiency, RMA-C6 finite linear query spaces,
   RMA-C11 ordered-history separation, RMA-C13 adaptive replay under
   state reduction.  Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M01_Scalar RMA_M02_Compose
  RMA_M03_Adaptive.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* RMA-C5: exact readout sufficiency                                   *)
(* P in Mat(r,d), D in Mat(d,r), H in Sym(d), N = I_d - D*P.           *)
(* ------------------------------------------------------------------ *)

Definition Nres (r : nat) (P D : mat) : mat := msub Iden (mmul r D P).
Definition pdp (r d : nat) (P D : mat) : Prop := meq r d (mmul r (mmul d P D) P) P.

Lemma forall_dec : forall n (Pr : nat -> Prop), (forall i, {Pr i} + {~ Pr i}) ->
  {forall i, (i < n)%nat -> Pr i} + {exists i, (i < n)%nat /\ ~ Pr i}.
Proof.
  intros n Pr dec. induction n as [|n IH].
  - left. intros i Hi. lia.
  - destruct IH as [Hall|Hex].
    + destruct (dec n) as [Hn|Hn].
      * left. intros i Hi. destruct (Nat.eq_dec i n) as [->|]; [exact Hn|apply Hall; lia].
      * right. exists n. split; [lia|exact Hn].
    + right. destruct Hex as [i [Hi Hni]]. exists i. split; [lia|exact Hni].
Qed.

Lemma meq_dec : forall r c A B, {meq r c A B} + {~ meq r c A B}.
Proof.
  intros r c A B.
  destruct (forall_dec r (fun i => forall j, (j < c)%nat -> A i j == B i j)) as [H|H].
  - intros i. destruct (forall_dec c (fun j => A i j == B i j) (fun j => Qeq_dec _ _)) as [H1|H1].
    + left. exact H1.
    + right. intros H2. destruct H1 as [j [Hj Hn]]. apply Hn. apply H2. exact Hj.
  - left. intros i j Hi Hj. apply H; assumption.
  - right. intros H2. destruct H as [i [Hi Hn]]. apply Hn. intros j Hj. apply H2; assumption.
Qed.

Lemma veq_dec : forall n u v, {veq n u v} + {~ veq n u v}.
Proof.
  intros n u v. destruct (forall_dec n (fun i => u i == v i) (fun i => Qeq_dec _ _)) as [H|H].
  - left. exact H.
  - right. intros H2. destruct H as [i [Hi Hn]]. apply Hn. apply H2. exact Hi.
Qed.

Lemma meq_Ozero_entry : forall r c A, ~ meq r c A Ozero ->
  exists i j, (i < r)%nat /\ (j < c)%nat /\ ~ A i j == 0.
Proof.
  intros r c A H.
  destruct (forall_dec r (fun i => forall j, (j < c)%nat -> A i j == 0)) as [Hall|[i [Hi Hn]]].
  - intros i. destruct (forall_dec c (fun j => A i j == 0) (fun j => Qeq_dec _ _)) as [H1|H1].
    + left. exact H1.
    + right. intros H2. destruct H1 as [j [Hj Hn]]. apply Hn. apply H2. exact Hj.
  - exfalso. apply H. intros i j Hi Hj. unfold Ozero. apply Hall; assumption.
  - destruct (forall_dec c (fun j => A i j == 0) (fun j => Qeq_dec _ _)) as [H1|[j [Hj Hnj]]].
    + exfalso. apply Hn. exact H1.
    + exists i, j. auto.
Qed.

(* P*N = 0 under P*D*P = P. *)
Lemma PN_zero : forall r d P D, pdp r d P D -> meq r d (mmul d P (Nres r P D)) Ozero.
Proof.
  intros r d P D Hp. unfold pdp in Hp. unfold Nres.
  rewrite (mmul_msub_r r d d P Iden (mmul r D P)).
  rewrite (mmul_I_r r d P).
  rewrite <- (mmul_assoc r d d r P D P).
  rewrite Hp. intros i j _ _. unfold msub, Ozero. ring.
Qed.

Theorem rma_c5_1_residual_certificate : forall r d (P D : mat),
  pdp r d P D ->
  meq r d (mmul d P (Nres r P D)) Ozero
  /\ (forall w, veq r (mv d P w) vzero -> veq d (mv d (Nres r P D) w) w)
  /\ (forall z, veq d z (vadd (mv d (mmul r D P) z) (mv d (Nres r P D) z))).
Proof.
  intros r d P D Hp. split; [apply PN_zero; exact Hp|]. split.
  - intros w Hw. unfold Nres.
    rewrite (mv_msub d d Iden (mmul r D P) w).
    rewrite (mv_mmul d r d D P w).
    rewrite (mv_compat d r D D _ _ (reflexivity _) Hw).
    rewrite (mv_vzero d r D).
    rewrite (mv_I d w). intros i _. unfold vsub, vzero. ring.
  - intros z. unfold Nres. rewrite (mv_msub d d Iden (mmul r D P) z).
    rewrite (mv_I d z). intros i _. unfold vadd, vsub. ring.
Qed.

(* H*N = 0 gives H = H*(D*P). *)
Lemma HN_HDP : forall r d P D H,
  meq d d (mmul d H (Nres r P D)) Ozero -> meq d d H (mmul d H (mmul r D P)).
Proof.
  intros r d P D H HN. unfold Nres in HN.
  rewrite (mmul_msub_r d d d H Iden (mmul r D P)) in HN.
  rewrite (mmul_I_r d d H) in HN.
  intros i j Hi Hj. specialize (HN i j Hi Hj). unfold msub, Ozero in HN.
  setoid_replace (H i j) with ((H i j - mmul d H (mmul r D P) i j) + mmul d H (mmul r D P) i j)
    by ring.
  rewrite HN. ring.
Qed.

Lemma HN_pull : forall r d P D H, sym d H ->
  meq d d (mmul d H (Nres r P D)) Ozero -> meq d d H (pull d (mmul r D P) H).
Proof.
  intros r d P D H Hs HN.
  pose proof (HN_HDP r d P D H HN) as E1.
  assert (E2' : meq d d H (mmul d (tr (mmul r D P)) H)).
  { unfold sym in Hs.
    transitivity (tr H). { symmetry. exact Hs. }
    transitivity (tr (mmul d H (mmul r D P))).
    { intros i j Hi Hj. unfold tr. apply E1; assumption. }
    transitivity (mmul d (tr (mmul r D P)) (tr H)). { apply tr_mmul. }
    apply mmul_compat; [reflexivity|exact Hs]. }
  unfold pull. rewrite <- E2'. exact E1.
Qed.

Theorem rma_c5_2_quadratic_decoder : forall r d (P D H : mat),
  sym d H ->
  pdp r d P D ->
  meq d d (mmul d H (Nres r P D)) Ozero ->
  (forall z, quad d H z == quad r (pull d D H) (mv d P z))
  /\ meq d d H (mmul r (mmul d (mmul d (mmul r (tr P) (tr D)) H) D) P).
Proof.
  intros r d P D H Hs Hp HN.
  pose proof (HN_pull r d P D H Hs HN) as E.
  split.
  - intros z. rewrite (quad_pull_rect d r D H (mv d P z)).
    rewrite (quad_m d _ _ E z z (reflexivity _)).
    rewrite quad_pull. apply quad_m; [reflexivity|].
    apply mv_mmul.
  - rewrite E at 1. unfold pull.
    rewrite (tr_mmul d d r D P).
    rewrite <- (mmul_assoc d d d r (mmul d (mmul r (tr P) (tr D)) H) D P).
    reflexivity.
Qed.

Theorem rma_c5_3_finite_necessity : forall r d (P D H : mat),
  sym d H ->
  pdp r d P D ->
  (forall j, (j < d)%nat -> quad d H vzero == quad d H (col (Nres r P D) j)) ->
  (forall i j, (i < d)%nat -> (j < d)%nat ->
     quad d H (e i) == quad d H (vadd (e i) (col (Nres r P D) j))) ->
  meq d d (mmul d H (Nres r P D)) Ozero.
Proof.
  intros r d P D H Hs Hp H0 H1 i j Hi Hj.
  set (w := col (Nres r P D) j).
  assert (Hw : quad d H w == 0).
  { unfold w. rewrite <- (H0 j Hj). apply quad_vzero. }
  pose proof (H1 i j Hi Hj) as E. fold w in E.
  rewrite (quad_vadd_sym d H (e i) w Hs), Hw, (dot_e d (mv d H w) i Hi) in E.
  unfold Ozero.
  change (mmul d H (Nres r P D) i j) with (mv d H w i).
  setoid_replace (mv d H w i) with ((quad d H (e i) + 0 + 2 * mv d H w i - quad d H (e i)) / 2)
    by field.
  rewrite <- E. field.
Qed.

Theorem rma_c5_4_noncollapse_witness : forall r d (P D H : mat),
  sym d H ->
  pdp r d P D ->
  ~ meq d d (mmul d H (Nres r P D)) Ozero ->
  (exists j, (j < d)%nat
     /\ veq r (mv d P vzero) (mv d P (col (Nres r P D) j))
     /\ ~ quad d H vzero == quad d H (col (Nres r P D) j))
  \/ (exists i j, (i < d)%nat /\ (j < d)%nat
     /\ veq r (mv d P (e i)) (mv d P (vadd (e i) (col (Nres r P D) j)))
     /\ ~ quad d H (e i) == quad d H (vadd (e i) (col (Nres r P D) j))).
Proof.
  intros r d P D H Hs Hp HN.
  assert (HPw : forall j, (j < d)%nat -> veq r (mv d P (col (Nres r P D) j)) vzero).
  { intros j Hj i Hi. rewrite (mv_col r d P (Nres r P D) j i Hi). unfold col.
    apply (PN_zero r d P D Hp i j Hi Hj). }
  destruct (forall_dec d (fun j => quad d H vzero == quad d H (col (Nres r P D) j))
              (fun j => Qeq_dec _ _)) as [Hall0|[j [Hj Hn]]].
  - destruct (forall_dec d (fun i => forall j, (j < d)%nat ->
                 quad d H (e i) == quad d H (vadd (e i) (col (Nres r P D) j)))) as [Hall1|[i [Hi Hn]]].
    + intros i. destruct (forall_dec d (fun j => quad d H (e i)
                     == quad d H (vadd (e i) (col (Nres r P D) j))) (fun j => Qeq_dec _ _))
        as [Hy|Hy].
      * left. exact Hy.
      * right. intros Hc. destruct Hy as [j [Hj Hn]]. apply Hn. apply Hc. exact Hj.
    + exfalso. apply HN. apply (rma_c5_3_finite_necessity r d P D H Hs Hp Hall0).
      intros i j Hi Hj. apply Hall1; assumption.
    + destruct (forall_dec d (fun j => quad d H (e i)
                     == quad d H (vadd (e i) (col (Nres r P D) j))) (fun j => Qeq_dec _ _))
        as [Hy|[j [Hj Hnj]]].
      * exfalso. apply Hn. exact Hy.
      * right. exists i, j. split; [exact Hi|]. split; [exact Hj|]. split; [|exact Hnj].
        rewrite (mv_vadd r d P (e i) (col (Nres r P D) j)).
        rewrite (vadd_m r _ _ (reflexivity _) _ _ (HPw j Hj)).
        intros k _. unfold vadd, vzero. ring.
  - left. exists j. split; [exact Hj|]. split; [|exact Hn].
    rewrite (mv_vzero r d P). symmetry. apply HPw. exact Hj.
Qed.

Theorem rma_c5_5_ordered_decoder : forall r d (P D : mat) (Hl : list mat) (z : vec),
  Forall (sym d) Hl ->
  pdp r d P D ->
  Forall (fun H => meq d d (mmul d H (Nres r P D)) Ozero) Hl ->
  leq (read d Hl z) (map (fun H => quad r (pull d D H) (mv d P z)) Hl).
Proof.
  intros r d P D Hl z Hs Hp HN. induction Hl as [|H Hl IH]; simpl; constructor.
  - inversion Hs; inversion HN; subst.
    apply (proj1 (rma_c5_2_quadratic_decoder r d P D H ltac:(assumption) Hp ltac:(assumption))).
  - inversion Hs; inversion HN; subst. apply IH; assumption.
Qed.

Lemma c5_6_AB : forall r d s (P D A C : mat),
  pdp r d P D ->
  (meq s d (mmul d (mmul d C A) (Nres r P D)) Ozero ->
     forall z, veq s (mv d (mmul d C A) z) (mv d (mmul r (mmul d (mmul d C A) D) P) z))
  /\ (~ meq s d (mmul d (mmul d C A) (Nres r P D)) Ozero ->
     exists j, (j < d)%nat
       /\ veq r (mv d P (col (Nres r P D) j)) vzero
       /\ ~ veq s (mv d (mmul d C A) (col (Nres r P D) j)) vzero).
Proof.
  intros r d s P D A C Hp. set (M := mmul d C A). split.
  - intros HMN z.
    rewrite (mv_compat s d M M z _ (reflexivity _)
               (proj2 (proj2 (rma_c5_1_residual_certificate r d P D Hp)) z)).
    rewrite (mv_vadd s d M).
    rewrite <- (mv_mmul s d d M (Nres r P D) z).
    rewrite (mv_compat s d _ _ z z HMN (reflexivity _)).
    rewrite (mv_Ozero s d z).
    rewrite <- (mv_mmul s d d M (mmul r D P) z).
    rewrite <- (mmul_assoc s d d r M D P).
    intros i _. unfold vadd, vzero. ring.
  - intros HMN. destruct (meq_Ozero_entry s d _ HMN) as [i [j [Hi [Hj Hn]]]].
    exists j. split; [exact Hj|]. split.
    + intros k Hk. rewrite (mv_col r d P (Nres r P D) j k Hk). unfold col.
      apply (PN_zero r d P D Hp k j Hk Hj).
    + intros Hv. apply Hn. rewrite <- (mv_col s d M (Nres r P D) j i Hi). apply Hv. exact Hi.
Qed.

Lemma c5_6_C : forall r d (P D A C Ainv : mat),
  pdp r d P D ->
  meq d d C Iden ->
  meq d d (mmul d A Ainv) Iden -> meq d d (mmul d Ainv A) Iden ->
  meq d d (mmul d (mmul d C A) (Nres r P D)) Ozero ->
  meq d d (Nres r P D) Ozero /\ meq d d (mmul r D P) Iden.
Proof.
  intros r d P D A C Ainv Hp HC HAi HiA HMN.
  assert (HAN : meq d d (mmul d A (Nres r P D)) Ozero).
  { rewrite <- HMN. apply mmul_compat; [|reflexivity].
    rewrite HC. symmetry. apply mmul_I_l. }
  assert (HN : meq d d (Nres r P D) Ozero).
  { rewrite <- (mmul_I_l d d (Nres r P D)). rewrite <- HiA.
    rewrite (mmul_assoc d d d d Ainv A (Nres r P D)). rewrite HAN. apply mmul_O_r. }
  split; [exact HN|].
  intros i j Hi Hj. specialize (HN i j Hi Hj). unfold Nres, msub, Ozero in HN.
  setoid_replace (mmul r D P i j) with (Iden i j - (Iden i j - mmul r D P i j)) by ring.
  rewrite HN. ring.
Qed.

(* RMA-C5.6: Statements A, B and C (M = C*A, C in Mat(s,d)). *)
Theorem rma_c5_6_endpoint_decoder : forall r d s (P D A C : mat),
  pdp r d P D ->
  (meq s d (mmul d (mmul d C A) (Nres r P D)) Ozero ->
     forall z, veq s (mv d (mmul d C A) z) (mv d (mmul r (mmul d (mmul d C A) D) P) z))
  /\ (~ meq s d (mmul d (mmul d C A) (Nres r P D)) Ozero ->
     exists j, (j < d)%nat
       /\ veq r (mv d P (col (Nres r P D) j)) vzero
       /\ ~ veq s (mv d (mmul d C A) (col (Nres r P D) j)) vzero)
  /\ (forall Ainv : mat, s = d ->
       meq d d C Iden ->
       meq d d (mmul d A Ainv) Iden -> meq d d (mmul d Ainv A) Iden ->
       meq s d (mmul d (mmul d C A) (Nres r P D)) Ozero ->
       meq d d (Nres r P D) Ozero /\ meq d d (mmul r D P) Iden).
Proof.
  intros r d s P D A C Hp.
  destruct (c5_6_AB r d s P D A C Hp) as [HA HB].
  split; [exact HA|]. split; [exact HB|].
  intros Ainv Hs HC HAi HiA HMN. subst s.
  exact (c5_6_C r d P D A C Ainv Hp HC HAi HiA HMN).
Qed.

Theorem rma_c5_7_row_factor : forall r d (P D H : mat),
  sym d H ->
  pdp r d P D ->
  (meq d d (mmul d H (Nres r P D)) Ozero <-> meq d d H (mmul r (mmul d H D) P))
  /\ (forall L, meq d d H (mmul r L P) -> meq d d (mmul d H (Nres r P D)) Ozero).
Proof.
  intros r d P D H Hs Hp.
  assert (Hexp : meq d d (mmul d H (Nres r P D)) (msub H (mmul r (mmul d H D) P))).
  { unfold Nres. rewrite (mmul_msub_r d d d H Iden (mmul r D P)).
    rewrite (mmul_I_r d d H). rewrite <- (mmul_assoc d d d r H D P). reflexivity. }
  split.
  - rewrite Hexp. split.
    + intros HN i j Hi Hj. specialize (HN i j Hi Hj). unfold msub, Ozero in HN.
      setoid_replace (H i j) with ((H i j - mmul r (mmul d H D) P i j)
                                   + mmul r (mmul d H D) P i j) by ring.
      rewrite HN. ring.
    + intros HE i j Hi Hj. unfold msub, Ozero. rewrite (HE i j Hi Hj). ring.
  - intros L HL. rewrite (mmul_compat d d d H (mmul r L P) _ _ HL (reflexivity _)).
    rewrite (mmul_assoc d d r d L P (Nres r P D)).
    rewrite (mmul_compat d r d L L _ _ (reflexivity _) (PN_zero r d P D Hp)).
    apply mmul_O_r.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6: finite linear query spaces                                  *)
(* ------------------------------------------------------------------ *)

(* J(d) = [(i,j) for 0<=i<=j<d], lexicographic. *)
Definition Jd (d : nat) : list (nat * nat) :=
  flat_map (fun i => map (fun j => (i, j)) (seq i (d - i))) (seq 0 d).
Definition sdim (d : nat) : nat := length (Jd d).

(* lift(z)[(i,j)] = z[i]*z[j]; row(H)[(i,j)] = H[i,i] if i=j, 2*H[i,j] if i<j. *)
Definition lift (d : nat) (z : vec) : vec :=
  fun c => let '(i, j) := nth c (Jd d) (0%nat, 0%nat) in z i * z j.
Definition row (d : nat) (H : mat) : vec :=
  fun c => let '(i, j) := nth c (Jd d) (0%nat, 0%nat) in
           if Nat.eqb i j then H i i else 2 * H i j.
(* W[i,:] = row(H_i). *)
Definition Wof (d : nat) (Hl : list mat) : mat := fun i c => row d (nth i Hl Ozero) c.

Lemma In_Jd : forall d i j, In (i, j) (Jd d) <-> (i <= j < d)%nat.
Proof.
  intros d i j. unfold Jd. rewrite in_flat_map. split.
  - intros [a [Ha Hin]]. apply in_seq in Ha. apply in_map_iff in Hin.
    destruct Hin as [b [Eb Hb]]. injection Eb as -> ->. apply in_seq in Hb. lia.
  - intros H. exists i. split; [apply in_seq; lia|].
    apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
Qed.

Lemma NoDup_map_inj : forall {A B} (f : A -> B) l,
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hf Hl. induction Hl as [|x l Hx Hl IH]; simpl; constructor; auto.
  intro Hin. apply in_map_iff in Hin. destruct Hin as [y [E Hy]].
  apply Hf in E. subst. contradiction.
Qed.

Lemma NoDup_Jd : forall d, NoDup (Jd d).
Proof.
  intros d. unfold Jd.
  assert (G : forall n a, NoDup (flat_map (fun i => map (fun j => (i, j)) (seq i (d - i)))
                                          (seq a n))).
  { induction n as [|n IH]; intros a; simpl; [constructor|].
    apply NoDup_app.
    - apply NoDup_map_inj; [intros x y E; injection E; auto|apply seq_NoDup].
    - apply IH.
    - intros [i j] H1 H2. apply in_map_iff in H1. destruct H1 as [b [Eb _]].
      injection Eb as Ei Ej. subst i.
      apply in_flat_map in H2. destruct H2 as [a' [Ha' Hin]].
      apply in_seq in Ha'. apply in_map_iff in Hin. destruct Hin as [b' [Eb' _]].
      injection Eb' as Ea _. lia. }
  apply G.
Qed.

Lemma Jd_length2 : forall d, (2 * sdim d = d * (d + 1))%nat.
Proof.
  intros d. unfold sdim, Jd.
  assert (Hfm : forall l, length (flat_map (fun i => map (fun j => (i, j)) (seq i (d - i))) l)
                = fold_right plus 0%nat (map (fun i => d - i)%nat l)).
  { induction l as [|x l IH]; simpl; [reflexivity|].
    rewrite length_app, length_map, length_seq, IH. reflexivity. }
  rewrite Hfm.
  assert (Hg : forall n, (n <= d)%nat ->
     (2 * fold_right plus 0%nat (map (fun i => d - i)%nat (seq 0 n)) + n * n = 2 * n * d + n)%nat).
  { induction n as [|n IH]; intros Hn; [simpl; lia|].
    rewrite seq_snoc, map_app, fold_right_app. simpl.
    replace (fold_right Init.Nat.add (d - n + 0) (map (fun i : nat => d - i) (seq 0 n)))%nat
      with (fold_right Init.Nat.add 0 (map (fun i : nat => d - i) (seq 0 n)) + (d - n))%nat.
    2:{ generalize (map (fun i : nat => d - i) (seq 0 n))%nat. intros l.
        induction l as [|x l IHl]; simpl; lia. }
    specialize (IH ltac:(lia)).
    destruct (Nat.le_exists_sub (S n) d Hn) as [m [Hm _]]. subst d.
    replace (m + S n - n)%nat with (S m) in * by lia.
    nia. }
  specialize (Hg d (le_n d)). nia.
Qed.

Lemma sdim_formula : forall d, sdim d = (d * (d + 1) / 2)%nat.
Proof.
  intros d. apply Nat.div_unique with (r := 0%nat); [lia|].
  pose proof (Jd_length2 d). lia.
Qed.

Fixpoint lsum {A} (F : A -> Q) (l : list A) : Q :=
  match l with [] => 0 | x :: l' => F x + lsum F l' end.

Lemma sum_shift : forall n f, sum (S n) f == f 0%nat + sum n (fun i => f (S i)).
Proof.
  induction n as [|n IH]; intros f.
  - simpl. ring.
  - change (sum (S (S n)) f) with (sum (S n) f + f (S n)). rewrite IH.
    change (sum (S n) (fun i => f (S i))) with (sum n (fun i => f (S i)) + f (S n)). ring.
Qed.

Lemma sum_nth : forall {A} (l : list A) (dflt : A) (F : A -> Q),
  sum (length l) (fun c => F (nth c l dflt)) == lsum F l.
Proof.
  intros A l dflt F. induction l as [|x l IH].
  - reflexivity.
  - change (length (x :: l)) with (S (length l)). rewrite sum_shift. simpl.
    rewrite IH. reflexivity.
Qed.

Lemma lsum_app : forall {A} (F : A -> Q) l1 l2, lsum F (l1 ++ l2) == lsum F l1 + lsum F l2.
Proof. intros A F l1 l2. induction l1 as [|x l IH]; simpl; [ring|]. rewrite IH. ring. Qed.

Lemma lsum_flat_map : forall {A B} (F : B -> Q) (g : A -> list B) l,
  lsum F (flat_map g l) == lsum (fun x => lsum F (g x)) l.
Proof.
  intros A B F g l. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite lsum_app, IH. reflexivity.
Qed.

Lemma lsum_map : forall {A B} (F : B -> Q) (h : A -> B) l,
  lsum F (map h l) = lsum (fun x => F (h x)) l.
Proof. intros. induction l as [|x l IH]; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma lsum_ext : forall {A} (F G : A -> Q) l, (forall x, F x == G x) -> lsum F l == lsum G l.
Proof. intros A F G l H. induction l as [|x l IH]; simpl; [reflexivity|]. rewrite H, IH. reflexivity. Qed.

Lemma lsum_seq : forall f n a, lsum f (seq a n) == sum n (fun t => f (a + t)%nat).
Proof.
  intros f n. induction n as [|n IH]; intros a; simpl; [reflexivity|].
  rewrite IH. symmetry. rewrite (sum_shift n (fun t => f (a + t)%nat)).
  rewrite Nat.add_0_r. apply Qplus_comp; [reflexivity|].
  apply sum_ext. intros t _. rewrite Nat.add_succ_r. reflexivity.
Qed.

(* Double sum of a symmetric array: diagonal plus twice the upper part. *)
Lemma sum_sym_tri : forall Dm (f : nat -> nat -> Q),
  (forall i j, (i < Dm)%nat -> (j < Dm)%nat -> f i j == f j i) ->
  forall d, (d <= Dm)%nat ->
  sum d (fun i => sum d (fun j => f i j))
  == sum d (fun i => f i i + 2 * sum (d - S i) (fun t => f i (S i + t)%nat)).
Proof.
  intros Dm f Hs d. induction d as [|d IH]; intros Hd.
  - reflexivity.
  - transitivity (sum d (fun i => sum d (fun j => f i j)) + 2 * sum d (fun i => f i d) + f d d).
    + change (sum (S d) (fun i => sum (S d) (fun j => f i j)))
        with (sum d (fun i => sum (S d) (fun j => f i j)) + sum (S d) (fun j => f d j)).
      change (sum (S d) (fun j => f d j)) with (sum d (fun j => f d j) + f d d).
      assert (E1 : sum d (fun i => sum (S d) (fun j => f i j))
                   == sum d (fun i => sum d (fun j => f i j)) + sum d (fun i => f i d)).
      { rewrite <- sum_plus. apply sum_ext. intros i Hi. reflexivity. }
      assert (E2 : sum d (fun j => f d j) == sum d (fun i => f i d)).
      { apply sum_ext. intros j Hj. apply Hs; lia. }
      rewrite E1, E2. ring.
    + rewrite IH by lia.
      change (sum (S d) (fun i => f i i + 2 * sum (S d - S i) (fun t => f i (S i + t)%nat)))
        with (sum d (fun i => f i i + 2 * sum (S d - S i) (fun t => f i (S i + t)%nat))
              + (f d d + 2 * sum (S d - S d) (fun t => f d (S d + t)%nat))).
      replace (S d - S d)%nat with 0%nat by lia.
      assert (E3 : sum d (fun i => f i i + 2 * sum (S d - S i) (fun t => f i (S i + t)%nat))
                   == sum d (fun i => f i i + 2 * sum (d - S i) (fun t => f i (S i + t)%nat))
                      + 2 * sum d (fun i => f i d)).
      { rewrite <- sum_scal_l, <- sum_plus. apply sum_ext. intros i Hi.
        replace (S d - S i)%nat with (S (d - S i)) by lia.
        change (sum (S (d - S i)) (fun t => f i (S i + t)%nat))
          with (sum (d - S i) (fun t => f i (S i + t)%nat) + f i (S i + (d - S i))%nat).
        replace (S i + (d - S i))%nat with d by lia. ring. }
      rewrite E3. cbn [sum]. ring.
Qed.

Lemma quad_row_lift : forall d H z, sym d H ->
  quad d H z == dot (sdim d) (row d H) (lift d z).
Proof.
  intros d H z Hs.
  set (G := fun pr : nat * nat => let '(i, j) := pr in
              (if Nat.eqb i j then H i i else 2 * H i j) * (z i * z j)).
  symmetry.
  transitivity (sum (sdim d) (fun c => G (nth c (Jd d) (0%nat, 0%nat)))).
  { unfold dot. apply sum_ext. intros c _. unfold row, lift, G.
    destruct (nth c (Jd d) (0%nat, 0%nat)). reflexivity. }
  unfold sdim. rewrite sum_nth. unfold Jd. rewrite lsum_flat_map.
  transitivity (lsum (fun i => sum (d - i) (fun t => G (i, (i + t)%nat))) (seq 0 d)).
  { apply lsum_ext. intros i. rewrite lsum_map. apply lsum_seq. }
  rewrite lsum_seq. simpl.
  transitivity (sum d (fun i => z i * H i i * z i
                    + 2 * sum (d - S i) (fun t => z i * H i (S i + t)%nat * z (S i + t)%nat))).
  { apply sum_ext. intros i Hi.
    replace (d - i)%nat with (S (d - S i)) by lia.
    rewrite sum_shift. rewrite Nat.add_0_r.
    rewrite Nat.eqb_refl.
    apply Qplus_comp; [ring|].
    rewrite <- sum_scal_l. apply sum_ext. intros t _.
    rewrite Nat.add_succ_r. change (S i + t)%nat with (S (i + t)).
    destruct (Nat.eqb_spec i (S (i + t))); [lia|]. ring. }
  symmetry. unfold quad.
  apply (sum_sym_tri d (fun i j => z i * H i j * z j)); [|lia].
  intros i j Hi Hj. rewrite (Hs j i Hj Hi). unfold tr. ring.
Qed.

Lemma map_nth_seq : forall {A B} (f : A -> B) (l : list A) dflt,
  map (fun i => f (nth i l dflt)) (seq 0 (length l)) = map f l.
Proof.
  intros A B f l dflt. induction l as [|x l IH]; [reflexivity|].
  simpl. f_equal. rewrite <- seq_shift, map_map. exact IH.
Qed.

Theorem rma_c6_1_quadratic_lift : forall d (H : mat) (z : vec) (Hl : list mat),
  sym d H -> Forall (sym d) Hl ->
  quad d H z == dot (sdim d) (row d H) (lift d z)
  /\ leq (read d Hl z) (vlist (length Hl) (mv (sdim d) (Wof d Hl) (lift d z))).
Proof.
  intros d H z Hl Hs HsL. split; [apply quad_row_lift; exact Hs|].
  unfold vlist, Wof, mv.
  rewrite (map_nth_seq (fun K => sum (sdim d) (fun j => row d K j * lift d z j)) Hl Ozero).
  unfold read. induction HsL as [|K Kl HK HKl IH]; simpl; constructor.
  - apply quad_row_lift. exact HK.
  - exact IH.
Qed.

Lemma vlist_m : forall m u v, veq m u v -> leq (vlist m u) (vlist m v).
Proof.
  intros m u v H. unfold vlist.
  assert (G : forall a n, (a + n <= m)%nat -> Forall2 Qeq (map u (seq a n)) (map v (seq a n))).
  { intros a n. revert a. induction n as [|n IH]; intros a Ha; simpl; constructor.
    - apply H. lia.
    - apply IH. lia. }
  apply G. lia.
Qed.

Theorem rma_c6_2_linear_decode : forall d r (Hl : list mat) (B L : mat) (z : vec),
  Forall (sym d) Hl ->
  meq (length Hl) (sdim d) (Wof d Hl) (mmul r L B) ->
  leq (vlist (length Hl) (mv r L (mv (sdim d) B (lift d z)))) (read d Hl z).
Proof.
  intros d r Hl B L z HsL HW.
  apply leq_sym.
  eapply leq_trans; [apply (proj2 (rma_c6_1_quadratic_lift d Ozero z Hl ltac:(intros i j _ _; reflexivity) HsL))|].
  apply vlist_m.
  transitivity (mv (sdim d) (mmul r L B) (lift d z)).
  - apply mv_compat; [exact HW|reflexivity].
  - apply mv_mmul.
Qed.

(* Position facts for J(d). *)
Lemma Jd_nth_le : forall d c, (c < sdim d)%nat ->
  (fst (nth c (Jd d) (0%nat, 0%nat)) <= snd (nth c (Jd d) (0%nat, 0%nat)) < d)%nat.
Proof.
  intros d c Hc. pose proof (nth_In (Jd d) (0%nat, 0%nat) Hc) as Hin.
  destruct (nth c (Jd d) (0%nat, 0%nat)) as [i j]. apply In_Jd in Hin. simpl. exact Hin.
Qed.

Lemma Jd_unique : forall d c1 c2, (c1 < sdim d)%nat -> (c2 < sdim d)%nat ->
  nth c1 (Jd d) (0%nat, 0%nat) = nth c2 (Jd d) (0%nat, 0%nat) -> c1 = c2.
Proof.
  intros d c1 c2 H1 H2 E.
  exact (proj1 (NoDup_nth (Jd d) (0%nat, 0%nat)) (NoDup_Jd d) c1 c2 H1 H2 E).
Qed.

Lemma Jd_exists : forall d i j, (i <= j < d)%nat ->
  exists c, (c < sdim d)%nat /\ nth c (Jd d) (0%nat, 0%nat) = (i, j).
Proof.
  intros d i j H. apply In_Jd in H. apply (In_nth _ _ (0%nat, 0%nat)) in H. exact H.
Qed.

Definition ind (d : nat) (pr : nat * nat) (c : nat) : Q :=
  if (Nat.eqb (fst (nth c (Jd d) (0%nat, 0%nat))) (fst pr)
      && Nat.eqb (snd (nth c (Jd d) (0%nat, 0%nat))) (snd pr))%bool then 1 else 0.

Lemma sum_ind : forall d (X : mat) rw c0 pr,
  (c0 < sdim d)%nat -> nth c0 (Jd d) (0%nat, 0%nat) = pr ->
  sum (sdim d) (fun c => X rw c * ind d pr c) == X rw c0.
Proof.
  intros d X rw c0 [a b] Hc0 E.
  rewrite (sum_single (sdim d) c0 _ Hc0).
  - unfold ind. rewrite E. simpl. rewrite !Nat.eqb_refl. simpl. ring.
  - intros c Hc Hne. unfold ind.
    destruct (nth c (Jd d) (0%nat, 0%nat)) as [i j] eqn:Ec. simpl.
    destruct (Nat.eqb_spec i a), (Nat.eqb_spec j b); simpl; try ring.
    subst. exfalso. apply Hne. apply (Jd_unique d c c0 Hc Hc0). rewrite Ec, E. reflexivity.
Qed.

Lemma lift_e : forall d a c, (c < sdim d)%nat ->
  lift d (e a) c == ind d (a, a) c.
Proof.
  intros d a c Hc. unfold lift, ind.
  destruct (nth c (Jd d) (0%nat, 0%nat)) as [i j]. simpl. unfold e.
  destruct (Nat.eqb_spec a i), (Nat.eqb_spec a j), (Nat.eqb_spec i a), (Nat.eqb_spec j a);
    simpl; try (exfalso; lia); ring.
Qed.

Lemma lift_ee : forall d a b c, (a < b)%nat -> (c < sdim d)%nat ->
  lift d (vadd (e a) (e b)) c == ind d (a, a) c + ind d (a, b) c + ind d (b, b) c.
Proof.
  intros d a b c Hab Hc. pose proof (Jd_nth_le d c Hc) as Hle.
  unfold lift, ind.
  destruct (nth c (Jd d) (0%nat, 0%nat)) as [i j]. simpl in *. unfold vadd, e.
  destruct (Nat.eqb_spec a i), (Nat.eqb_spec a j), (Nat.eqb_spec b i), (Nat.eqb_spec b j),
           (Nat.eqb_spec i a), (Nat.eqb_spec j a), (Nat.eqb_spec i b), (Nat.eqb_spec j b);
    simpl; try (exfalso; lia); ring.
Qed.

Theorem rma_c6_3_coefficient_witness : forall d m (X Y : mat),
  (forall z, In z (Seeds d) -> veq m (mv (sdim d) X (lift d z)) (mv (sdim d) Y (lift d z))) ->
  meq m (sdim d) X Y.
Proof.
  intros d m X Y Hz.
  assert (Hsplit1 : forall (Z : mat) rw a ca, (a < d)%nat -> (ca < sdim d)%nat ->
            nth ca (Jd d) (0%nat, 0%nat) = (a, a) ->
            mv (sdim d) Z (lift d (e a)) rw == Z rw ca).
  { intros Z rw a ca Ha Hca Ea. unfold mv.
    rewrite (sum_ext (sdim d) _ (fun c => Z rw c * ind d (a, a) c)).
    - apply (sum_ind d); assumption.
    - intros c Hc. rewrite (lift_e d a c Hc). reflexivity. }
  assert (Hsplit2 : forall (Z : mat) rw a b ca cb cab, (a < b)%nat -> (b < d)%nat ->
            (ca < sdim d)%nat -> (cb < sdim d)%nat -> (cab < sdim d)%nat ->
            nth ca (Jd d) (0%nat, 0%nat) = (a, a) ->
            nth cb (Jd d) (0%nat, 0%nat) = (b, b) ->
            nth cab (Jd d) (0%nat, 0%nat) = (a, b) ->
            mv (sdim d) Z (lift d (vadd (e a) (e b))) rw == Z rw ca + Z rw cab + Z rw cb).
  { intros Z rw a b ca cb cab Hab Hb Hca Hcb Hcab Ea Eb Eab. unfold mv.
    rewrite (sum_ext (sdim d) _ (fun c => Z rw c * ind d (a, a) c + Z rw c * ind d (a, b) c
                                          + Z rw c * ind d (b, b) c)).
    - rewrite !sum_plus.
      rewrite (sum_ind d Z rw ca (a, a) Hca Ea), (sum_ind d Z rw cab (a, b) Hcab Eab),
              (sum_ind d Z rw cb (b, b) Hcb Eb). reflexivity.
    - intros c Hc. rewrite (lift_ee d a b c Hab Hc). ring. }
  assert (Hdiag : forall rw a ca, (rw < m)%nat -> (a < d)%nat -> (ca < sdim d)%nat ->
            nth ca (Jd d) (0%nat, 0%nat) = (a, a) -> X rw ca == Y rw ca).
  { intros rw a ca Hrw Ha Hca Ea.
    rewrite <- (Hsplit1 X rw a ca Ha Hca Ea), <- (Hsplit1 Y rw a ca Ha Hca Ea).
    apply (Hz (e a) (Seeds_e d a Ha)). exact Hrw. }
  intros rw c Hrw Hc.
  pose proof (Jd_nth_le d c Hc) as Hle.
  destruct (nth c (Jd d) (0%nat, 0%nat)) as [a b] eqn:Ec. simpl in Hle.
  destruct (Nat.eq_dec a b) as [<-|Hab].
  - apply (Hdiag rw a c Hrw ltac:(lia) Hc Ec).
  - destruct (Jd_exists d a a ltac:(lia)) as [ca [Hca Ea]].
    destruct (Jd_exists d b b ltac:(lia)) as [cb [Hcb Eb]].
    pose proof (Hz _ (Seeds_ee d a b ltac:(lia) ltac:(lia)) rw Hrw) as E.
    rewrite (Hsplit2 X rw a b ca cb c ltac:(lia) ltac:(lia) Hca Hcb Hc Ea Eb Ec) in E.
    rewrite (Hsplit2 Y rw a b ca cb c ltac:(lia) ltac:(lia) Hca Hcb Hc Ea Eb Ec) in E.
    rewrite (Hdiag rw a ca Hrw ltac:(lia) Hca Ea), (Hdiag rw b cb Hrw ltac:(lia) Hcb Eb) in E.
    setoid_replace (X rw c) with ((Y rw ca + X rw c + Y rw cb) - (Y rw ca + Y rw cb)) by ring.
    rewrite E. ring.
Qed.

(* Required auxiliary obligation of RMA-C6.4, proved (not assumed). *)
Theorem rma_c6_4_aux_rank_bound : forall r t (U V : mat),
  meq r r (mmul t U V) Iden -> (r <= t)%nat.
Proof. exact rank_bound. Qed.

Theorem rma_c6_4_minimum_dimension : forall m s r t (W B L R J E F : mat),
  meq m s W (mmul r L B) ->
  meq r s B (mmul m R W) ->
  meq r r (mmul s B J) Iden ->
  meq m s W (mmul t F E) ->
  (r <= t)%nat.
Proof.
  intros m s r t W B L R J E F HWLB HBRW HBJ HWFE.
  apply (rank_lower_cert m s r W R J).
  - rewrite <- HBJ. apply mmul_compat; [symmetry; exact HBRW|reflexivity].
  - exists E, F. exact HWFE.
Qed.

Theorem rma_c6_5_finite_seed_minimum : forall d m r t (W B L R J E F : mat),
  meq m (sdim d) W (mmul r L B) ->
  meq r (sdim d) B (mmul m R W) ->
  meq r r (mmul (sdim d) B J) Iden ->
  (forall z, In z (Seeds d) ->
     veq m (mv (sdim d) W (lift d z)) (mv (sdim d) (mmul t F E) (lift d z))) ->
  (r <= t)%nat.
Proof.
  intros d m r t W B L R J E F HWLB HBRW HBJ Hz.
  apply (rma_c6_4_minimum_dimension m (sdim d) r t W B L R J E F HWLB HBRW HBJ).
  apply rma_c6_3_coefficient_witness. exact Hz.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C11: ordered-history separation in the scalar sector            *)
(* ------------------------------------------------------------------ *)

Definition Q0 : op := scalar_step 2 0.
Definition L0 : op := scalar_step 2 (1 # 2).
Definition c11_p : op := fold 2 [L0; Q0; Q0; Q0].
Definition c11_q : op := fold 2 [Q0; Q0; L0; Q0].

Theorem rma_c11_1_collision_aggregate :
  meq 2 2 (endpoint c11_p) (m2 1 0 0 (1 # 3))
  /\ meq 2 2 (endpoint c11_q) (m2 1 0 0 (1 # 3))
  /\ meq 2 2 (aggregate c11_p) (m2 0 0 0 (8 # 9))
  /\ meq 2 2 (aggregate c11_q) (m2 0 0 0 (8 # 9)).
Proof. repeat split; fin2; vm_compute; reflexivity. Qed.

Lemma c11_read_p : leq (read 2 (forms c11_p) z11) [8 # 9; 0; 0; 0].
Proof. vm_compute. repeat constructor. Qed.

Lemma c11_read_q : leq (read 2 (forms c11_q) z11) [0; 0; 8 # 9; 0].
Proof. vm_compute. repeat constructor. Qed.

Theorem rma_c11_2_collision_order :
  leq (read 2 (forms c11_p) z11) [8 # 9; 0; 0; 0]
  /\ leq (read 2 (forms c11_q) z11) [0; 0; 8 # 9; 0]
  /\ E1 2 c11_p c11_q
  /\ ~ E2 2 c11_p c11_q.
Proof.
  destruct rma_c11_1_collision_aggregate as [Ep [Eq [Ap Aq]]].
  split; [exact c11_read_p|]. split; [exact c11_read_q|]. split.
  - split.
    + unfold endpoint in *. rewrite Ep, Eq. reflexivity.
    + unfold aggregate in *. rewrite Ap, Aq. reflexivity.
  - intros [_ H].
    pose proof (read_m 2 _ _ z11 z11 H (reflexivity _)) as Hr.
    pose proof (leq_trans _ _ _ (leq_sym _ _ c11_read_p) (leq_trans _ _ _ Hr c11_read_q)) as Hc.
    inversion Hc as [|x y l l' Hxy]; subst. vm_compute in Hxy. discriminate Hxy.
Qed.

(* Encoded value with canonical rational representatives (Qred), so that
   any function of the encoded value is a function of rational values. *)
Definition flat2 (A : mat) : list Q := map Qred [A 0 0; A 0 1; A 1 0; A 1 1]%nat.
Definition encode (p : op) : list Q * list Q := (flat2 (endpoint p), flat2 (aggregate p)).
Definition target (p : op) : list Q := map Qred (read 2 (forms p) z11).

Theorem rma_c11_3_collision_decoder :
  encode c11_p = encode c11_q
  /\ target c11_p <> target c11_q
  /\ (forall Dec : list Q * list Q -> list Q,
        ~ (Dec (encode c11_p) = target c11_p /\ Dec (encode c11_q) = target c11_q)).
Proof.
  assert (Henc : encode c11_p = encode c11_q) by (vm_compute; reflexivity).
  assert (Htgt : target c11_p <> target c11_q) by (vm_compute; discriminate).
  split; [exact Henc|]. split; [exact Htgt|].
  intros Dec [H1 H2]. rewrite Henc in H1. rewrite H1 in H2. exact (Htgt H2).
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C13: adaptive replay under state reduction                      *)
(* ------------------------------------------------------------------ *)

Definition append_q (app : nat -> nat -> list Q) (rep : nat -> nat) (a j : nat) : list Q :=
  app (rep a) j.

(* Premise of RMA-C13.1: equal labels give equal ordered appends. *)
Definition c13_1_hyp (N C : nat) (q : nat -> nat) (app : nat -> nat -> list Q) : Prop :=
  forall i i' j, (i < N)%nat -> (i' < N)%nat -> q i = q i' -> (j < C)%nat ->
    leq (app i j) (app i' j).

Theorem rma_c13_1_append_admission : forall N C R M f q rep obs app,
  c12_carrier N C R f q rep ->
  c12_1_hyp N C M f q obs ->
  c13_1_hyp N C q app ->
  forall i j, (i < N)%nat -> (j < C)%nat -> leq (app i j) (append_q app rep (q i) j).
Proof.
  intros N C R M f q rep obs app [_ [_ [_ [_ [Hq [Hrep Hqr]]]]]] _ Happ i j Hi Hj.
  unfold append_q. apply Happ; try assumption.
  - apply Hrep. apply Hq. exact Hi.
  - symmetry. apply Hqr. apply Hq. exact Hi.
Qed.

Fixpoint full_tape (app : nat -> nat -> list Q) (f : nat -> nat -> nat) (i0 : nat)
    (jl : list nat) (T : list Q) (n : nat) : list Q :=
  match n with
  | O => T
  | S n' => full_tape app f i0 jl T n' ++ app (ipath f i0 jl n') (nth n' jl 0%nat)
  end.

Fixpoint quot_tape (app : nat -> nat -> list Q) (f : nat -> nat -> nat) (q rep : nat -> nat)
    (i0 : nat) (jl : list nat) (T : list Q) (n : nat) : list Q :=
  match n with
  | O => T
  | S n' => quot_tape app f q rep i0 jl T n'
            ++ append_q app rep (apath f q rep i0 jl n') (nth n' jl 0%nat)
  end.

Theorem rma_c13_2_ordered_replay : forall N C R M f q rep obs app i0 jl T,
  c12_carrier N C R f q rep ->
  c12_1_hyp N C M f q obs ->
  c13_1_hyp N C q app ->
  (forall j, In j jl -> (j < C)%nat) ->
  (i0 < N)%nat ->
  forall n, (n <= length jl)%nat ->
    q (ipath f i0 jl n) = apath f q rep i0 jl n
    /\ leq (full_tape app f i0 jl T n) (quot_tape app f q rep i0 jl T n).
Proof.
  intros N C R M f q rep obs app i0 jl T Hc Hh Happ Hjl Hi0 n Hn.
  pose proof (rma_c12_2_quotient_horizon N C R M f q rep obs i0 jl Hc Hh Hjl Hi0) as H12.
  split; [apply (H12 n Hn)|].
  induction n as [|n IH]; simpl; [apply leq_refl|].
  apply leq_app; [apply IH; lia|].
  rewrite <- (proj1 (H12 n ltac:(lia))).
  apply (rma_c13_1_append_admission N C R M f q rep obs app Hc Hh Happ).
  - apply (ipath_range N C R f q rep); try assumption. lia.
  - apply Hjl. apply nth_In. lia.
Qed.

Theorem rma_c13_3_append_refusal : forall (q : nat -> nat) (f : nat -> nat -> nat)
    (app : nat -> nat -> list Q) i i' j,
  q i = q i' ->
  q (f i j) = q (f i' j) ->
  ~ leq (app i j) (app i' j) ->
  q (f i j) = q (f i' j)
  /\ (forall g : nat -> nat -> list Q,
        ~ (leq (app i j) (g (q i) j) /\ leq (app i' j) (g (q i') j))).
Proof.
  intros q f app i i' j Hq Hf Hne. split; [exact Hf|].
  intros g [H1 H2]. apply Hne. rewrite Hq in H1.
  exact (leq_trans _ _ _ H1 (leq_sym _ _ H2)).
Qed.
