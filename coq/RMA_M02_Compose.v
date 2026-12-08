(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check, milestone M02:
   RMA-C1 ordered Tape composition, RMA-C2 equivalence levels,
   RMA-C3 coordinate covariance, RMA-C4 finite retention ledger.
   Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base RMA_M01_Scalar.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Helper facts on E2 (structural equality)                            *)
(* ------------------------------------------------------------------ *)

Lemma mleq_trans : forall d a b c, mleq d a b -> mleq d b c -> mleq d a c.
Proof.
  intros d a b c H1. revert c. induction H1; intros c H2; inversion H2; subst.
  - constructor.
  - constructor; [rewrite H; assumption|apply IHForall2; assumption].
Qed.

Lemma mleq_sym : forall d a b, mleq d a b -> mleq d b a.
Proof. intros d a b H. induction H; constructor; [symmetry|]; assumption. Qed.

Lemma E2_trans : forall d p q r, E2 d p q -> E2 d q r -> E2 d p r.
Proof.
  intros d p q r [H1 H2] [H3 H4]. split; [rewrite H1; exact H3|].
  eapply mleq_trans; eassumption.
Qed.

Lemma E2_sym : forall d p q, E2 d p q -> E2 d q p.
Proof.
  intros d p q [H1 H2]. split; [symmetry; exact H1|apply mleq_sym; exact H2].
Qed.

Lemma mleq_map : forall d (f g : mat -> mat) l,
  (forall H, In H l -> meq d d (f H) (g H)) -> mleq d (map f l) (map g l).
Proof.
  intros d f g l H. induction l as [|x l IH]; simpl; constructor.
  - apply H. left; reflexivity.
  - apply IH. intros y Hy. apply H. right; exact Hy.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C1: ordered Tape composition                                    *)
(* ------------------------------------------------------------------ *)

(* RMA-C1.1  run(p star q,z,T) = run(q,run(p,z,T)). *)
Theorem rma_c1_1_compose_run : forall d (p q : op) (z : vec) (T : list Q),
  run_eq d (run d (star d p q) z T)
           (run d q (fst (run d p z T)) (snd (run d p z T))).
Proof.
  intros d p q z T. unfold run, star. simpl. split; simpl.
  - apply mv_mmul.
  - rewrite <- app_assoc. apply leq_app; [apply leq_refl|].
    rewrite read_app. apply leq_app; [apply leq_refl|].
    unfold pull_list, read. rewrite map_map.
    induction (opH q) as [|K Kl IH]; simpl; constructor; [apply quad_pull|exact IH].
Qed.

(* RMA-C1.2  (p star q) star r = p star (q star r), structurally. *)
Theorem rma_c1_2_assoc : forall d (p q r : op),
  E2 d (star d (star d p q) r) (star d p (star d q r)).
Proof.
  intros d p q r. unfold star. simpl. split; simpl.
  - symmetry. apply (mmul_assoc d d d d).
  - rewrite pull_list_app, app_assoc. apply mleq_app; [apply mleq_refl|].
    unfold pull_list. rewrite map_map. apply mleq_map.
    intros L _. apply pull_mmul.
Qed.

(* RMA-C1.3  unit(d) star p = p and p star unit(d) = p. *)
Lemma mleq_map_id : forall d (f : mat -> mat) l,
  (forall H, In H l -> meq d d (f H) H) -> mleq d (map f l) l.
Proof.
  intros d f l H. induction l as [|x l IH]; simpl; constructor.
  - apply H. left; reflexivity.
  - apply IH. intros y Hy. apply H. right; exact Hy.
Qed.

Theorem rma_c1_3_identity : forall d (p : op),
  E2 d (star d unit p) p /\ E2 d (star d p unit) p.
Proof.
  intros d p. unfold star, unit. simpl. split; split; simpl.
  - apply mmul_I_r.
  - unfold pull_list. apply mleq_map_id. intros H _. apply pull_Iden.
  - apply mmul_I_l.
  - rewrite app_nil_r. apply mleq_refl.
Qed.

(* RMA-C1.4  append-only noninvertibility. *)
Theorem rma_c1_4_append_noninverse : forall d (p q : op) m n,
  length (opH p) = m -> length (opH q) = n -> (m > 0)%nat ->
  length (forms (star d p q)) = (m + n)%nat
  /\ length (forms (star d q p)) = (n + m)%nat
  /\ ~ E2 d (star d p q) unit
  /\ ~ E2 d (star d q p) unit.
Proof.
  intros d p q m n Hm Hn Hpos.
  assert (L1 : length (forms (star d p q)) = (m + n)%nat).
  { unfold forms, star. simpl. rewrite length_app, pull_list_length. lia. }
  assert (L2 : length (forms (star d q p)) = (n + m)%nat).
  { unfold forms, star. simpl. rewrite length_app, pull_list_length. lia. }
  split; [exact L1|]. split; [exact L2|]. split.
  - intros [_ H]. apply Forall2_length in H. unfold forms in L1.
    rewrite L1 in H. simpl in H. lia.
  - intros [_ H]. apply Forall2_length in H. unfold forms in L2.
    rewrite L2 in H. simpl in H. lia.
Qed.

(* RMA-C1.5  fixed-word fold: fold(word) = P(U_n,[J_1,...,J_n]);
   empty word: U_0 = I_d and forms(fold([])) = []. *)
Theorem rma_c1_5_word_fold : forall d (As Hs : nat -> mat) n,
  E2 d (fold d (word_of As Hs n)) (mkOp (Upre d As n) (map (Jform d As Hs) (seq 1 n)))
  /\ Upre d As 0 = Iden
  /\ forms (fold d []) = [].
Proof.
  intros d As Hs n. split; [|split; reflexivity].
  induction n as [|n IH].
  - apply E2_refl.
  - unfold word_of in *. rewrite seq_snoc, !map_app. simpl map.
    rewrite fold_snoc.
    eapply E2_trans.
    + apply star_E2; [exact IH|apply E2_refl].
    + unfold star. simpl. apply E2_refl.
Qed.

(* RMA-C1.6  pull(A,H)^T = pull(A,H) for H in Sym(d). *)
Theorem rma_c1_6_symmetry : forall d (A H : mat),
  sym d H -> meq d d (tr (pull d A H)) (pull d A H).
Proof. intros d A H Hs. exact (sym_pull d A H Hs). Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C2: three levels of equivalence                                 *)
(* ------------------------------------------------------------------ *)

Theorem rma_c2_1_equivalence_chain : forall d (p q : op),
  (E2 d p q -> E1 d p q) /\ (E1 d p q -> E0 d p q).
Proof.
  intros d p q. split.
  - intros [HA HH]. split; [exact HA|]. apply total_m. exact HH.
  - intros [HA _]. exact HA.
Qed.

Theorem rma_c2_2_aggregate_compose : forall d (p q : op),
  meq d d (endpoint (star d p q)) (mmul d (opA q) (opA p))
  /\ meq d d (aggregate (star d p q))
             (madd (total (opH p)) (pull d (opA p) (total (opH q)))).
Proof.
  intros d p q. split.
  - unfold endpoint, star. simpl. reflexivity.
  - unfold aggregate, star. simpl. rewrite (total_app d).
    rewrite (total_pull_list d). reflexivity.
Qed.

Theorem rma_c2_3_congruence : forall d (p p' q q' : op),
  (E0 d p p' -> E0 d q q' -> E0 d (star d p q) (star d p' q'))
  /\ (E1 d p p' -> E1 d q q' -> E1 d (star d p q) (star d p' q'))
  /\ (E2 d p p' -> E2 d q q' -> E2 d (star d p q) (star d p' q')).
Proof.
  intros d p p' q q'. split; [|split].
  - unfold E0, star. simpl. intros HA HB. rewrite HA, HB. reflexivity.
  - unfold E1, star. simpl. intros [HA HS] [HB HR]. split.
    + rewrite HA, HB. reflexivity.
    + rewrite !(total_app d), !(total_pull_list d). rewrite HS, HA, HR. reflexivity.
  - apply star_E2.
Qed.

Lemma sym_entry : forall d H i j, sym d H -> (i < d)%nat -> (j < d)%nat -> H i j == H j i.
Proof. intros d H i j Hs Hi Hj. exact (Hs j i Hj Hi). Qed.

Lemma quad_ee : forall d H i j, sym d H -> (i < d)%nat -> (j < d)%nat ->
  quad d H (vadd (e i) (e j)) == H i i + H j j + 2 * H i j.
Proof.
  intros d H i j Hs Hi Hj. rewrite (quad_vadd_sym d H (e i) (e j) Hs).
  rewrite (quad_e d H i Hi), (quad_e d H j Hj).
  rewrite (dot_e d (mv d H (e j)) i Hi).
  rewrite (mv_e d d H j Hj i Hi). unfold col. reflexivity.
Qed.

Theorem rma_c2_4_form_witness : forall d (H K : mat),
  sym d H -> sym d K ->
  (forall z, In z (Seeds d) -> quad d H z == quad d K z) ->
  meq d d H K.
Proof.
  intros d H K HsH HsK Hq.
  assert (Hdiag : forall i, (i < d)%nat -> H i i == K i i).
  { intros i Hi. rewrite <- (quad_e d H i Hi), <- (quad_e d K i Hi).
    apply Hq. apply Seeds_e. exact Hi. }
  assert (Hup : forall i j, (i < j)%nat -> (j < d)%nat -> H i j == K i j).
  { intros i j Hij Hj.
    pose proof (Hq _ (Seeds_ee d i j Hij Hj)) as E.
    rewrite (quad_ee d H i j HsH ltac:(lia) Hj), (quad_ee d K i j HsK ltac:(lia) Hj) in E.
    rewrite (Hdiag i ltac:(lia)), (Hdiag j Hj) in E.
    setoid_replace (H i j) with ((K i i + K j j + 2 * H i j - (K i i + K j j)) / 2) by field.
    rewrite E. field. }
  intros i j Hi Hj.
  destruct (Nat.lt_trichotomy i j) as [Hlt|[->|Hgt]].
  - apply Hup; assumption.
  - apply Hdiag; assumption.
  - rewrite (sym_entry d H i j HsH Hi Hj), (sym_entry d K i j HsK Hi Hj).
    apply Hup; assumption.
Qed.

Theorem rma_c2_5_operator_witness : forall d (p q : op) m,
  Forall (sym d) (opH p) -> Forall (sym d) (opH q) ->
  length (opH p) = m -> length (opH q) = m ->
  (forall z, In z (Seeds d) ->
     veq d (mv d (opA p) z) (mv d (opA q) z)
     /\ leq (read d (opH p) z) (read d (opH q) z)) ->
  E2 d p q.
Proof.
  intros d [A Hl] [B Kl] m HsH HsK Hm1 Hm2 Hz. simpl in *. split; simpl.
  - intros i j Hi Hj.
    destruct (Hz (e j) (Seeds_e d j Hj)) as [HA _].
    pose proof (HA i Hi) as E.
    rewrite (mv_e d d A j Hj i Hi), (mv_e d d B j Hj i Hi) in E. exact E.
  - assert (Hr : forall z, In z (Seeds d) -> leq (read d Hl z) (read d Kl z)).
    { intros z Hin. apply (Hz z Hin). }
    clear Hz. subst m. revert Kl HsK Hm2 Hr.
    induction Hl as [|H Hl IH]; intros Kl HsK Hm2 Hr; destruct Kl as [|K Kl];
      simpl in Hm2; try discriminate; constructor.
    + inversion HsH; inversion HsK; subst.
      apply rma_c2_4_form_witness; try assumption.
      intros z Hin. specialize (Hr z Hin). simpl in Hr. inversion Hr. assumption.
    + inversion HsH; inversion HsK; subst.
      apply IH; try assumption; [injection Hm2; auto|].
      intros z Hin. specialize (Hr z Hin). simpl in Hr. inversion Hr. assumption.
Qed.

Definition h2 : mat := m2 1 0 0 0.
Definition j2 : mat := m2 0 0 0 1.

Definition c26_p : op := mkOp Iden [h2; j2].
Definition c26_q : op := mkOp Iden [j2; h2].
Definition c26_a : op := mkOp Iden [Ozero].
Definition c26_b : op := mkOp Iden [Iden].

Theorem rma_c2_6_strictness :
  (E1 2 c26_p c26_q /\ ~ E2 2 c26_p c26_q) /\ (E0 2 c26_a c26_b /\ ~ E1 2 c26_a c26_b).
Proof.
  split; split.
  - split; [reflexivity|]. simpl. intros i j Hi Hj. unfold madd. ring.
  - intros [_ H]. simpl in H. inversion H as [|x y l l' Hxy]; subst.
    specialize (Hxy 0%nat 0%nat ltac:(lia) ltac:(lia)). unfold h2, j2, m2 in Hxy.
    vm_compute in Hxy. discriminate Hxy.
  - unfold E0. simpl. reflexivity.
  - intros [_ H]. simpl in H. specialize (H 0%nat 0%nat ltac:(lia) ltac:(lia)).
    unfold madd, Ozero, Iden in H. vm_compute in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C3: coordinate covariance                                       *)
(* ------------------------------------------------------------------ *)

Definition transform (d : nat) (p : op) (S V : mat) : op :=
  mkOp (mmul d (mmul d V (opA p)) S) (pull_list d S (opH p)).

(* S*(V*X) = X when S*V = I_d. *)
Lemma SV_cancel : forall d (S V X : mat),
  meq d d (mmul d S V) Iden -> meq d d (mmul d S (mmul d V X)) X.
Proof.
  intros d S V X HSV. rewrite <- (mmul_assoc d d d d). rewrite HSV. apply mmul_I_l.
Qed.

Lemma SVXS : forall d (S V X : mat),
  meq d d (mmul d S V) Iden -> meq d d (mmul d S (mmul d (mmul d V X) S)) (mmul d X S).
Proof.
  intros d S V X HSV. rewrite <- (mmul_assoc d d d d S (mmul d V X) S).
  apply mmul_compat; [apply SV_cancel; exact HSV|reflexivity].
Qed.

Theorem rma_c3_1_coordinate_action : forall d (S V : mat) (p : op) (w : vec) (T : list Q),
  meq d d (mmul d V S) Iden -> meq d d (mmul d S V) Iden ->
  run_eq d (run d p (mv d S w) T)
           (mv d S (fst (run d (transform d p S V) w T)),
            snd (run d (transform d p S V) w T)).
Proof.
  intros d S V p w T HVS HSV. unfold run, transform. simpl. split; simpl.
  - symmetry.
    transitivity (mv d S (mv d (mmul d V (opA p)) (mv d S w))).
    { apply mv_compat; [reflexivity|]. apply mv_mmul. }
    transitivity (mv d S (mv d V (mv d (opA p) (mv d S w)))).
    { apply mv_compat; [reflexivity|]. apply mv_mmul. }
    transitivity (mv d (mmul d S V) (mv d (opA p) (mv d S w))).
    { symmetry. apply mv_mmul. }
    transitivity (mv d Iden (mv d (opA p) (mv d S w))).
    { apply mv_compat; [exact HSV|reflexivity]. }
    apply mv_I.
  - apply leq_app; [apply leq_refl|]. unfold read, pull_list. rewrite map_map.
    induction (opH p) as [|H Hl IH]; simpl; constructor.
    + symmetry. apply quad_pull.
    + exact IH.
Qed.

Theorem rma_c3_2_coordinate_compose : forall d (S V : mat) (p q : op),
  meq d d (mmul d V S) Iden -> meq d d (mmul d S V) Iden ->
  E2 d (transform d (star d p q) S V)
       (star d (transform d p S V) (transform d q S V)).
Proof.
  intros d S V [A Hl] [B Kl] HVS HSV. unfold transform, star. simpl. split; simpl.
  - symmetry.
    transitivity (mmul d (mmul d V B) (mmul d S (mmul d (mmul d V A) S))).
    { apply mmul_assoc. }
    transitivity (mmul d (mmul d V B) (mmul d A S)).
    { apply mmul_compat; [reflexivity|]. apply SVXS. exact HSV. }
    transitivity (mmul d V (mmul d B (mmul d A S))).
    { apply mmul_assoc. }
    transitivity (mmul d V (mmul d (mmul d B A) S)).
    { apply mmul_compat; [reflexivity|]. symmetry. apply mmul_assoc. }
    symmetry. apply mmul_assoc.
  - rewrite pull_list_app. apply mleq_app; [apply mleq_refl|].
    unfold pull_list. rewrite !map_map. apply mleq_map. intros K _.
    transitivity (pull d (mmul d A S) K).
    { symmetry. apply pull_mmul. }
    transitivity (pull d (mmul d S (mmul d (mmul d V A) S)) K).
    { apply pull_compat; [symmetry; apply SVXS; exact HSV|reflexivity]. }
    apply pull_mmul.
Qed.

Theorem rma_c3_3_coordinate_roundtrip : forall d (S V : mat) (p : op),
  meq d d (mmul d V S) Iden -> meq d d (mmul d S V) Iden ->
  E2 d (transform d (transform d p S V) V S) p.
Proof.
  intros d S V [A Hl] HVS HSV. unfold transform. simpl. split; simpl.
  - transitivity (mmul d (mmul d A S) V).
    { apply mmul_compat; [|reflexivity]. apply SVXS. exact HSV. }
    transitivity (mmul d A (mmul d S V)).
    { apply mmul_assoc. }
    transitivity (mmul d A Iden).
    { apply mmul_compat; [reflexivity|exact HSV]. }
    apply mmul_I_r.
  - unfold pull_list. rewrite map_map. apply mleq_map_id. intros H _.
    transitivity (pull d (mmul d S V) H).
    { symmetry. apply pull_mmul. }
    transitivity (pull d Iden H).
    { apply pull_compat; [exact HSV|reflexivity]. }
    apply pull_Iden.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C4: finite retention ledger                                     *)
(* ------------------------------------------------------------------ *)

(* SUM(i=1,...,n, F_i) for matrices and for rationals. *)
Fixpoint msum1 (n : nat) (F : nat -> mat) : mat :=
  match n with
  | O => Ozero
  | S n' => madd (msum1 n' F) (F (S n'))
  end.
Definition qsum1 (n : nat) (f : nat -> Q) : Q := sum n (fun i => f (S i)).

Lemma total_map_seq : forall d (F : nat -> mat) n,
  meq d d (total (map F (seq 1 n))) (msum1 n F).
Proof.
  intros d F n. induction n as [|n IH].
  - simpl. reflexivity.
  - rewrite seq_snoc, map_app, (total_app d), IH. simpl.
    intros i j _ _. unfold madd, Ozero. ring.
Qed.

Lemma quad_msum1 : forall d (F : nat -> mat) n z,
  quad d (msum1 n F) z == qsum1 n (fun i => quad d (F i) z).
Proof.
  intros d F n z. induction n as [|n IH].
  - simpl. unfold qsum1. simpl. apply quad_Ozero.
  - simpl msum1. rewrite quad_madd, IH. unfold qsum1. simpl. reflexivity.
Qed.

Theorem rma_c4_1_fixed_ledger : forall d (As Hs : nat -> mat) (G : mat) n,
  (forall i, (1 <= i <= n)%nat -> meq d d (Hs i) (msub G (pull d (As i) G))) ->
  meq d d (msum1 n (Jform d As Hs)) (msub G (pull d (Upre d As n) G))
  /\ meq d d (msum1 0 (Jform d As Hs)) Ozero
  /\ meq d d (msub G (pull d (Upre d As 0) G)) Ozero.
Proof.
  intros d As Hs G n Hloc.
  assert (Hempty : meq d d (msub G (pull d (Upre d As 0) G)) Ozero).
  { simpl. rewrite (pull_Iden d G). intros i j _ _. unfold msub, Ozero. ring. }
  split; [|split; [simpl; reflexivity|exact Hempty]].
  induction n as [|n IH].
  - simpl msum1. symmetry. exact Hempty.
  - simpl msum1. rewrite IH by (intros i Hi; apply Hloc; lia).
    unfold Jform. simpl Nat.pred. rewrite (Hloc (S n)) by lia.
    rewrite (pull_msub d). rewrite <- (pull_mmul d (Upre d As n) (As (S n)) G).
    simpl Upre. intros i j _ _. unfold madd, msub. ring.
Qed.

Lemma fold_word_parts : forall d As Hs n,
  meq d d (endpoint (fold d (word_of As Hs n))) (Upre d As n)
  /\ meq d d (aggregate (fold d (word_of As Hs n))) (msum1 n (Jform d As Hs)).
Proof.
  intros d As Hs n.
  destruct (rma_c1_5_word_fold d As Hs n) as [[HA HH] _].
  split.
  - exact HA.
  - unfold aggregate. rewrite (total_m d _ _ HH). simpl. apply total_map_seq.
Qed.

Theorem rma_c4_2_endpoint_aggregate :
  forall d (As1 Hs1 As2 Hs2 : nat -> mat) n1 n2 (G : mat),
  (forall i, (1 <= i <= n1)%nat -> meq d d (Hs1 i) (msub G (pull d (As1 i) G))) ->
  (forall i, (1 <= i <= n2)%nat -> meq d d (Hs2 i) (msub G (pull d (As2 i) G))) ->
  meq d d (endpoint (fold d (word_of As1 Hs1 n1)))
          (endpoint (fold d (word_of As2 Hs2 n2))) ->
  meq d d (aggregate (fold d (word_of As1 Hs1 n1)))
          (aggregate (fold d (word_of As2 Hs2 n2))).
Proof.
  intros d As1 Hs1 As2 Hs2 n1 n2 G H1 H2 HE.
  destruct (fold_word_parts d As1 Hs1 n1) as [E1 A1].
  destruct (fold_word_parts d As2 Hs2 n2) as [E2' A2].
  rewrite A1, A2.
  destruct (rma_c4_1_fixed_ledger d As1 Hs1 G n1 H1) as [L1 _].
  destruct (rma_c4_1_fixed_ledger d As2 Hs2 G n2 H2) as [L2 _].
  rewrite L1, L2.
  assert (HU : meq d d (Upre d As1 n1) (Upre d As2 n2)).
  { rewrite <- E1, <- E2'. exact HE. }
  rewrite HU. reflexivity.
Qed.

(* Work_i = U_i^T*(G_(i+1)-G_i)*U_i. *)
Definition Work (d : nat) (As Gs : nat -> mat) (i : nat) : mat :=
  pull d (Upre d As i) (msub (Gs (S i)) (Gs i)).

Theorem rma_c4_3_variable_ledger : forall d (As Hs Gs : nat -> mat) n,
  (1 <= n)%nat ->
  (forall i, (1 <= i <= n)%nat -> meq d d (Hs i) (msub (Gs i) (pull d (As i) (Gs i)))) ->
  meq d d (msum1 n (Jform d As Hs))
          (madd (msub (Gs 1%nat) (pull d (Upre d As n) (Gs n)))
                (msum1 (n - 1) (Work d As Gs)))
  /\ meq d d (msum1 (1 - 1) (Work d As Gs)) Ozero.
Proof.
  intros d As Hs Gs n Hn Hloc. split; [|simpl; reflexivity].
  destruct n as [|n]; [lia|]. clear Hn.
  induction n as [|n IH].
  - simpl msum1. unfold Jform. simpl Nat.pred. simpl Upre.
    rewrite (pull_Iden d), (Hloc 1%nat) by lia.
    rewrite (pull_compat d (mmul d (As 1%nat) Iden) (As 1%nat) (Gs 1%nat) (Gs 1%nat)
               (mmul_I_r d d (As 1%nat)) (reflexivity _)).
    intros i j _ _. unfold madd, msub, Ozero. ring.
  - change (msum1 (S (S n)) (Jform d As Hs))
      with (madd (msum1 (S n) (Jform d As Hs)) (Jform d As Hs (S (S n)))).
    rewrite IH by (intros i Hi; apply Hloc; lia).
    replace (S (S n) - 1)%nat with (S n) by lia.
    replace (S n - 1)%nat with n by lia.
    change (msum1 (S n) (Work d As Gs)) with (madd (msum1 n (Work d As Gs)) (Work d As Gs (S n))).
    unfold Jform, Work. simpl Nat.pred.
    rewrite (Hloc (S (S n))) by lia.
    rewrite !(pull_msub d).
    rewrite <- (pull_mmul d (Upre d As (S n)) (As (S (S n))) (Gs (S (S n)))).
    change (Upre d As (S (S n))) with (mmul d (As (S (S n))) (Upre d As (S n))).
    intros i j _ _. unfold madd, msub. ring.
Qed.

Theorem rma_c4_4_evaluated_ledger : forall d (As Hs Gs : nat -> mat) n (z : vec),
  (1 <= n)%nat ->
  (forall i, (1 <= i <= n)%nat -> meq d d (Hs i) (msub (Gs i) (pull d (As i) (Gs i)))) ->
  (* E_final + SUM(i=1..n, rho_i) = E_initial + SUM(i=1..n-1, work_i), with
     z_i = U_i*z, rho_i = quad(H_i,z_(i-1)), E_initial = quad(G_1,z),
     E_final = quad(G_n,z_n), work_i = quad(G_(i+1)-G_i,z_i). *)
  quad d (Gs n) (mv d (Upre d As n) z)
    + qsum1 n (fun i => quad d (Hs i) (mv d (Upre d As (Nat.pred i)) z))
  == quad d (Gs 1%nat) z
    + qsum1 (n - 1) (fun i => quad d (msub (Gs (S i)) (Gs i)) (mv d (Upre d As i) z)).
Proof.
  intros d As Hs Gs n z Hn Hloc.
  destruct (rma_c4_3_variable_ledger d As Hs Gs n Hn Hloc) as [L _].
  pose proof (quad_m d _ _ L z z (reflexivity _)) as Q.
  rewrite quad_madd, quad_msub, !quad_msum1 in Q.
  assert (Hr : qsum1 n (fun i => quad d (Jform d As Hs i) z)
               == qsum1 n (fun i => quad d (Hs i) (mv d (Upre d As (Nat.pred i)) z))).
  { unfold qsum1. apply sum_ext. intros i _. unfold Jform. apply quad_pull. }
  assert (Hw : qsum1 (n - 1) (fun i => quad d (Work d As Gs i) z)
               == qsum1 (n - 1) (fun i => quad d (msub (Gs (S i)) (Gs i)) (mv d (Upre d As i) z))).
  { unfold qsum1. apply sum_ext. intros i _. unfold Work. apply quad_pull. }
  rewrite Hr, Hw, quad_pull in Q.
  rewrite Q. ring.
Qed.
