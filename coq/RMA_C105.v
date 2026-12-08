(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check, addendum C10.5 (docs/STATEMENTS_C10_5.md):
   restricted adaptive-field closure, items RMA-C10.5a .. RMA-C10.5i.
   Definitions D105.1-D105.5 are built on the coq/ base carrier
   (vec, mat, mmul, mv, quad, read, pull, Nres, pdp); no matrix type is
   redefined.  Every scalar is an exact rational (Q).
   Scope: only the RESTRICTED representation is formalized.  The full
   IFP factorization (O-IFP-BRIDGE) is OPEN and is not stated here.
   Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M01_Scalar RMA_M02_Compose
  RMA_M03_Adaptive RMA_M04_Readout.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* D105.2: three-symbol readout, mode fold                             *)
(* ------------------------------------------------------------------ *)

(* sig(x) = 0 if x<0, 1 if x=0, 2 if x>0. *)
Definition sgn3 (x : Q) : nat :=
  if Qle_bool 0 x then (if Qeq_bool x 0 then 1%nat else 2%nat) else 0%nat.

Lemma Qle_bool_m : forall x y, x == y -> Qle_bool 0 x = Qle_bool 0 y.
Proof.
  intros x y H. destruct (Qle_bool 0 x) eqn:E1; destruct (Qle_bool 0 y) eqn:E2; auto.
  - apply Qle_bool_iff in E1. rewrite H in E1. apply Qle_bool_iff in E1. congruence.
  - apply Qle_bool_iff in E2. rewrite <- H in E2. apply Qle_bool_iff in E2. congruence.
Qed.

Lemma Qeq_bool_m : forall x y, x == y -> Qeq_bool x 0 = Qeq_bool y 0.
Proof.
  intros x y H. destruct (Qeq_bool x 0) eqn:E1; destruct (Qeq_bool y 0) eqn:E2; auto.
  - apply Qeq_bool_iff in E1. rewrite H in E1. apply Qeq_bool_iff in E1. congruence.
  - apply Qeq_bool_iff in E2. rewrite <- H in E2. apply Qeq_bool_iff in E2. congruence.
Qed.

Lemma sgn3_m : forall x y, x == y -> sgn3 x = sgn3 y.
Proof. intros x y H. unfold sgn3. rewrite (Qle_bool_m x y H), (Qeq_bool_m x y H). reflexivity. Qed.

Lemma sgn3_lt3 : forall x, (sgn3 x < 3)%nat.
Proof. intros x. unfold sgn3. destruct (Qle_bool 0 x), (Qeq_bool x 0); lia. Qed.

Lemma sgn3_pos : forall x, sgn3 x = 2%nat <-> 0 < x.
Proof.
  intros x. unfold sgn3. destruct (Qle_bool 0 x) eqn:E1; destruct (Qeq_bool x 0) eqn:E2.
  - apply Qeq_bool_iff in E2. split; [discriminate|]. intros Hx. rewrite E2 in Hx.
    exfalso. apply (Qlt_irrefl 0). exact Hx.
  - apply Qle_bool_iff in E1. split; [intros _|reflexivity].
    apply Qle_lteq in E1. destruct E1 as [E1|E1]; [exact E1|].
    exfalso. assert (Hx : x == 0) by (symmetry; exact E1).
    apply Qeq_bool_iff in Hx. congruence.
  - split; [discriminate|]. intros Hx. apply Qlt_le_weak in Hx.
    apply Qle_bool_iff in Hx. congruence.
  - split; [discriminate|]. intros Hx. apply Qlt_le_weak in Hx.
    apply Qle_bool_iff in Hx. congruence.
Qed.

(* advance(a,[]) = a ; advance(a,x::xs) = advance(delta[a,sig(x)],xs). *)
Fixpoint advance (delta : nat -> nat -> nat) (a : nat) (l : list Q) : nat :=
  match l with
  | [] => a
  | x :: xs => advance delta (delta a (sgn3 x)) xs
  end.

Definition mode (delta : nat -> nat -> nat) (m0 : nat) (T : list Q) : nat :=
  advance delta m0 T.

Lemma advance_app : forall delta a U V,
  advance delta a (U ++ V) = advance delta (advance delta a U) V.
Proof. intros delta a U. revert a. induction U as [|x U IH]; intros a V; simpl; auto. Qed.

Lemma advance_leq : forall delta a l1 l2, leq l1 l2 -> advance delta a l1 = advance delta a l2.
Proof.
  intros delta a l1 l2 H. revert a. induction H as [|x y l1 l2 Hxy H IH]; intros a; simpl.
  - reflexivity.
  - rewrite (sgn3_m x y Hxy). apply IH.
Qed.

Lemma advance_range : forall m delta a l,
  (forall a s, (a < m)%nat -> (s < 3)%nat -> (delta a s < m)%nat) ->
  (a < m)%nat -> (advance delta a l < m)%nat.
Proof.
  intros m delta a l Hd. revert a. induction l as [|x l IH]; intros a Ha; simpl.
  - exact Ha.
  - apply IH. apply Hd; [exact Ha|apply sgn3_lt3].
Qed.

(* ------------------------------------------------------------------ *)
(* D105.1-D105.4: the supplied finite family                           *)
(* ------------------------------------------------------------------ *)

(* A_k, H_k (k in Idx(b)); C_a in Mat(o_a,d), K_a (a in Idx(m));
   delta, beta, m0.  Lists carry h_k = length(H_k), length(K_a). *)
Record fam := mkFam {
  fA : nat -> mat;
  fH : nat -> list mat;
  fC : nat -> mat;
  fo : nat -> nat;
  fK : nat -> list mat;
  fdelta : nat -> nat -> nat;
  fbeta : nat -> nat -> nat;
  fm0 : nat }.

(* Every carrier condition of D105.1-D105.4:
   d>=1, b>=1, m>=1, c>=1 (r>=0 is free); m0 in Idx(m);
   delta : Idx(m) x Idx(3) -> Idx(m); beta : Idx(m) x Idx(c) -> Idx(b);
   H_(k,i) in Sym(d); K_(a,i) in Sym(d). *)
Definition carrier (d b m c : nat) (F : fam) : Prop :=
  (1 <= d)%nat /\ (1 <= b)%nat /\ (1 <= m)%nat /\ (1 <= c)%nat
  /\ (fm0 F < m)%nat
  /\ (forall a s, (a < m)%nat -> (s < 3)%nat -> (fdelta F a s < m)%nat)
  /\ (forall a j, (a < m)%nat -> (j < c)%nat -> (fbeta F a j < b)%nat)
  /\ (forall k, (k < b)%nat -> Forall (sym d) (fH F k))
  /\ (forall a, (a < m)%nat -> Forall (sym d) (fK F a)).

Definition fmode (F : fam) (T : list Q) : nat := mode (fdelta F) (fm0 F) T.

(* F_restricted(z,T,j) = (A_k*z, T ++ read(H_k,z)), k = beta[mode(T),j]. *)
Definition Fr (d : nat) (F : fam) (z : vec) (T : list Q) (j : nat) : vec * list Q :=
  let k := fbeta F (fmode F T) j in
  (mv d (fA F k) z, T ++ read d (fH F k) z).

(* obs(z,a) = (C_a*z, read(K_a,z)). *)
Definition obs (d : nat) (F : fam) (z : vec) (a : nat) : vec * list Q :=
  (mv d (fC F a) z, read d (fK F a) z).

(* D105.3: q(z,T) = (P*z, mode(T), T); image_member(y) iff P*D*y = y. *)
Definition qmap (d : nat) (P : mat) (F : fam) (z : vec) (T : list Q) : vec * nat * list Q :=
  (mv d P z, fmode F T, T).

Definition image_member (d r : nat) (P D : mat) (y : vec) : Prop :=
  veq r (mv d P (mv r D y)) y.

(* D105.5 admission conditions, N = I_d - D*P (Nres). *)
Definition SUCC (d r : nat) (P D A : mat) : Prop :=
  meq r d (mmul d (mmul d P A) (Nres r P D)) Ozero.
Definition APP (d r : nat) (P D H : mat) : Prop :=
  meq d d (mmul d H (Nres r P D)) Ozero.
Definition LIN (d r o : nat) (P D C : mat) : Prop :=
  meq o d (mmul d C (Nres r P D)) Ozero.

Definition admitted (d r b m : nat) (P D : mat) (F : fam) : Prop :=
  pdp r d P D
  /\ (forall k, (k < b)%nat -> SUCC d r P D (fA F k))
  /\ (forall k, (k < b)%nat -> Forall (APP d r P D) (fH F k))
  /\ (forall a, (a < m)%nat -> LIN d r (fo F a) P D (fC F a))
  /\ (forall a, (a < m)%nat -> Forall (APP d r P D) (fK F a)).

(* Reduced matrices: Abar = P*A*D, Hbar = D^T*H*D, Cbar = C*D. *)
Definition Abar (d : nat) (P D A : mat) : mat := mmul d (mmul d P A) D.
Definition Hbar (d : nat) (D : mat) (Hl : list mat) : list mat := map (pull d D) Hl.
Definition Cbar (d : nat) (C D : mat) : mat := mmul d C D.

Record redfam := mkRed {
  rA : nat -> mat;
  rH : nat -> list mat;
  rC : nat -> mat;
  rK : nat -> list mat;
  rdelta : nat -> nat -> nat;
  rbeta : nat -> nat -> nat;
  rm0 : nat }.

Definition reduce (d : nat) (P D : mat) (F : fam) : redfam :=
  mkRed (fun k => Abar d P D (fA F k)) (fun k => Hbar d D (fH F k))
        (fun a => Cbar d (fC F a) D) (fun a => Hbar d D (fK F a))
        (fdelta F) (fbeta F) (fm0 F).

(* Fbar(y,a,T,j) = (Abar_k*y, advance(a,vbar), T ++ vbar),
   k = beta[a,j], vbar = read(Hbar_k,y) over dimension r. *)
Definition Fbar (r : nat) (R : redfam) (y : vec) (a : nat) (U : list Q) (j : nat)
  : vec * nat * list Q :=
  let k := rbeta R a j in
  let vb := read r (rH R k) y in
  (mv r (rA R k) y, advance (rdelta R) a vb, U ++ vb).

Definition obsbar (r : nat) (R : redfam) (y : vec) (a : nat) : vec * list Q :=
  (mv r (rC R a) y, read r (rK R a) y).

(* Rational entrywise equality of pairs and triples (D01). *)
Definition obs_eq (o : nat) (x y : vec * list Q) : Prop :=
  veq o (fst x) (fst y) /\ leq (snd x) (snd y).
Definition triple_eq (r : nat) (x y : vec * nat * list Q) : Prop :=
  veq r (fst (fst x)) (fst (fst y)) /\ snd (fst x) = snd (fst y) /\ leq (snd x) (snd y).

(* ------------------------------------------------------------------ *)
(* RMA-C10.5a: history-mode fold and cache invariant                   *)
(* ------------------------------------------------------------------ *)

Theorem rma_c10_5a_mode_append : forall (d m : nat) (F : fam) (a : nat) (U V : list Q),
  (fm0 F < m)%nat ->
  (forall a s, (a < m)%nat -> (s < 3)%nat -> (fdelta F a s < m)%nat) ->
  (a < m)%nat ->
  advance (fdelta F) a (U ++ V) = advance (fdelta F) (advance (fdelta F) a U) V
  /\ fmode F (U ++ V) = advance (fdelta F) (fmode F U) V
  /\ (advance (fdelta F) a U < m)%nat
  /\ (fmode F U < m)%nat
  /\ (forall z T j, a = fmode F T ->
        snd (Fr d F z T j) = T ++ read d (fH F (fbeta F a j)) z
        /\ advance (fdelta F) a (read d (fH F (fbeta F a j)) z)
           = fmode F (snd (Fr d F z T j))).
Proof.
  intros d m F a U V Hm0 Hd Ha.
  split; [apply advance_app|]. split; [apply advance_app|].
  split; [apply (advance_range m); assumption|].
  split; [apply (advance_range m); assumption|].
  intros z T j HaT. subst a. split; [reflexivity|].
  unfold Fr, fmode, mode. cbn [snd]. symmetry. apply advance_app.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10.5b: successor intertwining and image invariance            *)
(* ------------------------------------------------------------------ *)

Lemma image_m : forall d r P D y y', veq r y y' ->
  image_member d r P D y -> image_member d r P D y'.
Proof.
  intros d r P D y y' Hy Hi. unfold image_member in *.
  rewrite <- Hy at 2. rewrite <- Hi.
  apply mv_compat; [reflexivity|]. apply mv_compat; [reflexivity|]. symmetry. exact Hy.
Qed.

Lemma image_P : forall d r P D w, pdp r d P D -> image_member d r P D (mv d P w).
Proof.
  intros d r P D w Hp. unfold image_member.
  rewrite <- (mv_mmul r d r P D (mv d P w)).
  rewrite <- (mv_mmul r r d (mmul d P D) P w).
  apply mv_compat; [exact Hp|reflexivity].
Qed.

Lemma succ_expand : forall d r P D X,
  meq r d (mmul d X (Nres r P D)) (msub X (mmul r (mmul d X D) P)).
Proof.
  intros d r P D X. unfold Nres.
  rewrite (mmul_msub_r r d d X Iden (mmul r D P)).
  rewrite (mmul_I_r r d X). rewrite <- (mmul_assoc r d d r X D P). reflexivity.
Qed.

Lemma Abar_mv : forall d r P D A y,
  veq r (mv r (Abar d P D A) y) (mv d P (mv d A (mv r D y))).
Proof.
  intros d r P D A y. unfold Abar.
  rewrite (mv_mmul r d r (mmul d P A) D y). apply mv_mmul.
Qed.

Theorem rma_c10_5b_successor : forall d r (P D A : mat),
  pdp r d P D ->
  (SUCC d r P D A <-> meq r d (mmul d P A) (mmul r (Abar d P D A) P))
  /\ (SUCC d r P D A ->
      meq r d (mmul d P (Nres r P D)) Ozero
      /\ meq r d (mmul d P A) (mmul r (Abar d P D A) P)
      /\ (forall z, veq r (mv d P (mv d A z)) (mv r (Abar d P D A) (mv d P z)))
      /\ (forall z, image_member d r P D (mv d P z))
      /\ (forall y, image_member d r P D (mv r (Abar d P D A) y))).
Proof.
  intros d r P D A Hp.
  assert (Hiff : SUCC d r P D A <-> meq r d (mmul d P A) (mmul r (Abar d P D A) P)).
  { unfold SUCC. rewrite (succ_expand d r P D (mmul d P A)). unfold Abar. split.
    - intros H i j Hi Hj. specialize (H i j Hi Hj). unfold msub, Ozero in H.
      setoid_replace (mmul d P A i j)
        with ((mmul d P A i j - mmul r (mmul d (mmul d P A) D) P i j)
              + mmul r (mmul d (mmul d P A) D) P i j) by ring.
      rewrite H. ring.
    - intros H i j Hi Hj. unfold msub, Ozero. rewrite (H i j Hi Hj). ring. }
  split; [exact Hiff|]. intros Hs.
  pose proof (proj1 Hiff Hs) as Hint.
  split; [apply PN_zero; exact Hp|]. split; [exact Hint|]. split; [|split].
  - intros z. rewrite <- (mv_mmul r d d P A z).
    rewrite (mv_compat r d _ _ z z Hint (reflexivity _)).
    apply mv_mmul.
  - intros z. apply image_P; exact Hp.
  - intros y. apply (image_m d r P D (mv d P (mv d A (mv r D y)))).
    + symmetry. apply Abar_mv.
    + apply image_P; exact Hp.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10.5c: ordered append and observation reconstruction          *)
(* ------------------------------------------------------------------ *)

Lemma pull_entry : forall d (D H : mat) i j,
  pull d D H i j == sum d (fun k => sum d (fun l => D k i * H k l * D l j)).
Proof.
  intros d D H i j. unfold pull, mmul, tr.
  transitivity (sum d (fun l => sum d (fun k => D k i * H k l * D l j))).
  { apply sum_ext. intros l _. rewrite <- sum_scal_r. apply sum_ext. intros; reflexivity. }
  apply sum_swap.
Qed.

Lemma sym_pull_rect : forall d r (D H : mat), sym d H -> sym r (pull d D H).
Proof.
  intros d r D H Hs i j Hi Hj. unfold tr. rewrite !pull_entry.
  rewrite (sum_swap d d (fun k l => D k j * H k l * D l i)).
  apply sum_ext. intros k Hk. apply sum_ext. intros l Hl.
  rewrite (sym_entry d H l k Hs Hl Hk). ring.
Qed.

Lemma lin_decode : forall d r o (P D C : mat) z,
  pdp r d P D -> LIN d r o P D C ->
  veq o (mv d C z) (mv r (Cbar d C D) (mv d P z)).
Proof.
  intros d r o P D C z Hp HL. unfold Cbar.
  rewrite (mv_mmul o d r C D (mv d P z)).
  rewrite (mv_compat o d C C z _ (reflexivity _)
             (proj2 (proj2 (rma_c5_1_residual_certificate r d P D Hp)) z)).
  rewrite (mv_vadd o d C).
  rewrite <- (mv_mmul o d d C (Nres r P D) z).
  rewrite (mv_compat o d _ _ z z HL (reflexivity _)).
  rewrite (mv_Ozero o d z).
  rewrite (mv_mmul d r d D P z).
  intros i _. unfold vadd, vzero. ring.
Qed.

Lemma read_decode : forall d r (P D : mat) Hl z,
  Forall (sym d) Hl -> pdp r d P D -> Forall (APP d r P D) Hl ->
  leq (read d Hl z) (read r (Hbar d D Hl) (mv d P z)).
Proof.
  intros d r P D Hl z Hs Hp HA. unfold Hbar, read. rewrite map_map.
  apply rma_c5_5_ordered_decoder; assumption.
Qed.

Theorem rma_c10_5c_readout : forall d r (P D : mat) (Hk : list mat) (C : mat) (o : nat)
    (Ka : list mat) (z : vec),
  Forall (sym d) Hk -> Forall (sym d) Ka ->
  pdp r d P D ->
  Forall (APP d r P D) Hk ->
  LIN d r o P D C ->
  Forall (APP d r P D) Ka ->
  Forall (sym r) (Hbar d D Hk)
  /\ Forall (sym r) (Hbar d D Ka)
  /\ leq (read d Hk z) (read r (Hbar d D Hk) (mv d P z))
  /\ length (read d Hk z) = length (read r (Hbar d D Hk) (mv d P z))
  /\ veq o (mv d C z) (mv r (Cbar d C D) (mv d P z))
  /\ leq (read d Ka z) (read r (Hbar d D Ka) (mv d P z)).
Proof.
  intros d r P D Hk C o Ka z HsH HsK Hp HAH HL HAK.
  assert (Hsym : forall l, Forall (sym d) l -> Forall (sym r) (Hbar d D l)).
  { intros l Hl. unfold Hbar. apply Forall_map.
    eapply Forall_impl; [|exact Hl]. intros H HH. apply sym_pull_rect; exact HH. }
  split; [apply Hsym; exact HsH|]. split; [apply Hsym; exact HsK|].
  split; [apply read_decode; assumption|].
  split; [rewrite !read_length; unfold Hbar; rewrite length_map; reflexivity|].
  split; [apply lin_decode; assumption|].
  apply read_decode; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10.5d: restricted commuting successor and readout certificate *)
(* ------------------------------------------------------------------ *)

Lemma Fr_fst : forall d F z T j,
  fst (Fr d F z T j) = mv d (fA F (fbeta F (fmode F T) j)) z.
Proof. reflexivity. Qed.
Lemma Fr_snd : forall d F z T j,
  snd (Fr d F z T j) = T ++ read d (fH F (fbeta F (fmode F T) j)) z.
Proof. reflexivity. Qed.
Lemma Fbar_y : forall d r P D F y a U j,
  fst (fst (Fbar r (reduce d P D F) y a U j)) = mv r (Abar d P D (fA F (fbeta F a j))) y.
Proof. reflexivity. Qed.
Lemma Fbar_a : forall d r P D F y a U j,
  snd (fst (Fbar r (reduce d P D F) y a U j))
  = advance (fdelta F) a (read r (Hbar d D (fH F (fbeta F a j))) y).
Proof. reflexivity. Qed.
Lemma Fbar_U : forall d r P D F y a U j,
  snd (Fbar r (reduce d P D F) y a U j) = U ++ read r (Hbar d D (fH F (fbeta F a j))) y.
Proof. reflexivity. Qed.

Lemma carrier_mode : forall d b m c F T, carrier d b m c F -> (fmode F T < m)%nat.
Proof.
  intros d b m c F T (_ & _ & _ & _ & Hm0 & Hd & _). unfold fmode, mode.
  apply (advance_range m); assumption.
Qed.

(* The statement of C10.5d for supplied z, T, j:
   q(F_restricted(z,T,j)) = Fbar(q(z,T),j) (triple, entrywise),
   obs(z,mode(T)) = obsbar(P*z,mode(T)),
   equal branch index beta[mode(T),j] on both sides,
   equal ordered appended record lists. *)
Definition commute_stmt (d r : nat) (P D : mat) (F : fam) (z : vec) (T : list Q) (j : nat)
  : Prop :=
  triple_eq r (qmap d P F (fst (Fr d F z T j)) (snd (Fr d F z T j)))
              (Fbar r (reduce d P D F) (mv d P z) (fmode F T) T j)
  /\ obs_eq (fo F (fmode F T)) (obs d F z (fmode F T))
            (obsbar r (reduce d P D F) (mv d P z) (fmode F T))
  /\ fbeta F (fmode F T) j = rbeta (reduce d P D F) (fmode F T) j
  /\ leq (read d (fH F (fbeta F (fmode F T) j)) z)
         (read r (rH (reduce d P D F) (rbeta (reduce d P D F) (fmode F T) j)) (mv d P z)).

Lemma obs_decode : forall d r b m c P D F z a,
  carrier d b m c F -> admitted d r b m P D F -> (a < m)%nat ->
  obs_eq (fo F a) (obs d F z a) (obsbar r (reduce d P D F) (mv d P z) a).
Proof.
  intros d r b m c P D F z a Hc Ha Ham.
  destruct Hc as (_ & _ & _ & _ & _ & _ & _ & _ & HsK).
  destruct Ha as (Hp & _ & _ & HL & HQ).
  split.
  - apply lin_decode; [exact Hp|apply HL; exact Ham].
  - apply read_decode; [apply HsK; exact Ham|exact Hp|apply HQ; exact Ham].
Qed.

Theorem rma_c10_5d_commute : forall d r b m c (P D : mat) (F : fam) (z : vec) (T : list Q) j,
  carrier d b m c F ->
  admitted d r b m P D F ->
  (j < c)%nat ->
  commute_stmt d r P D F z T j.
Proof.
  intros d r b m c P D F z T j Hc Ha Hj.
  pose proof (carrier_mode d b m c F T Hc) as Ham.
  set (a := fmode F T) in *.
  assert (Hk : (fbeta F a j < b)%nat).
  { destruct Hc as (_ & _ & _ & _ & _ & _ & Hb & _). apply Hb; assumption. }
  set (k := fbeta F a j) in *.
  pose proof Hc as Hc'. destruct Hc' as (_ & _ & _ & _ & _ & _ & _ & HsH & _).
  pose proof Ha as Ha'. destruct Ha' as (Hp & HS & HA & _ & _).
  assert (Hread : leq (read d (fH F k) z) (read r (Hbar d D (fH F k)) (mv d P z))).
  { apply read_decode; [apply HsH; exact Hk|exact Hp|apply HA; exact Hk]. }
  unfold commute_stmt. fold a. split; [|split; [|split]].
  - unfold triple_eq, qmap. cbn [fst snd].
    rewrite Fr_fst, Fr_snd, Fbar_y, Fbar_a, Fbar_U. fold a. fold k.
    split; [|split].
    + exact (proj1 (proj2 (proj2 ((proj2 (rma_c10_5b_successor d r P D (fA F k) Hp)) (HS k Hk)))) z).
    + unfold fmode, mode. rewrite advance_app. fold (mode (fdelta F) (fm0 F) T).
      fold (fmode F T). fold a. apply advance_leq. exact Hread.
    + apply leq_app; [apply leq_refl|exact Hread].
  - apply (obs_decode d r b m c); assumption.
  - reflexivity.
  - exact Hread.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10.5e: finite-horizon adaptive replay                          *)
(* ------------------------------------------------------------------ *)

Fixpoint exec_full (d : nat) (F : fam) (J : list nat) (z : vec) (T : list Q) : vec * list Q :=
  match J with
  | [] => (z, T)
  | j :: J' => exec_full d F J' (fst (Fr d F z T j)) (snd (Fr d F z T j))
  end.

Fixpoint exec_red (r : nat) (R : redfam) (J : list nat) (y : vec) (a : nat) (U : list Q)
  : vec * nat * list Q :=
  match J with
  | [] => (y, a, U)
  | j :: J' => exec_red r R J' (fst (fst (Fbar r R y a U j)))
                 (snd (fst (Fbar r R y a U j))) (snd (Fbar r R y a U j))
  end.

(* Invariant at a prefix. *)
Definition Inv (d r : nat) (P D : mat) (F : fam) (z : vec) (T : list Q)
  (y : vec) (a : nat) (U : list Q) : Prop :=
  veq r y (mv d P z) /\ a = fmode F T /\ leq U T /\ image_member d r P D y.

Lemma Inv_step : forall d r b m c P D F z T y a U j,
  carrier d b m c F -> admitted d r b m P D F -> (j < c)%nat ->
  Inv d r P D F z T y a U ->
  Inv d r P D F (fst (Fr d F z T j)) (snd (Fr d F z T j))
    (fst (fst (Fbar r (reduce d P D F) y a U j)))
    (snd (fst (Fbar r (reduce d P D F) y a U j)))
    (snd (Fbar r (reduce d P D F) y a U j)).
Proof.
  intros d r b m c P D F z T y a U j Hc Ha Hj (Hy & HaT & HU & Him).
  subst a.
  destruct (rma_c10_5d_commute d r b m c P D F z T j Hc Ha Hj) as [(H1 & H2 & H3) _].
  unfold qmap in H1, H2, H3. cbn [fst snd] in H1, H2, H3.
  assert (Hk : (fbeta F (fmode F T) j < b)%nat).
  { pose proof (carrier_mode d b m c F T Hc) as Hm.
    destruct Hc as (_ & _ & _ & _ & _ & _ & Hb & _). apply Hb; [exact Hm|exact Hj]. }
  assert (Hrd : leq (read r (Hbar d D (fH F (fbeta F (fmode F T) j))) y)
                    (read r (Hbar d D (fH F (fbeta F (fmode F T) j))) (mv d P z))).
  { apply read_m; [apply mleq_refl|exact Hy]. }
  rewrite Fbar_y, Fbar_a, Fbar_U in *.
  split; [|split; [|split]].
  - transitivity (mv r (Abar d P D (fA F (fbeta F (fmode F T) j))) (mv d P z)).
    + apply mv_compat; [reflexivity|exact Hy].
    + symmetry. exact H1.
  - rewrite H2. apply advance_leq. exact Hrd.
  - eapply leq_trans; [|apply leq_sym; exact H3]. apply leq_app; [exact HU|exact Hrd].
  - destruct Ha as (Hp & HS & _).
    apply (proj2 (proj2 (proj2 (proj2 ((proj2 (rma_c10_5b_successor d r P D _ Hp))
             (HS _ Hk)))))).
Qed.

Lemma Inv_exec : forall d r b m c P D F J z T y a U,
  carrier d b m c F -> admitted d r b m P D F ->
  (forall j, In j J -> (j < c)%nat) ->
  Inv d r P D F z T y a U ->
  Inv d r P D F (fst (exec_full d F J z T)) (snd (exec_full d F J z T))
    (fst (fst (exec_red r (reduce d P D F) J y a U)))
    (snd (fst (exec_red r (reduce d P D F) J y a U)))
    (snd (exec_red r (reduce d P D F) J y a U)).
Proof.
  intros d r b m c P D F J. induction J as [|j J IH]; intros z T y a U Hc Ha HJ HI.
  - exact HI.
  - simpl. apply IH; [exact Hc|exact Ha| |].
    + intros j' Hj'. apply HJ. right. exact Hj'.
    + apply (Inv_step d r b m c); [exact Hc|exact Ha|apply HJ; left; reflexivity|exact HI].
Qed.

Lemma exec_full_prefix : forall d F J z T, exists s, snd (exec_full d F J z T) = T ++ s.
Proof.
  intros d F J. induction J as [|j J IH]; intros z T.
  - exists []. simpl. rewrite app_nil_r. reflexivity.
  - destruct (IH (fst (Fr d F z T j)) (snd (Fr d F z T j))) as [s Hs].
    change (exec_full d F (j :: J) z T)
      with (exec_full d F J (fst (Fr d F z T j)) (snd (Fr d F z T j))).
    rewrite Hs, Fr_snd. eexists. rewrite <- app_assoc. reflexivity.
Qed.

Lemma exec_red_prefix : forall r R J y a U, exists s, snd (exec_red r R J y a U) = U ++ s.
Proof.
  intros r R J. induction J as [|j J IH]; intros y a U.
  - exists []. simpl. rewrite app_nil_r. reflexivity.
  - destruct (IH (fst (fst (Fbar r R y a U j))) (snd (fst (Fbar r R y a U j)))
                       (snd (Fbar r R y a U j))) as [s Hs].
    change (exec_red r R (j :: J) y a U) with (exec_red r R J (fst (fst (Fbar r R y a U j)))
                 (snd (fst (Fbar r R y a U j))) (snd (Fbar r R y a U j))).
    rewrite Hs. unfold Fbar. cbn [snd]. eexists. rewrite <- app_assoc. reflexivity.
Qed.

Lemma firstn_prefix : forall (T s : list Q), firstn (length T) (T ++ s) = T.
Proof.
  intros T s. rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. apply app_nil_r.
Qed.

(* The statement of C10.5e: for each prefix i in [0,...,L] of the supplied
   context list J (L = length J), with full prefix (z_i,T_i) and reduced
   prefix (y_i,a_i,U_i) started from q(z0,T0). *)
Definition horizon_stmt (d r : nat) (P D : mat) (F : fam) (z0 : vec) (T0 : list Q)
  (J : list nat) : Prop :=
  forall i, (i <= length J)%nat ->
    let zi := fst (exec_full d F (firstn i J) z0 T0) in
    let Ti := snd (exec_full d F (firstn i J) z0 T0) in
    let red := exec_red r (reduce d P D F) (firstn i J) (mv d P z0) (fmode F T0) T0 in
    let yi := fst (fst red) in
    let ai := snd (fst red) in
    let Ui := snd red in
    veq r yi (mv d P zi)
    /\ ai = fmode F Ti
    /\ leq Ui Ti
    /\ image_member d r P D yi
    /\ obs_eq (fo F (fmode F Ti)) (obs d F zi (fmode F Ti)) (obsbar r (reduce d P D F) yi ai)
    /\ firstn (length T0) Ui = T0
    /\ firstn (length T0) Ti = T0
    /\ ((i < length J)%nat ->
        fbeta F (fmode F Ti) (nth i J 0%nat) = rbeta (reduce d P D F) ai (nth i J 0%nat)
        /\ leq (read d (fH F (fbeta F (fmode F Ti) (nth i J 0%nat))) zi)
               (read r (rH (reduce d P D F) (rbeta (reduce d P D F) ai (nth i J 0%nat))) yi)).

Theorem rma_c10_5e_horizon : forall d r b m c (P D : mat) (F : fam) (z0 : vec) (T0 : list Q)
    (J : list nat),
  carrier d b m c F ->
  admitted d r b m P D F ->
  (forall j, In j J -> (j < c)%nat) ->
  horizon_stmt d r P D F z0 T0 J.
Proof.
  intros d r b m c P D F z0 T0 J Hc Ha HJ i Hi. cbv zeta.
  assert (HJi : forall j, In j (firstn i J) -> (j < c)%nat).
  { intros j Hj. apply HJ. rewrite <- (firstn_skipn i J). apply in_or_app. left. exact Hj. }
  assert (H0 : Inv d r P D F z0 T0 (mv d P z0) (fmode F T0) T0).
  { split; [reflexivity|]. split; [reflexivity|]. split; [apply leq_refl|].
    apply image_P. destruct Ha as [Hp _]. exact Hp. }
  destruct (Inv_exec d r b m c P D F (firstn i J) z0 T0 _ _ _ Hc Ha HJi H0)
    as (Hy & HaT & HU & Him).
  set (zi := fst (exec_full d F (firstn i J) z0 T0)) in *.
  set (Ti := snd (exec_full d F (firstn i J) z0 T0)) in *.
  set (red := exec_red r (reduce d P D F) (firstn i J) (mv d P z0) (fmode F T0) T0) in *.
  pose proof (carrier_mode d b m c F Ti Hc) as Ham.
  split; [exact Hy|]. split; [exact HaT|]. split; [exact HU|]. split; [exact Him|].
  split; [|split; [|split]].
  - destruct (obs_decode d r b m c P D F zi (fmode F Ti) Hc Ha Ham) as [O1 O2].
    rewrite <- HaT in O1, O2 |- *. split.
    + rewrite O1. apply mv_compat; [reflexivity|symmetry; exact Hy].
    + eapply leq_trans; [exact O2|]. apply read_m; [apply mleq_refl|symmetry; exact Hy].
  - destruct (exec_red_prefix r (reduce d P D F) (firstn i J) (mv d P z0) (fmode F T0) T0)
      as [s Hs]. unfold red. rewrite Hs. apply firstn_prefix.
  - destruct (exec_full_prefix d F (firstn i J) z0 T0) as [s Hs].
    unfold Ti. rewrite Hs. apply firstn_prefix.
  - intros HiL. rewrite HaT. split; [reflexivity|].
    assert (Hjc : (nth i J 0%nat < c)%nat) by (apply HJ; apply nth_In; exact HiL).
    destruct (rma_c10_5d_commute d r b m c P D F zi Ti (nth i J 0%nat) Hc Ha Hjc)
      as (_ & _ & _ & Hrd).
    eapply leq_trans; [exact Hrd|]. apply read_m; [apply mleq_refl|symmetry; exact Hy].
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10.5f: finite refusal certificates on admissible input fibers *)
(* ------------------------------------------------------------------ *)

(* Pair(j0) = [(0_d,w_j0)] ++ [(e_i,e_i+w_j0) for i in Idx(d)], w_j0 = col j0 of N. *)
Definition Pair (d : nat) (N : mat) (j0 : nat) : list (vec * vec) :=
  (vzero, col N j0) :: map (fun i => (e i, vadd (e i) (col N j0))) (seq 0 d).

(* A witness pair (x,x') refuses a required output `out` when x and x'
   have equal P-readout (hence identical q_work = (P*x, mode(T)) and the
   same prior Tape T and context j), the required outputs differ, and
   no deterministic reduced rule G on the retained triple and context
   (a function of the rational entries of its Vec(r) argument, D01)
   reproduces the required output on both inputs. *)
Definition refuses {Out : Type} (eqo : Out -> Out -> Prop) (d r : nat) (P : mat)
  (out : vec -> Out) (x x' : vec) (a : nat) (T : list Q) (j : nat) : Prop :=
  veq r (mv d P x) (mv d P x')
  /\ ~ eqo (out x) (out x')
  /\ (forall G : vec -> nat -> list Q -> nat -> Out,
        (forall u v, veq r u v -> eqo (G u a T j) (G v a T j)) ->
        ~ (eqo (G (mv d P x) a T j) (out x) /\ eqo (G (mv d P x') a T j) (out x'))).

Lemma refuses_intro : forall {Out : Type} (eqo : Out -> Out -> Prop) (HE : Equivalence eqo)
    d r P out x x' a T j,
  veq r (mv d P x) (mv d P x') -> ~ eqo (out x) (out x') ->
  refuses eqo d r P out x x' a T j.
Proof.
  intros Out eqo HE d r P out x x' a T j Hv Hn. split; [exact Hv|]. split; [exact Hn|].
  intros G HG [H1 H2]. apply Hn.
  transitivity (G (mv d P x) a T j); [symmetry; exact H1|].
  transitivity (G (mv d P x') a T j); [apply HG; exact Hv|exact H2].
Qed.

Lemma Pw_zero : forall d r P D j0, pdp r d P D -> (j0 < d)%nat ->
  veq r (mv d P (col (Nres r P D) j0)) vzero.
Proof.
  intros d r P D j0 Hp Hj i Hi. rewrite (mv_col r d P (Nres r P D) j0 i Hi). unfold col.
  apply (PN_zero r d P D Hp i j0 Hi Hj).
Qed.

Lemma Pair_readout : forall d r P D j0 x x', pdp r d P D -> (j0 < d)%nat ->
  In (x, x') (Pair d (Nres r P D) j0) -> veq r (mv d P x) (mv d P x').
Proof.
  intros d r P D j0 x x' Hp Hj HIn. pose proof (Pw_zero d r P D j0 Hp Hj) as Hw.
  destruct HIn as [Heq|HIn].
  - inversion Heq; subst. rewrite (mv_vzero r d P). symmetry. exact Hw.
  - apply in_map_iff in HIn. destruct HIn as [i [Heq _]]. inversion Heq; subst.
    rewrite (mv_vadd r d P (e i) (col (Nres r P D) j0)).
    rewrite (vadd_m r _ _ (reflexivity _) _ _ Hw).
    intros k _. unfold vadd, vzero. ring.
Qed.

Lemma lin_refuse : forall d r o P D (M : mat), pdp r d P D ->
  ~ meq o d (mmul d M (Nres r P D)) Ozero ->
  exists j0, (j0 < d)%nat /\ veq r (mv d P vzero) (mv d P (col (Nres r P D) j0))
     /\ ~ veq o (mv d M vzero) (mv d M (col (Nres r P D) j0)).
Proof.
  intros d r o P D M Hp Hn. destruct (meq_Ozero_entry o d _ Hn) as [i [j0 [Hi [Hj Hne]]]].
  exists j0. split; [exact Hj|]. split.
  - apply (Pair_readout d r P D j0); [exact Hp|exact Hj|left; reflexivity].
  - intros Hv. apply Hne. specialize (Hv i Hi).
    rewrite (mv_vzero o d M i Hi) in Hv. rewrite (mv_col o d M (Nres r P D) j0 i Hi) in Hv.
    unfold col, vzero in Hv. symmetry. exact Hv.
Qed.

Lemma quad_refuse : forall d r P D (H : mat), sym d H -> pdp r d P D ->
  ~ APP d r P D H ->
  exists j0 x x', (j0 < d)%nat /\ In (x, x') (Pair d (Nres r P D) j0)
     /\ veq r (mv d P x) (mv d P x') /\ ~ quad d H x == quad d H x'.
Proof.
  intros d r P D H Hs Hp Hn.
  destruct (rma_c5_4_noncollapse_witness r d P D H Hs Hp Hn)
    as [[j0 [Hj [Hv Hne]]]|[i [j0 [Hi [Hj [Hv Hne]]]]]].
  - exists j0, vzero, (col (Nres r P D) j0). split; [exact Hj|]. split; [left; reflexivity|].
    split; assumption.
  - exists j0, (e i), (vadd (e i) (col (Nres r P D) j0)). split; [exact Hj|]. split.
    + right. apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
    + split; assumption.
Qed.

Lemma nth_read : forall d Hl x h, (h < length Hl)%nat ->
  nth h (read d Hl x) 0 = quad d (nth h Hl Ozero) x.
Proof.
  intros d Hl x h Hh. unfold read.
  rewrite (@nth_indep Q (map (fun H => quad d H x) Hl) h 0 (quad d Ozero x)) by (rewrite length_map; exact Hh).
  apply (map_nth (fun H => quad d H x)).
Qed.

Lemma out_append : forall d F T j h x,
  (h < length (fH F (fbeta F (fmode F T) j)))%nat ->
  nth (length T + h) (snd (Fr d F x T j)) 0
  = quad d (nth h (fH F (fbeta F (fmode F T) j)) Ozero) x.
Proof.
  intros d F T j h x Hh. rewrite Fr_snd, app_nth2_plus. apply nth_read. exact Hh.
Qed.

Lemma refuse_S : forall d r P D F T j, pdp r d P D ->
  ~ SUCC d r P D (fA F (fbeta F (fmode F T) j)) ->
  exists j0, (j0 < d)%nat
    /\ refuses (veq r) d r P (fun x => mv d P (fst (Fr d F x T j)))
               vzero (col (Nres r P D) j0) (fmode F T) T j.
Proof.
  intros d r P D F T j Hp Hn. unfold SUCC in Hn.
  set (A := fA F (fbeta F (fmode F T) j)) in *.
  destruct (lin_refuse d r r P D (mmul d P A) Hp Hn) as [j0 [Hj [Hv Hne]]].
  exists j0. split; [exact Hj|]. apply (refuses_intro (veq r) (veq_equiv r)); [exact Hv|].
  cbv beta. rewrite !Fr_fst. fold A. intros Hc. apply Hne.
  rewrite (mv_mmul r d d P A vzero), (mv_mmul r d d P A (col (Nres r P D) j0)). exact Hc.
Qed.

Lemma refuse_A : forall d r P D F T j h, pdp r d P D ->
  Forall (sym d) (fH F (fbeta F (fmode F T) j)) ->
  (h < length (fH F (fbeta F (fmode F T) j)))%nat ->
  ~ APP d r P D (nth h (fH F (fbeta F (fmode F T) j)) Ozero) ->
  exists j0 x x', (j0 < d)%nat /\ In (x, x') (Pair d (Nres r P D) j0)
    /\ refuses Qeq d r P (fun x => nth (length T + h) (snd (Fr d F x T j)) 0)
               x x' (fmode F T) T j.
Proof.
  intros d r P D F T j h Hp Hs Hh Hn.
  assert (HsH : sym d (nth h (fH F (fbeta F (fmode F T) j)) Ozero)).
  { rewrite Forall_forall in Hs. apply Hs. apply nth_In. exact Hh. }
  destruct (quad_refuse d r P D _ HsH Hp Hn) as [j0 [x [x' [Hj [HIn [Hv Hne]]]]]].
  exists j0, x, x'. split; [exact Hj|]. split; [exact HIn|].
  apply (refuses_intro Qeq Q_Setoid); [exact Hv|]. cbv beta. rewrite !out_append by exact Hh. exact Hne.
Qed.

Lemma refuse_L : forall d r P D F T j, pdp r d P D ->
  ~ LIN d r (fo F (fmode F T)) P D (fC F (fmode F T)) ->
  exists j0, (j0 < d)%nat
    /\ refuses (veq (fo F (fmode F T))) d r P (fun x => fst (obs d F x (fmode F T)))
               vzero (col (Nres r P D) j0) (fmode F T) T j.
Proof.
  intros d r P D F T j Hp Hn. unfold LIN in Hn.
  destruct (lin_refuse d r _ P D _ Hp Hn) as [j0 [Hj [Hv Hne]]].
  exists j0. split; [exact Hj|]. apply (refuses_intro _ (veq_equiv _)); [exact Hv|exact Hne].
Qed.

Lemma refuse_Q : forall d r P D F T j h, pdp r d P D ->
  Forall (sym d) (fK F (fmode F T)) ->
  (h < length (fK F (fmode F T)))%nat ->
  ~ APP d r P D (nth h (fK F (fmode F T)) Ozero) ->
  exists j0 x x', (j0 < d)%nat /\ In (x, x') (Pair d (Nres r P D) j0)
    /\ refuses Qeq d r P (fun x => nth h (snd (obs d F x (fmode F T))) 0)
               x x' (fmode F T) T j.
Proof.
  intros d r P D F T j h Hp Hs Hh Hn.
  assert (HsK : sym d (nth h (fK F (fmode F T)) Ozero)).
  { rewrite Forall_forall in Hs. apply Hs. apply nth_In. exact Hh. }
  destruct (quad_refuse d r P D _ HsK Hp Hn) as [j0 [x [x' [Hj [HIn [Hv Hne]]]]]].
  exists j0, x, x'. split; [exact Hj|]. split; [exact HIn|].
  apply (refuses_intro Qeq Q_Setoid); [exact Hv|]. cbv beta. unfold obs. cbn [snd].
  rewrite !nth_read by exact Hh. exact Hne.
Qed.

Theorem rma_c10_5f_refusal : forall d r b m c (P D : mat) (F : fam) (T : list Q) j,
  carrier d b m c F ->
  pdp r d P D ->
  (j < c)%nat ->
  (* every pair of Pair(j0) has equal P-readout *)
  (forall j0 x x', (j0 < d)%nat -> In (x, x') (Pair d (Nres r P D) j0) ->
     veq r (mv d P x) (mv d P x'))
  (* S: successor refusal on (0_d, w_j0) *)
  /\ (~ SUCC d r P D (fA F (fbeta F (fmode F T) j)) ->
      exists j0, (j0 < d)%nat
        /\ refuses (veq r) d r P (fun x => mv d P (fst (Fr d F x T j)))
                   vzero (col (Nres r P D) j0) (fmode F T) T j)
  (* A: append refusal at form index h *)
  /\ (forall h, (h < length (fH F (fbeta F (fmode F T) j)))%nat ->
      ~ APP d r P D (nth h (fH F (fbeta F (fmode F T) j)) Ozero) ->
      exists j0 x x', (j0 < d)%nat /\ In (x, x') (Pair d (Nres r P D) j0)
        /\ refuses Qeq d r P (fun x => nth (length T + h) (snd (Fr d F x T j)) 0)
                   x x' (fmode F T) T j)
  (* L: linear observation refusal on (0_d, w_j0) *)
  /\ (~ LIN d r (fo F (fmode F T)) P D (fC F (fmode F T)) ->
      exists j0, (j0 < d)%nat
        /\ refuses (veq (fo F (fmode F T))) d r P (fun x => fst (obs d F x (fmode F T)))
                   vzero (col (Nres r P D) j0) (fmode F T) T j)
  (* Q: quadratic observation refusal at form index h *)
  /\ (forall h, (h < length (fK F (fmode F T)))%nat ->
      ~ APP d r P D (nth h (fK F (fmode F T)) Ozero) ->
      exists j0 x x', (j0 < d)%nat /\ In (x, x') (Pair d (Nres r P D) j0)
        /\ refuses Qeq d r P (fun x => nth h (snd (obs d F x (fmode F T))) 0)
                   x x' (fmode F T) T j).
Proof.
  intros d r b m c P D F T j Hc Hp Hj.
  pose proof (carrier_mode d b m c F T Hc) as Ham.
  destruct Hc as (_ & _ & _ & _ & _ & _ & Hb & HsH & HsK).
  split; [intros; apply (Pair_readout d r P D j0); assumption|].
  split; [apply refuse_S; exact Hp|].
  split; [intros h Hh Hn; apply refuse_A; try assumption; apply HsH, Hb; assumption|].
  split; [apply refuse_L; exact Hp|].
  intros h Hh Hn. apply refuse_Q; try assumption. apply HsK; exact Ham.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10.5g: finite admission decision and termination              *)
(* ------------------------------------------------------------------ *)

Inductive test : Type :=
  | TSec
  | TSucc (k : nat)
  | TApp (k i : nat)
  | TLin (a : nat)
  | TQuad (a i : nat).

(* The nested loops of C10.5g flattened in their execution order:
   SEC; for k: SUCC(k), APP(k,0..h_k-1); for a: LIN(a), QUAD(a,0..). *)
Definition tests (b m : nat) (F : fam) : list test :=
  TSec :: (flat_map (fun k => TSucc k :: map (TApp k) (seq 0 (length (fH F k)))) (seq 0 b)
           ++ flat_map (fun a => TLin a :: map (TQuad a) (seq 0 (length (fK F a)))) (seq 0 m)).

(* Exact Q entrywise equality on an explicit shape, row-major scan. *)
Definition meqb (r c : nat) (A B : mat) : bool :=
  forallb (fun i => forallb (fun j => Qeq_bool (A i j) (B i j)) (seq 0 c)) (seq 0 r).

Lemma meqb_spec : forall r c A B, meqb r c A B = true <-> meq r c A B.
Proof.
  intros r c A B. unfold meqb. rewrite forallb_forall. split.
  - intros H i j Hi Hj. assert (Hi' : In i (seq 0 r)) by (apply in_seq; lia).
    specialize (H i Hi'). rewrite forallb_forall in H.
    apply Qeq_bool_iff. apply H. apply in_seq. lia.
  - intros H i Hi. apply in_seq in Hi. rewrite forallb_forall. intros j Hj.
    apply in_seq in Hj. apply Qeq_bool_iff. apply H; lia.
Qed.

Definition holds (d r : nat) (P D : mat) (F : fam) (t : test) : Prop :=
  match t with
  | TSec => pdp r d P D
  | TSucc k => SUCC d r P D (fA F k)
  | TApp k i => APP d r P D (nth i (fH F k) Ozero)
  | TLin a => LIN d r (fo F a) P D (fC F a)
  | TQuad a i => APP d r P D (nth i (fK F a) Ozero)
  end.

Definition evalb (d r : nat) (P D : mat) (F : fam) (t : test) : bool :=
  match t with
  | TSec => meqb r d (mmul r (mmul d P D) P) P
  | TSucc k => meqb r d (mmul d (mmul d P (fA F k)) (Nres r P D)) Ozero
  | TApp k i => meqb d d (mmul d (nth i (fH F k) Ozero) (Nres r P D)) Ozero
  | TLin a => meqb (fo F a) d (mmul d (fC F a) (Nres r P D)) Ozero
  | TQuad a i => meqb d d (mmul d (nth i (fK F a) Ozero) (Nres r P D)) Ozero
  end.

Lemma evalb_spec : forall d r P D F t, evalb d r P D F t = true <-> holds d r P D F t.
Proof. intros d r P D F t. destruct t; apply meqb_spec. Qed.

(* Scan the flattened test list; return the first failed test (if any)
   and the number of equality tests performed. *)
Fixpoint scan (ev : test -> bool) (ts : list test) (n : nat) : option test * nat :=
  match ts with
  | [] => (None, n)
  | t :: ts' => if ev t then scan ev ts' (S n) else (Some t, S n)
  end.

Inductive verdict : Type :=
  | InvalidSection
  | Residual (t : test)
  | Admitted (R : redfam).

Definition decide (d r b m : nat) (P D : mat) (F : fam) : verdict * nat :=
  match fst (scan (evalb d r P D F) (tests b m F) 0) with
  | None => (Admitted (reduce d P D F), snd (scan (evalb d r P D F) (tests b m F) 0))
  | Some TSec => (InvalidSection, snd (scan (evalb d r P D F) (tests b m F) 0))
  | Some t => (Residual t, snd (scan (evalb d r P D F) (tests b m F) 0))
  end.

Lemma scan_count : forall ev ts n, (snd (scan ev ts n) <= n + length ts)%nat.
Proof.
  intros ev ts. induction ts as [|t ts IH]; intros n; simpl; [lia|].
  destruct (ev t); simpl; [specialize (IH (S n)); lia|lia].
Qed.

Lemma scan_none : forall ev ts n,
  fst (scan ev ts n) = None <-> (forall t, In t ts -> ev t = true).
Proof.
  intros ev ts. induction ts as [|t ts IH]; intros n; simpl.
  - split; [intros _ t []|reflexivity].
  - destruct (ev t) eqn:E.
    + rewrite IH. split.
      * intros H u [<-|Hu]; [exact E|apply H; exact Hu].
      * intros H u Hu. apply H. right. exact Hu.
    + split; [discriminate|]. intros H. rewrite H in E; [discriminate|left; reflexivity].
Qed.

Lemma scan_some : forall ev ts n t, fst (scan ev ts n) = Some t ->
  exists pre post, ts = pre ++ t :: post /\ (forall u, In u pre -> ev u = true)
                   /\ ev t = false.
Proof.
  intros ev ts. induction ts as [|u ts IH]; intros n t H; simpl in H; [discriminate|].
  destruct (ev u) eqn:E.
  - destruct (IH (S n) t H) as [pre [post [Hts [Hpre Ht]]]].
    exists (u :: pre), post. split; [rewrite Hts; reflexivity|]. split; [|exact Ht].
    intros w [<-|Hw]; [exact E|apply Hpre; exact Hw].
  - inversion H; subst. exists [], ts. split; [reflexivity|]. split; [intros _ []|exact E].
Qed.

Definition nsum (n : nat) (f : nat -> nat) : nat := fold_right Nat.add 0%nat (map f (seq 0 n)).

Lemma length_flat_map_gen : forall (h : nat -> test) (g : nat -> nat -> test) (f : nat -> nat)
    (l : list nat),
  length (flat_map (fun k => h k :: map (g k) (seq 0 (f k))) l)
  = (length l + fold_right Nat.add 0%nat (map f l))%nat.
Proof.
  intros h g f l. induction l as [|k l IH]; simpl; [reflexivity|].
  rewrite length_app. simpl. rewrite length_map, length_seq, IH. lia.
Qed.

Lemma tests_length : forall b m F,
  length (tests b m F)
  = (1 + b + nsum b (fun k => length (fH F k)) + m + nsum m (fun a => length (fK F a)))%nat.
Proof.
  intros b m F. unfold tests, nsum. cbn [length]. rewrite length_app.
  rewrite !length_flat_map_gen, !length_seq. lia.
Qed.

Lemma In_tests : forall b m F t, In t (tests b m F) <->
  t = TSec
  \/ (exists k, (k < b)%nat /\ t = TSucc k)
  \/ (exists k i, (k < b)%nat /\ (i < length (fH F k))%nat /\ t = TApp k i)
  \/ (exists a, (a < m)%nat /\ t = TLin a)
  \/ (exists a i, (a < m)%nat /\ (i < length (fK F a))%nat /\ t = TQuad a i).
Proof.
  intros b m F t. unfold tests. simpl. rewrite in_app_iff, !in_flat_map. split.
  - intros [H|[[k [Hk H]]|[a [Ha H]]]].
    + left. symmetry. exact H.
    + apply in_seq in Hk. destruct H as [H|H].
      * right. left. exists k. split; [lia|symmetry; exact H].
      * apply in_map_iff in H. destruct H as [i [Hi Hin]]. apply in_seq in Hin.
        right. right. left. exists k, i. split; [lia|]. split; [lia|symmetry; exact Hi].
    + apply in_seq in Ha. destruct H as [H|H].
      * right. right. right. left. exists a. split; [lia|symmetry; exact H].
      * apply in_map_iff in H. destruct H as [i [Hi Hin]]. apply in_seq in Hin.
        right. right. right. right. exists a, i. split; [lia|]. split; [lia|symmetry; exact Hi].
  - intros [H|[[k [Hk H]]|[[k [i [Hk [Hi H]]]]|[[a [Ha H]]|[a [i [Ha [Hi H]]]]]]]]; subst t.
    + left. reflexivity.
    + right. left. exists k. split; [apply in_seq; lia|left; reflexivity].
    + right. left. exists k. split; [apply in_seq; lia|right].
      apply in_map_iff. exists i. split; [reflexivity|apply in_seq; lia].
    + right. right. exists a. split; [apply in_seq; lia|left; reflexivity].
    + right. right. exists a. split; [apply in_seq; lia|right].
      apply in_map_iff. exists i. split; [reflexivity|apply in_seq; lia].
Qed.

Lemma Forall_nth_Ozero : forall (Pr : mat -> Prop) l,
  Forall Pr l <-> (forall i, (i < length l)%nat -> Pr (nth i l Ozero)).
Proof.
  intros Pr l. rewrite Forall_nth. split.
  - intros H i Hi. apply H. exact Hi.
  - intros H i dflt Hi. rewrite (nth_indep l dflt Ozero Hi). apply H. exact Hi.
Qed.

Lemma tests_admitted : forall d r b m P D F,
  (forall t, In t (tests b m F) -> holds d r P D F t) <-> admitted d r b m P D F.
Proof.
  intros d r b m P D F. split.
  - intros H. split; [|split; [|split; [|split]]].
    + apply (H TSec). apply In_tests. left. reflexivity.
    + intros k Hk. apply (H (TSucc k)). apply In_tests. right. left. exists k. auto.
    + intros k Hk. apply Forall_nth_Ozero. intros i Hi. apply (H (TApp k i)).
      apply In_tests. right. right. left. exists k, i. auto.
    + intros a Ha. apply (H (TLin a)). apply In_tests. right. right. right. left. exists a. auto.
    + intros a Ha. apply Forall_nth_Ozero. intros i Hi. apply (H (TQuad a i)).
      apply In_tests. right. right. right. right. exists a, i. auto.
  - intros (Hp & HS & HA & HL & HQ) t Ht. apply In_tests in Ht.
    destruct Ht as [H|[[k [Hk H]]|[[k [i [Hk [Hi H]]]]|[[a [Ha H]]|[a [i [Ha [Hi H]]]]]]]];
      subst t; simpl.
    + exact Hp.
    + apply HS; exact Hk.
    + apply (proj1 (Forall_nth_Ozero _ _) (HA k Hk)). exact Hi.
    + apply HL; exact Ha.
    + apply (proj1 (Forall_nth_Ozero _ _) (HQ a Ha)). exact Hi.
Qed.

(* Refusal witness available for each kind of residual failure (C10.5f). *)
Definition refusal_for (d r c : nat) (P D : mat) (F : fam) (t : test) : Prop :=
  match t with
  | TSec => True
  | TSucc k => forall T j, (j < c)%nat -> fbeta F (fmode F T) j = k ->
      exists j0, (j0 < d)%nat
        /\ refuses (veq r) d r P (fun x => mv d P (fst (Fr d F x T j)))
                   vzero (col (Nres r P D) j0) (fmode F T) T j
  | TApp k h => forall T j, (j < c)%nat -> fbeta F (fmode F T) j = k ->
      exists j0 x x', (j0 < d)%nat /\ In (x, x') (Pair d (Nres r P D) j0)
        /\ refuses Qeq d r P (fun x => nth (length T + h) (snd (Fr d F x T j)) 0)
                   x x' (fmode F T) T j
  | TLin a => forall T j, fmode F T = a ->
      exists j0, (j0 < d)%nat
        /\ refuses (veq (fo F a)) d r P (fun x => fst (obs d F x a))
                   vzero (col (Nres r P D) j0) a T j
  | TQuad a h => forall T j, fmode F T = a ->
      exists j0 x x', (j0 < d)%nat /\ In (x, x') (Pair d (Nres r P D) j0)
        /\ refuses Qeq d r P (fun x => nth h (snd (obs d F x a)) 0) x x' a T j
  end.

Definition tres (d r : nat) (P D : mat) (F : fam) (t : test) : mat :=
  match t with
  | TSec => msub (mmul r (mmul d P D) P) P
  | TSucc k => mmul d (mmul d P (fA F k)) (Nres r P D)
  | TApp k i => mmul d (nth i (fH F k) Ozero) (Nres r P D)
  | TLin a => mmul d (fC F a) (Nres r P D)
  | TQuad a i => mmul d (nth i (fK F a) Ozero) (Nres r P D)
  end.

Definition tshape (d r : nat) (F : fam) (t : test) : nat :=
  match t with
  | TSec => r | TSucc _ => r | TApp _ _ => d | TLin a => fo F a | TQuad _ _ => d
  end.

Theorem rma_c10_5g_decision : forall d r b m c (P D : mat) (F : fam),
  carrier d b m c F ->
  (* termination bound: at most 1+b+SUM h_k+m+SUM length(K_a) equality tests *)
  (snd (decide d r b m P D F)
     <= 1 + b + nsum b (fun k => length (fH F k)) + m + nsum m (fun a => length (fK F a)))%nat
  (* Admitted exactly when SEC and every residual equality holds *)
  /\ (fst (decide d r b m P D F) = Admitted (reduce d P D F) <-> admitted d r b m P D F)
  (* the returned family is the D105.5 construction and satisfies C10.5d, C10.5e *)
  /\ (forall R, fst (decide d r b m P D F) = Admitted R ->
        R = reduce d P D F
        /\ admitted d r b m P D F
        /\ (forall z T j, (j < c)%nat -> commute_stmt d r P D F z T j)
        /\ (forall z0 T0 J, (forall j, In j J -> (j < c)%nat) ->
              horizon_stmt d r P D F z0 T0 J))
  (* InvalidSection exactly when SEC fails *)
  /\ (fst (decide d r b m P D F) = InvalidSection <-> ~ pdp r d P D)
  (* Residual returns an actual failed equality of the scan, with a nonzero
     entry certificate and the corresponding C10.5f refusal witness *)
  /\ (forall t, fst (decide d r b m P D F) = Residual t ->
        pdp r d P D
        /\ In t (tests b m F)
        /\ t <> TSec
        /\ ~ holds d r P D F t
        /\ (exists i j, (i < tshape d r F t)%nat /\ (j < d)%nat /\ ~ tres d r P D F t i j == 0)
        /\ refusal_for d r c P D F t).
Proof.
  intros d r b m c P D F Hc.
  assert (Hcnt : (snd (decide d r b m P D F) <= length (tests b m F))%nat).
  { unfold decide. pose proof (scan_count (evalb d r P D F) (tests b m F) 0) as H.
    destruct (fst (scan (evalb d r P D F) (tests b m F) 0)) as [[]|]; cbn [fst snd]; lia. }
  assert (Hadm : fst (decide d r b m P D F) = Admitted (reduce d P D F)
                 <-> admitted d r b m P D F).
  { rewrite <- tests_admitted. unfold decide.
    pose proof (scan_none (evalb d r P D F) (tests b m F) 0) as Hn.
    destruct (fst (scan (evalb d r P D F) (tests b m F) 0)) as [t|] eqn:E.
    - split; [destruct t; discriminate|].
      intros H. assert (Hs : Some t = None).
      { apply Hn. intros u Hu. apply evalb_spec. apply H. exact Hu. }
      discriminate.
    - split; [|reflexivity]. intros _ u Hu. apply evalb_spec. apply Hn; [reflexivity|exact Hu]. }
  split; [rewrite <- tests_length; exact Hcnt|].
  split; [exact Hadm|]. split.
  - intros R HR.
    assert (HRe : R = reduce d P D F).
    { unfold decide in HR. destruct (fst (scan (evalb d r P D F) (tests b m F) 0)) as [[]|];
        simpl in HR; try discriminate. inversion HR. reflexivity. }
    subst R. pose proof (proj1 Hadm HR) as Ha.
    split; [reflexivity|]. split; [exact Ha|]. split.
    + intros z T j Hj. apply (rma_c10_5d_commute d r b m c); assumption.
    + intros z0 T0 J HJ. apply (rma_c10_5e_horizon d r b m c); assumption.
  - assert (Hhead : forall t, fst (scan (evalb d r P D F) (tests b m F) 0) = Some t ->
              t <> TSec -> pdp r d P D).
    { intros t Ht Hne. destruct (scan_some _ _ _ _ Ht) as [pre [post [Hts [Hpre _]]]].
      unfold tests in Hts. destruct pre as [|u pre].
      - simpl in Hts. inversion Hts. congruence.
      - simpl in Hts. inversion Hts; subst u.
        apply (evalb_spec d r P D F TSec). apply Hpre. left. reflexivity. }
    split.
    + unfold decide. split.
      * destruct (fst (scan (evalb d r P D F) (tests b m F) 0)) as [t|] eqn:E;
          [|simpl; discriminate].
        destruct t; simpl; try discriminate. intros _ Hp.
        destruct (scan_some _ _ _ _ E) as [pre [post [_ [_ Hf]]]].
        apply (evalb_spec d r P D F TSec) in Hp. congruence.
      * intros Hnp. unfold tests. cbn [scan].
        destruct (evalb d r P D F TSec) eqn:E.
        { exfalso. apply Hnp. apply (evalb_spec d r P D F TSec). exact E. }
        reflexivity.
    + intros t Ht. unfold decide in Ht.
      destruct (fst (scan (evalb d r P D F) (tests b m F) 0)) as [u|] eqn:E;
        [|simpl in Ht; discriminate].
      assert (Hu : u = t /\ t <> TSec).
      { destruct u; simpl in Ht; inversion Ht; subst; split; try reflexivity; discriminate. }
      destruct Hu as [<- Hne].
      pose proof (Hhead u eq_refl Hne) as Hp.
      destruct (scan_some _ _ _ _ E) as [pre [post [Hts [_ Hf]]]].
      assert (HIn : In u (tests b m F)) by (rewrite Hts; apply in_or_app; right; left; reflexivity).
      assert (Hnh : ~ holds d r P D F u).
      { intros Hh. apply evalb_spec in Hh. congruence. }
      split; [exact Hp|]. split; [exact HIn|]. split; [exact Hne|]. split; [exact Hnh|].
      pose proof (proj1 (In_tests b m F u) HIn) as Hcase.
      pose proof Hc as Hc'.
      destruct Hc' as (_ & _ & _ & _ & _ & _ & Hb & HsH & HsK).
      split.
      * destruct u; try (exfalso; apply Hne; reflexivity);
          apply (meq_Ozero_entry _ d); exact Hnh.
      * destruct u; simpl.
        -- exact I.
        -- intros T j Hj Hk. subst k. apply refuse_S; [exact Hp|exact Hnh].
        -- intros T j Hj Hk. subst k.
           destruct Hcase as [H|[[k' [_ H]]|[[k' [i' [Hk' [Hi' H]]]]|[[a [_ H]]|[a [i' [_ [_ H]]]]]]]];
             try discriminate. inversion H; subst.
           apply refuse_A; [exact Hp|apply HsH; exact Hk'|exact Hi'|exact Hnh].
        -- intros T j Ha. subst a. apply refuse_L; [exact Hp|exact Hnh].
        -- intros T j Ha. subst a.
           destruct Hcase as [H|[[k' [_ H]]|[[k' [i' [_ [_ H]]]]|[[a [_ H]]|[a [i' [Ha' [Hi' H]]]]]]]];
             try discriminate. inversion H; subst.
           apply refuse_Q; [exact Hp|apply HsK; exact Ha'|exact Hi'|exact Hnh].
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10.5h: zero-dimensional reduction and rank-deficient boundary *)
(* ------------------------------------------------------------------ *)

Lemma triple_eq_trans : forall r x y w, triple_eq r x y -> triple_eq r y w -> triple_eq r x w.
Proof.
  intros r x y w (H1 & H2 & H3) (G1 & G2 & G3). split; [|split].
  - transitivity (fst (fst y)); assumption.
  - congruence.
  - eapply leq_trans; eassumption.
Qed.

Lemma Fbar_m : forall d r P D F y y' a U j, veq r y y' ->
  triple_eq r (Fbar r (reduce d P D F) y a U j) (Fbar r (reduce d P D F) y' a U j).
Proof.
  intros d r P D F y y' a U j Hy.
  assert (Hrd : leq (read r (Hbar d D (fH F (fbeta F a j))) y)
                    (read r (Hbar d D (fH F (fbeta F a j))) y'))
    by (apply read_m; [apply mleq_refl|exact Hy]).
  unfold triple_eq. rewrite !Fbar_y, !Fbar_a, !Fbar_U. split; [|split].
  - apply mv_compat; [reflexivity|exact Hy].
  - apply advance_leq. exact Hrd.
  - apply leq_app; [apply leq_refl|exact Hrd].
Qed.

Lemma XN_r0 : forall d rows P D X, meq rows d (mmul d X (Nres 0 P D)) X.
Proof.
  intros d rows P D X.
  assert (HN : meq d d (Nres 0 P D) Iden).
  { intros i j _ _. unfold Nres, msub, mmul. simpl. ring. }
  rewrite (mmul_compat rows d d X X _ _ (reflexivity _) HN). apply mmul_I_r.
Qed.

Lemma read_r0 : forall Hl y, leq (read 0 Hl y) (repeat 0 (length Hl)).
Proof. intros Hl y. induction Hl as [|H Hl IH]; simpl; constructor; [reflexivity|exact IH]. Qed.

Lemma read_r0_bar : forall d D Hl y, leq (read 0 (Hbar d D Hl) y) (repeat 0 (length Hl)).
Proof.
  intros d D Hl y. pose proof (read_r0 (Hbar d D Hl) y) as H.
  unfold Hbar in *. rewrite length_map in H. exact H.
Qed.

Lemma read_zero : forall d Hl z, Forall (fun H => meq d d H Ozero) Hl ->
  leq (read d Hl z) (repeat 0 (length Hl)).
Proof.
  intros d Hl z HF. induction HF as [|H Hl HH HF IH]; simpl; constructor; [|exact IH].
  rewrite (quad_m d H Ozero HH z z (reflexivity _)). apply quad_Ozero.
Qed.

Definition delta_flip (a s : nat) : nat := if Nat.eqb s 1 then (1 - a)%nat else a.

(* r = 0 witness family with a non-constant mode: d=1, b=1, m=2, c=1,
   H_0=[O_(1,1)], C_a in Mat(0,1), K_a=[], delta flips on a zero record. *)
Definition F_flip : fam :=
  mkFam (fun _ => Iden) (fun _ => [Ozero]) (fun _ => Ozero) (fun _ => 0%nat) (fun _ => [])
        delta_flip (fun _ _ => 0%nat) 0%nat.

Theorem rma_c10_5h_empty_image :
  (* Statement A: r = 0 *)
  (forall d b m c (P D : mat) (F : fam),
    carrier d b m c F ->
    meq 0 d P Ozero /\ meq d 0 D Ozero /\ meq d d (Nres 0 P D) Iden
    /\ pdp 0 d P D
    /\ (forall k, SUCC d 0 P D (fA F k))
    /\ (admitted d 0 b m P D F <->
         (forall k, (k < b)%nat -> Forall (fun H => meq d d H Ozero) (fH F k))
         /\ (forall a, (a < m)%nat -> meq (fo F a) d (fC F a) Ozero)
         /\ (forall a, (a < m)%nat -> Forall (fun K => meq d d K Ozero) (fK F a)))
    /\ (admitted d 0 b m P D F -> forall (z y : vec) a U j, (a < m)%nat -> (j < c)%nat ->
         veq 0 (mv 0 (Abar d P D (fA F (fbeta F a j))) y) vzero
         /\ leq (read 0 (Hbar d D (fH F (fbeta F a j))) y) (repeat 0 (length (fH F (fbeta F a j))))
         /\ leq (read d (fH F (fbeta F a j)) z) (repeat 0 (length (fH F (fbeta F a j))))
         /\ veq (fo F a) (mv 0 (Cbar d (fC F a) D) y) vzero
         /\ veq (fo F a) (mv d (fC F a) z) vzero
         /\ leq (read 0 (Hbar d D (fK F a)) y) (repeat 0 (length (fK F a)))
         /\ leq (read d (fK F a) z) (repeat 0 (length (fK F a)))
         /\ snd (fst (Fbar 0 (reduce d P D F) y a U j))
            = advance (fdelta F) a (repeat 0 (length (fH F (fbeta F a j))))))
  (* the mode need not remain constant at r = 0 *)
  /\ (carrier 1 1 2 1 F_flip /\ admitted 1 0 1 2 Ozero Ozero F_flip
      /\ snd (fst (Fbar 0 (reduce 1 Ozero Ozero F_flip) vzero 0%nat [] 0%nat)) <> 0%nat)
  (* Statement B: any r >= 0, rank-deficient P allowed *)
  /\ (forall d r b m c (P D : mat) (F : fam) (y : vec),
    carrier d b m c F -> admitted d r b m P D F -> image_member d r P D y ->
    veq r (mv d P (mv r D y)) y
    /\ (forall k, (k < b)%nat -> image_member d r P D (mv r (Abar d P D (fA F k)) y))
    /\ (forall T j, (j < c)%nat ->
          triple_eq r (qmap d P F (fst (Fr d F (mv r D y) T j)) (snd (Fr d F (mv r D y) T j)))
                      (Fbar r (reduce d P D F) y (fmode F T) T j))).
Proof.
  split; [|split].
  - intros d b m c P D F Hc.
    assert (HP : meq 0 d P Ozero) by (intros i j Hi; lia).
    assert (HD : meq d 0 D Ozero) by (intros i j _ Hj; lia).
    assert (HN : meq d d (Nres 0 P D) Iden) by (intros i j _ _; unfold Nres, msub, mmul; simpl; ring).
    assert (Hiff : admitted d 0 b m P D F <->
         (forall k, (k < b)%nat -> Forall (fun H => meq d d H Ozero) (fH F k))
         /\ (forall a, (a < m)%nat -> meq (fo F a) d (fC F a) Ozero)
         /\ (forall a, (a < m)%nat -> Forall (fun K => meq d d K Ozero) (fK F a))).
    { unfold admitted, SUCC, APP, LIN. split.
      - intros (_ & _ & HA & HL & HQ). split; [|split].
        + intros k Hk. eapply Forall_impl; [|apply HA; exact Hk].
          intros H HH. rewrite <- (XN_r0 d d P D H). exact HH.
        + intros a Ha. rewrite <- (XN_r0 d (fo F a) P D (fC F a)). apply HL. exact Ha.
        + intros a Ha. eapply Forall_impl; [|apply HQ; exact Ha].
          intros H HH. rewrite <- (XN_r0 d d P D H). exact HH.
      - intros (HA & HL & HQ). split; [intros i j Hi; lia|]. split; [intros k i j Hi; lia|].
        split; [|split].
        + intros k Hk. eapply Forall_impl; [|apply HA; exact Hk].
          intros H HH. rewrite (XN_r0 d d P D H). exact HH.
        + intros a Ha. rewrite (XN_r0 d (fo F a) P D (fC F a)). apply HL. exact Ha.
        + intros a Ha. eapply Forall_impl; [|apply HQ; exact Ha].
          intros H HH. rewrite (XN_r0 d d P D H). exact HH. }
    split; [exact HP|]. split; [exact HD|]. split; [exact HN|].
    split; [intros i j Hi; lia|]. split; [intros k i j Hi; lia|].
    split; [exact Hiff|].
    intros Ha z y a U j Ham Hj. destruct (proj1 Hiff Ha) as (HA & HL & HQ).
    assert (Hk : (fbeta F a j < b)%nat).
    { destruct Hc as (_ & _ & _ & _ & _ & _ & Hb & _). apply Hb; assumption. }
    split; [intros i Hi; lia|].
    split; [apply read_r0_bar|].
    split; [apply read_zero; apply HA; exact Hk|].
    split; [intros i _; reflexivity|].
    split; [rewrite (mv_compat (fo F a) d _ _ z z (HL a Ham) (reflexivity _)); apply mv_Ozero|].
    split; [apply read_r0_bar|].
    split; [apply read_zero; apply HQ; exact Ham|].
    rewrite Fbar_a. apply advance_leq. apply read_r0_bar.
  - split; [|split].
    + unfold carrier, F_flip. simpl. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split.
      { intros a s Ha Hs. unfold delta_flip. destruct (Nat.eqb s 1); lia. }
      split; [intros; lia|]. split.
      * intros k _. constructor; [|constructor]. intros i j _ _. reflexivity.
      * intros a _. constructor.
    + unfold admitted, SUCC, APP, LIN, F_flip. simpl.
      split; [intros i j Hi; lia|]. split; [intros k i j Hi; lia|]. split; [|split].
      * intros k _. constructor; [|constructor]. apply mmul_O_l.
      * intros a _ i j Hi; lia.
      * intros a _. constructor.
    + vm_compute. discriminate.
  - intros d r b m c P D F y Hc Ha Hy.
    destruct Ha as [Hp HS]. pose proof (conj Hp HS) as Ha.
    split; [exact Hy|]. split.
    + intros k Hk. apply (proj2 (proj2 (proj2 (proj2 ((proj2 (rma_c10_5b_successor d r P D _ Hp))
             (proj1 HS k Hk)))))).
    + intros T j Hj.
      destruct (rma_c10_5d_commute d r b m c P D F (mv r D y) T j Hc Ha Hj) as [Hq _].
      eapply triple_eq_trans; [exact Hq|]. apply Fbar_m. exact Hy.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10.5i: explicit finite witnesses (exact Q computation)         *)
(* ------------------------------------------------------------------ *)

Definition veqb (n : nat) (u v : vec) : bool :=
  forallb (fun i => Qeq_bool (u i) (v i)) (seq 0 n).

Lemma veqb_spec : forall n u v, veqb n u v = true -> veq n u v.
Proof.
  intros n u v H i Hi. unfold veqb in H. rewrite forallb_forall in H.
  apply Qeq_bool_iff. apply H. apply in_seq. lia.
Qed.

Fixpoint leqb (l1 l2 : list Q) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => Qeq_bool x y && leqb xs ys
  | _, _ => false
  end.

Lemma leqb_spec : forall l1 l2, leqb l1 l2 = true -> leq l1 l2.
Proof.
  induction l1 as [|x xs IH]; intros [|y ys] H; simpl in H; try discriminate.
  - constructor.
  - apply andb_true_iff in H. destruct H as [H1 H2]. constructor.
    + apply Qeq_bool_iff. exact H1.
    + apply IH. exact H2.
Qed.

Fixpoint mleqb (n : nat) (l1 l2 : list mat) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => meqb n n x y && mleqb n xs ys
  | _, _ => false
  end.

Lemma mleqb_spec : forall n l1 l2, mleqb n l1 l2 = true -> mleq n l1 l2.
Proof.
  intros n. induction l1 as [|x xs IH]; intros [|y ys] H; simpl in H; try discriminate.
  - constructor.
  - apply andb_true_iff in H. destruct H as [H1 H2]. constructor.
    + apply meqb_spec. exact H1.
    + apply IH. exact H2.
Qed.

Definition m3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Q) : mat := fun i j =>
  match i, j with
  | O, O => a00 | O, S O => a01 | O, S (S O) => a02
  | S O, O => a10 | S O, S O => a11 | S O, S (S O) => a12
  | S (S O), O => a20 | S (S O), S O => a21 | S (S O), S (S O) => a22
  | _, _ => 0
  end.
Definition v3 (x y z : Q) : vec := fun i =>
  match i with O => x | S O => y | S (S O) => z | _ => 0 end.

(* P=[[1,0,0],[0,1,0]] (2x3), D=[[1,0],[0,1],[0,0]] (3x2). *)
Definition Pfx : mat := m3 1 0 0 0 1 0 0 0 0.
Definition Dfx : mat := m3 1 0 0 0 1 0 0 0 0.
(* delta=[[0,0,1],[0,0,1]], beta=[[0],[1]] as finite tables. *)
Definition delta_fx (a s : nat) : nat := nth s (nth a ([[0;0;1];[0;0;1]])%nat []) 0%nat.
Definition beta_fx (a j : nat) : nat := nth j (nth a ([[0];[1]])%nat []) 0%nat.
Definition A0fx : mat := m3 0 (-1) 0 1 0 0 1 0 1.
Definition A1fx : mat := m3 0 (-1 # 3) 0 1 0 0 1 0 1.
Definition H1fx : mat := m3 0 0 0 0 (8 # 9) 0 0 0 0.
Definition Cfx : mat := m3 0 1 0 0 0 0 0 0 0.   (* [[0,1,0]], 1x3 *)
Definition Kfx : mat := m3 1 0 0 0 0 0 0 0 0.   (* diag(1,0,0) *)

Definition mkFx (A0 : mat) (H0 : list mat) (C0 : mat) (K0 : list mat) : fam :=
  mkFam (fun k => nth k [A0; A1fx] Ozero) (fun k => nth k [H0; [H1fx]] [])
        (fun a => nth a [C0; Cfx] Ozero) (fun _ => 1%nat) (fun a => nth a [K0; [Kfx]] [])
        delta_fx beta_fx 0%nat.

Definition Ffx : fam := mkFx A0fx [Ozero] Cfx [Kfx].
Definition FS : fam := mkFx (m3 0 (-1) 1 1 0 0 1 0 1) [Ozero] Cfx [Kfx].
Definition FAp : fam := mkFx A0fx [m3 0 0 0 0 0 0 0 0 1] Cfx [Kfx].
Definition FL : fam := mkFx A0fx [Ozero] (m3 0 1 1 0 0 0 0 0 0) [Kfx].
Definition FQ : fam := mkFx A0fx [Ozero] Cfx [m3 1 0 0 0 0 0 0 0 1].
Definition FO : fam := mkFx A0fx [m3 0 0 1 0 0 0 1 0 0] Cfx [Kfx].

Definition Jfx : list nat := [0; 0; 0]%nat.
Definition z0fx : vec := v3 1 1 5.

Fixpoint branches (d : nat) (F : fam) (J : list nat) (z : vec) (T : list Q) : list nat :=
  match J with
  | [] => []
  | j :: J' => fbeta F (fmode F T) j :: branches d F J' (fst (Fr d F z T j)) (snd (Fr d F z T j))
  end.

(* Prefix row i of Statement B, checked exactly. *)
Definition row_okb (T0 : list Q) (i : nat) (zx yx : vec) (ax : nat) (Tx : list Q)
  (oC oK : Q) : bool :=
  let s := exec_full 3 Ffx (firstn i Jfx) z0fx T0 in
  let red := exec_red 2 (reduce 3 Pfx Dfx Ffx) (firstn i Jfx) (mv 3 Pfx z0fx) (fmode Ffx T0) T0 in
  veqb 3 (fst s) zx && veqb 2 (mv 3 Pfx (fst s)) yx && veqb 2 (fst (fst red)) yx
  && Nat.eqb (fmode Ffx (snd s)) ax && Nat.eqb (snd (fst red)) ax
  && leqb (snd s) Tx && leqb (snd red) Tx
  && veqb 1 (fst (obs 3 Ffx (fst s) ax)) (fun _ => oC) && leqb (snd (obs 3 Ffx (fst s) ax)) [oK].

Definition row_ok (T0 : list Q) (i : nat) (zx yx : vec) (ax : nat) (Tx : list Q)
  (oC oK : Q) : Prop :=
  let s := exec_full 3 Ffx (firstn i Jfx) z0fx T0 in
  let red := exec_red 2 (reduce 3 Pfx Dfx Ffx) (firstn i Jfx) (mv 3 Pfx z0fx) (fmode Ffx T0) T0 in
  veq 3 (fst s) zx /\ veq 2 (mv 3 Pfx (fst s)) yx /\ veq 2 (fst (fst red)) yx
  /\ fmode Ffx (snd s) = ax /\ snd (fst red) = ax
  /\ leq (snd s) Tx /\ leq (snd red) Tx
  /\ veq 1 (fst (obs 3 Ffx (fst s) ax)) (fun _ => oC) /\ leq (snd (obs 3 Ffx (fst s) ax)) [oK].

Lemma row_okb_spec : forall T0 i zx yx ax Tx oC oK,
  row_okb T0 i zx yx ax Tx oC oK = true -> row_ok T0 i zx yx ax Tx oC oK.
Proof.
  intros T0 i zx yx ax Tx oC oK H. unfold row_okb, row_ok in *.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[[[[[H1 H2] H3] H4] H5] H6] H7] H8] H9].
  apply Nat.eqb_eq in H4. apply Nat.eqb_eq in H5.
  repeat split; try assumption;
    first [apply veqb_spec; assumption | apply leqb_spec; assumption].
Qed.

Lemma carrier_fx : forall A0 H0 C0 K0,
  Forall (sym 3) H0 -> Forall (sym 3) K0 -> carrier 3 2 2 1 (mkFx A0 H0 C0 K0).
Proof.
  intros A0 H0 C0 K0 HH HK. unfold carrier, mkFx. cbn [fA fH fC fo fK fdelta fbeta fm0].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
  { intros a s Ha Hs. unfold delta_fx.
    destruct a as [|[|a]]; [| |lia]; destruct s as [|[|[|s]]]; simpl; lia. }
  split.
  { intros a j Ha Hj. unfold beta_fx.
    destruct a as [|[|a]]; [| |lia]; destruct j as [|j]; simpl; lia. }
  split.
  - intros k Hk. destruct k as [|[|k]]; [exact HH| |lia]. simpl. constructor; [|constructor].
    apply meqb_spec. vm_compute. reflexivity.
  - intros a Ha. destruct a as [|[|a]]; [exact HK| |lia]. simpl. constructor; [|constructor].
    apply meqb_spec. vm_compute. reflexivity.
Qed.

Lemma sym3 : forall H, meqb 3 3 (tr H) H = true -> sym 3 H.
Proof. intros H Hb. apply meqb_spec. exact Hb. Qed.

Lemma fmode_fx_range : forall T, (fmode Ffx T < 2)%nat.
Proof.
  intros T. destruct (carrier_fx A0fx [Ozero] Cfx [Kfx]) as (_ & _ & _ & _ & Hm0 & Hd & _).
  - constructor; [apply sym3; vm_compute; reflexivity|constructor].
  - constructor; [apply sym3; vm_compute; reflexivity|constructor].
  - unfold fmode, mode. apply (advance_range 2); assumption.
Qed.

Theorem rma_c10_5i_fixture :
  (* Statement A *)
  carrier 3 2 2 1 Ffx
  /\ meq 3 3 (Nres 2 Pfx Dfx) (m3 0 0 0 0 0 0 0 0 1)
  /\ admitted 3 2 2 2 Pfx Dfx Ffx
  /\ fst (decide 3 2 2 2 Pfx Dfx Ffx) = Admitted (reduce 3 Pfx Dfx Ffx)
  /\ meq 2 2 (Abar 3 Pfx Dfx (fA Ffx 0)) (opA quiet)
  /\ meq 2 2 (Abar 3 Pfx Dfx (fA Ffx 1)) (opA loss)
  /\ mleq 2 (Hbar 3 Dfx (fH Ffx 0)) [Ozero]
  /\ mleq 2 (Hbar 3 Dfx (fH Ffx 1)) [m2 0 0 0 (8 # 9)]
  /\ mleq 2 (Hbar 3 Dfx (fH Ffx 0)) (opH quiet)
  /\ mleq 2 (Hbar 3 Dfx (fH Ffx 1)) (opH loss)
  /\ meq 1 2 (Cbar 3 (fC Ffx 0) Dfx) (m2 0 1 0 0) /\ meq 1 2 (Cbar 3 (fC Ffx 1) Dfx) (m2 0 1 0 0)
  /\ mleq 2 (Hbar 3 Dfx (fK Ffx 0)) [m2 1 0 0 0] /\ mleq 2 (Hbar 3 Dfx (fK Ffx 1)) [m2 1 0 0 0]
  (* the mode is 1 exactly when the last record exists and is positive *)
  /\ (forall T, fmode Ffx T = 1%nat <-> (T <> [] /\ 0 < last T 0))
  /\ fmode Ffx [] = 0%nat /\ (forall T, fmode Ffx (T ++ [0]) = 0%nat)
  (* Statement B, T0=[1], J=[0,0,0]: rows i=0..3 *)
  /\ row_ok [1] 0 (v3 1 1 5) (v2 1 1) 1 [1] 1 1
  /\ row_ok [1] 1 (v3 (-1 # 3) 1 6) (v2 (-1 # 3) 1) 1 [1; 8 # 9] 1 (1 # 9)
  /\ row_ok [1] 2 (v3 (-1 # 3) (-1 # 3) (17 # 3)) (v2 (-1 # 3) (-1 # 3)) 1
       [1; 8 # 9; 8 # 9] (-1 # 3) (1 # 9)
  /\ row_ok [1] 3 (v3 (1 # 9) (-1 # 3) (16 # 3)) (v2 (1 # 9) (-1 # 3)) 1
       [1; 8 # 9; 8 # 9; 8 # 81] (-1 # 3) (1 # 81)
  /\ branches 3 Ffx Jfx z0fx [1] = [1; 1; 1]%nat
  (* same seed and J, T0=[] *)
  /\ branches 3 Ffx Jfx z0fx [] = [0; 0; 0]%nat
  /\ veq 2 (mv 3 Pfx (fst (exec_full 3 Ffx Jfx z0fx []))) (v2 1 (-1))
  /\ fmode Ffx (snd (exec_full 3 Ffx Jfx z0fx [])) = 0%nat
  /\ leq (snd (exec_full 3 Ffx Jfx z0fx [])) [0; 0; 0]
  (* Statement C: z=(0,0,0), z'=(0,0,1), T=[], j=0 *)
  /\ carrier 3 2 2 1 FS /\ carrier 3 2 2 1 FAp /\ carrier 3 2 2 1 FL
  /\ carrier 3 2 2 1 FQ /\ carrier 3 2 2 1 FO
  /\ veq 2 (mv 3 Pfx (v3 0 0 0)) (mv 3 Pfx (v3 0 0 1))
  /\ fst (decide 3 2 2 2 Pfx Dfx FS) = Residual (TSucc 0)
  /\ veq 2 (mv 3 Pfx (fst (Fr 3 FS (v3 0 0 0) [] 0))) (v2 0 0)
  /\ veq 2 (mv 3 Pfx (fst (Fr 3 FS (v3 0 0 1) [] 0))) (v2 1 0)
  /\ fst (decide 3 2 2 2 Pfx Dfx FAp) = Residual (TApp 0 0)
  /\ leq (snd (Fr 3 FAp (v3 0 0 0) [] 0)) [0] /\ leq (snd (Fr 3 FAp (v3 0 0 1) [] 0)) [1]
  /\ fst (decide 3 2 2 2 Pfx Dfx FL) = Residual (TLin 0)
  /\ veq 1 (fst (obs 3 FL (v3 0 0 0) 0)) (fun _ => 0) /\ veq 1 (fst (obs 3 FL (v3 0 0 1) 0)) (fun _ => 1)
  /\ fst (decide 3 2 2 2 Pfx Dfx FQ) = Residual (TQuad 0 0)
  /\ leq (snd (obs 3 FQ (v3 0 0 0) 0)) [0] /\ leq (snd (obs 3 FQ (v3 0 0 1) 0)) [1]
  (* off-diagonal append form: (0,e_2) does not separate, (e_0,e_0+e_2) does *)
  /\ fst (decide 3 2 2 2 Pfx Dfx FO) = Residual (TApp 0 0)
  /\ veq 3 (col (Nres 2 Pfx Dfx) 2) (e 2)
  /\ leq (snd (Fr 3 FO vzero [] 0)) [0] /\ leq (snd (Fr 3 FO (e 2) [] 0)) [0]
  /\ leq (snd (Fr 3 FO (e 0) [] 0)) [0] /\ leq (snd (Fr 3 FO (vadd (e 0) (e 2)) [] 0)) [2]
  /\ veq 2 (mv 3 Pfx (e 0)) (mv 3 Pfx (vadd (e 0) (e 2))).
Proof.
  assert (HsO : Forall (sym 3) [Ozero]) by (constructor; [apply sym3; vm_compute; reflexivity|constructor]).
  assert (HsK : Forall (sym 3) [Kfx]) by (constructor; [apply sym3; vm_compute; reflexivity|constructor]).
  assert (Hc : carrier 3 2 2 1 Ffx) by (apply carrier_fx; assumption).
  assert (Hscan : fst (scan (evalb 3 2 Pfx Dfx Ffx) (tests 2 2 Ffx) 0) = None)
    by (vm_compute; reflexivity).
  assert (Hadm : admitted 3 2 2 2 Pfx Dfx Ffx).
  { apply tests_admitted. intros t Ht. apply evalb_spec.
    apply (proj1 (scan_none _ _ 0) Hscan). exact Ht. }
  assert (Hmode : forall T, fmode Ffx T = 1%nat <-> (T <> [] /\ 0 < last T 0)).
  { intros T. induction T as [|x T _] using rev_ind.
    - split; [intros H; vm_compute in H; discriminate|intros [H _]; congruence].
    - pose proof (fmode_fx_range T) as HT.
      assert (E : fmode Ffx (T ++ [x]) = delta_fx (fmode Ffx T) (sgn3 x)).
      { unfold fmode, mode. rewrite advance_app. reflexivity. }
      rewrite E, last_last. pose proof (sgn3_lt3 x) as Hs. rewrite <- sgn3_pos.
      split.
      + intros H. split; [destruct T; discriminate|].
        unfold delta_fx in H. destruct (fmode Ffx T) as [|[|]]; [| |lia];
          destruct (sgn3 x) as [|[|[|]]]; simpl in H; try discriminate; try reflexivity; lia.
      + intros [_ H]. rewrite H. unfold delta_fx.
        destruct (fmode Ffx T) as [|[|]]; [reflexivity|reflexivity|lia]. }
  split; [exact Hc|].
  split; [apply meqb_spec; vm_compute; reflexivity|].
  split; [exact Hadm|].
  split; [unfold decide; rewrite Hscan; reflexivity|].
  split; [apply meqb_spec; vm_compute; reflexivity|].
  split; [apply meqb_spec; vm_compute; reflexivity|].
  split; [apply mleqb_spec; vm_compute; reflexivity|].
  split; [apply mleqb_spec; vm_compute; reflexivity|].
  split; [apply mleqb_spec; vm_compute; reflexivity|].
  split; [apply mleqb_spec; vm_compute; reflexivity|].
  split; [apply meqb_spec; vm_compute; reflexivity|].
  split; [apply meqb_spec; vm_compute; reflexivity|].
  split; [apply mleqb_spec; vm_compute; reflexivity|].
  split; [apply mleqb_spec; vm_compute; reflexivity|].
  split; [exact Hmode|].
  split; [vm_compute; reflexivity|].
  split.
  { intros T. pose proof (fmode_fx_range T) as HT.
    unfold fmode, mode. rewrite advance_app. fold (mode (fdelta Ffx) (fm0 Ffx) T).
    fold (fmode Ffx T). destruct (fmode Ffx T) as [|[|]]; [reflexivity|reflexivity|lia]. }
  split; [apply row_okb_spec; vm_compute; reflexivity|].
  split; [apply row_okb_spec; vm_compute; reflexivity|].
  split; [apply row_okb_spec; vm_compute; reflexivity|].
  split; [apply row_okb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply veqb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  split; [apply carrier_fx; assumption|].
  split; [apply carrier_fx; [constructor; [apply sym3; vm_compute; reflexivity|constructor]|assumption]|].
  split; [apply carrier_fx; assumption|].
  split; [apply carrier_fx; [assumption|constructor; [apply sym3; vm_compute; reflexivity|constructor]]|].
  split; [apply carrier_fx; [constructor; [apply sym3; vm_compute; reflexivity|constructor]|assumption]|].
  split; [apply veqb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply veqb_spec; vm_compute; reflexivity|].
  split; [apply veqb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply veqb_spec; vm_compute; reflexivity|].
  split; [apply veqb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply veqb_spec; vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  split; [apply leqb_spec; vm_compute; reflexivity|].
  apply veqb_spec; vm_compute; reflexivity.
Qed.
