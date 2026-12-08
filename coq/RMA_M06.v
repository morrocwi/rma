(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check, addendum M06 (docs/STATEMENTS_M05_M06.md, C15.x):
   counted exact rational kernels, three labelled execution methods,
   logical storage and payload accounting, frozen workload table.
   Every count below is a theorem about an executable definition.
   Exact Q only; rational results are reduced with Qred (canonical
   representative), which changes no rational value.
   Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith ZArith NArith Setoid Morphisms
  Permutation Lqa Qabs.
From RMA Require Import RMA_M00_Base RMA_M01_Scalar.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* D56.6: counted dense kernels                                        *)
(* ------------------------------------------------------------------ *)

(* Counter pair (multiplications, additions). *)
Definition C := (nat * nat)%type.
Definition cplus (a b : C) : C := (fst a + fst b, snd a + snd b)%nat.

(* Exact rational operations; Qred returns the canonical representative. *)
Definition qa (x y : Q) : Q := Qred (x + y).
Definition qm (x y : Q) : Q := Qred (x * y).

(* acc=0; for i: acc = acc + u[i]*v[i]; one multiplication and one
   addition per term, zero terms included. *)
Fixpoint cdot_go (acc : Q) (u v : list Q) (cnt : C) : Q * C :=
  match u, v with
  | x :: u', y :: v' => cdot_go (qa acc (qm x y)) u' v' (S (fst cnt), S (snd cnt))
  | _, _ => (acc, cnt)
  end.
Definition cdot (u v : list Q) : Q * C := cdot_go 0 u v (0, 0)%nat.

Fixpoint cmap {X Y : Type} (f : X -> Y * C) (l : list X) : list Y * C :=
  match l with
  | [] => ([], (0, 0)%nat)
  | x :: l' => let r := f x in let rs := cmap f l' in (fst r :: fst rs, cplus (snd r) (snd rs))
  end.

Definition cmv (A : list (list Q)) (z : list Q) : list Q * C := cmap (fun row => cdot row z) A.
(* Transposition: indexing only, no counted operation. *)
Definition transposeL (q : nat) (B : list (list Q)) : list (list Q) :=
  map (fun j => map (fun row => nth j row 0) B) (seq 0 q).
Definition cmm (q : nat) (A B : list (list Q)) : list (list Q) * C :=
  cmap (fun row => cmap (fun col => cdot row col) (transposeL q B)) A.

Lemma cdot_go_count : forall u v acc m a t,
  length u = t -> length v = t -> snd (cdot_go acc u v (m, a)) = (m + t, a + t)%nat.
Proof.
  induction u as [|x u IH]; intros v acc m a t Hu Hv; destruct v as [|y v]; simpl in *; subst;
    try discriminate; [f_equal; lia|].
  injection Hv as Hv. rewrite (IH v _ (S m) (S a) (length u) eq_refl Hv). f_equal; lia.
Qed.

Lemma cmap_count : forall {X Y : Type} (f : X -> Y * C) l c0,
  (forall x, In x l -> snd (f x) = c0) ->
  snd (cmap f l) = (length l * fst c0, length l * snd c0)%nat.
Proof.
  intros X Y f l c0 H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption).
  unfold cplus. simpl. f_equal.
Qed.

Lemma cmap_length : forall {X Y : Type} (f : X -> Y * C) l, length (fst (cmap f l)) = length l.
Proof. intros. induction l; simpl; congruence. Qed.

Lemma cmap_fst : forall {X Y : Type} (f : X -> Y * C) l, fst (cmap f l) = map (fun x => fst (f x)) l.
Proof. intros. induction l; simpl; congruence. Qed.

(* RMA-C15.1 *)
Theorem rma_c15_1_primitive_counts :
  (forall u v t, length u = t -> length v = t -> snd (cdot u v) = (t, t))
  /\ (forall A z p t, length A = p -> Forall (fun row => length row = t) A -> length z = t ->
        snd (cmv A z) = (p * t, p * t)%nat)
  /\ (forall A B p t q, length A = p -> Forall (fun row => length row = t) A ->
        length B = t -> Forall (fun row => length row = q) B ->
        snd (cmm q A B) = (p * t * q, p * t * q)%nat).
Proof.
  assert (D : forall u v t, length u = t -> length v = t -> snd (cdot u v) = (t, t)).
  { intros u v t Hu Hv. unfold cdot. rewrite (cdot_go_count u v 0 0 0 t Hu Hv). reflexivity. }
  split; [exact D|]. split.
  - intros A z p t HA Hr Hz. unfold cmv. rewrite (cmap_count _ _ (t, t)).
    + simpl. subst. reflexivity.
    + intros row Hin. apply D; [|exact Hz]. rewrite Forall_forall in Hr. apply Hr, Hin.
  - intros A B p t q HA Hr HB HBr. unfold cmm.
    rewrite (cmap_count _ _ (t * q, t * q)%nat).
    + simpl. subst. f_equal; lia.
    + intros row Hin. rewrite (cmap_count _ _ (t, t)).
      * unfold transposeL. rewrite length_map, length_seq. simpl. f_equal; nia.
      * intros col Hc. apply D.
        -- rewrite Forall_forall in Hr. apply Hr, Hin.
        -- unfold transposeL in Hc. apply in_map_iff in Hc. destruct Hc as [j [<- _]].
           rewrite length_map. exact HB.
Qed.

(* Value of a counted dot. *)
Fixpoint ldot (u v : list Q) : Q :=
  match u, v with x :: u', y :: v' => x * y + ldot u' v' | _, _ => 0 end.

Lemma cdot_go_val : forall u v acc c, fst (cdot_go acc u v c) == acc + ldot u v.
Proof.
  induction u as [|x u IH]; intros v acc c; destruct v as [|y v]; simpl; try ring.
  rewrite IH. unfold qa, qm. rewrite !Qred_correct. ring.
Qed.

Lemma cdot_val : forall u v, fst (cdot u v) == ldot u v.
Proof. intros. unfold cdot. rewrite cdot_go_val. ring. Qed.

(* ------------------------------------------------------------------ *)
(* D56.5: input and the independent scalar reference recurrence        *)
(* ------------------------------------------------------------------ *)

Definition mat2 (A : mat) : list (list Q) :=
  [[Qred (A 0%nat 0%nat); Qred (A 0%nat 1%nat)]; [Qred (A 1%nat 0%nat); Qred (A 1%nat 1%nat)]].

(* A word is a list of scalar generator pairs (k, lambda). *)
Definition matA (kl : Q * Q) : list (list Q) := mat2 (sA (fst kl) (snd kl)).
Definition matH (kl : Q * Q) : list (list Q) := mat2 (sH (fst kl) (snd kl)).

(* u = x + ((1-lambda)*(x-y) - k*x)/(1+lambda); rho = lambda*(u-y)^2. *)
Definition ref_u (k l x y : Q) : Q := Qred (x + ((1 - l) * (x - y) - k * x) / (1 + l)).
Definition ref_step (st : Q * Q * list Q) (kl : Q * Q) : Q * Q * list Q :=
  let '(x, y, T) := st in
  let u := ref_u (fst kl) (snd kl) x y in
  (u, x, T ++ [Qred (snd kl * ((u - y) * (u - y)))]).
Definition ref_run (word : list (Q * Q)) (x y : Q) : Q * Q * list Q :=
  fold_left ref_step word (x, y, []).
(* Reference output: final (x,y) followed by the n ordered records. *)
Definition ref_out (word : list (Q * Q)) (z : list Q) : list Q :=
  let '(x, y, T) := ref_run word (nth 0 z 0) (nth 1 z 0) in [x; y] ++ T.

(* Exact error: finite sum of absolute component differences. *)
Fixpoint err (v w : list Q) : Q :=
  match v, w with a :: v', b :: w' => Qred (Qabs (a - b) + err v' w') | _, _ => 0 end.

Lemma err_zero : forall v w, leq v w -> err v w == 0.
Proof.
  intros v w H. induction H as [|a b v w Hab _ IH]; cbn [err]; [reflexivity|].
  rewrite Qred_correct, IH. rewrite (Qabs_wd (a - b) 0) by (rewrite Hab; ring). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* D56.7, method D: direct dense step                                  *)
(* ------------------------------------------------------------------ *)

Definition dstep (st : list Q * list Q * C) (kl : Q * Q) : list Q * list Q * C :=
  let '(z, T, c) := st in
  let hz := cmv (matH kl) z in
  let rho := cdot z (fst hz) in
  let z' := cmv (matA kl) z in
  (fst z', T ++ [fst rho], cplus c (cplus (snd hz) (cplus (snd rho) (snd z')))).
Definition drun (word : list (Q * Q)) (z : list Q) : list Q * list Q * C :=
  fold_left dstep word (z, [], ((0, 0)%nat : C)).
Definition D_eval (word : list (Q * Q)) (seeds : list (list Q)) : list (list Q * list Q) * C :=
  cmap (fun z => let '(z', T, c) := drun word z in ((z', T), c)) seeds.
Definition out_list (o : list Q * list Q) : list Q := fst o ++ snd o.

(* ------------------------------------------------------------------ *)
(* D56.7, methods F and S: precomposed quadratic coordinates           *)
(* ------------------------------------------------------------------ *)

Record pst := mkP {
  pU : list (list Q);       (* current U *)
  prows : list (list Q);    (* prepared rows w, length 3 each *)
  pc : C;                   (* counters *)
  ptm : list Q;             (* cumulative 2-by-2 product entries *)
  ptr : list Q              (* cumulative full three-entry rows *)
}.

Definition I2 : list (list Q) := [[1; 0]; [0; 1]].

Definition pstep (st : pst) (kl : Q * Q) : pst :=
  let U := pU st in
  let UtH := cmm 2 (transposeL 2 U) (matH kl) in
  let J := cmm 2 (fst UtH) U in
  let j := fst J in
  let w := [nth 0 (nth 0 j []) 0; qm 2 (nth 1 (nth 0 j []) 0); nth 1 (nth 1 j []) 0] in
  let U' := cmm 2 (matA kl) U in
  mkP (fst U') (prows st ++ [w])
      (cplus (pc st) (cplus (snd UtH) (cplus (snd J) (cplus (1, 0)%nat (snd U')))))
      (ptm st ++ concat (fst UtH) ++ concat j ++ concat (fst U'))
      (ptr st ++ w).

Definition prep (word : list (Q * Q)) : pst := fold_left pstep word (mkP I2 [] (0, 0)%nat [] []).

Definition pairs3 : list (nat * nat) := [(0, 0); (0, 1); (1, 1)]%nat.
Definition sel_full : list nat := [0; 1; 2]%nat.

Definition omitted (sel : list nat) : list nat :=
  filter (fun c => negb (existsb (Nat.eqb c) sel)) sel_full.
(* Omission check: each omitted coefficient of every prepared row is 0;
   returns the verdict and the number of rational zero-comparisons. *)
Definition ocheck (rows : list (list Q)) (sel : list nat) : bool * nat :=
  (forallb (fun w => forallb (fun c => Qeq_bool (nth c w 0) 0) (omitted sel)) rows,
   (length rows * length (omitted sel))%nat).
Definition selrow (sel : list nat) (w : list Q) : list Q := map (fun c => nth c w 0) sel.

(* Retained prepared parameters: final U and the selected decoder rows. *)
Definition prepS (word : list (Q * Q)) (sel : list nat) : list (list Q) * list (list Q) :=
  (pU (prep word), map (selrow sel) (prows (prep word))).

Definition evalS1 (U : list (list Q)) (rows : list (list Q)) (sel : list nat) (z : list Q)
  : (list Q * list Q) * C :=
  let e := cmv U z in
  let v := cmap (fun c => let '(i, j) := nth c pairs3 (0, 0)%nat in
                          (qm (nth i z 0) (nth j z 0), (1, 0)%nat)) sel in
  let T := cmap (fun w => cdot w (fst v)) rows in
  ((fst e, fst T), cplus (snd e) (cplus (snd v) (snd T))).

Definition S_eval (word : list (Q * Q)) (sel : list nat) (seeds : list (list Q))
  : list (list Q * list Q) * C :=
  let '(U, rows) := prepS word sel in cmap (evalS1 U rows sel) seeds.

(* ------------------------------------------------------------------ *)
(* Symbolic 2-by-2 evaluation lemmas                                   *)
(* ------------------------------------------------------------------ *)

(* ------------------------------------------------------------------ *)
(* RMA-C15.2: direct kernel output and operation count                 *)
(* ------------------------------------------------------------------ *)

Lemma dstep_shape : forall x y T c kl,
  exists x' y' rho, dstep ([x; y], T, c) kl = ([x'; y'], T ++ [rho], cplus c (10, 10)%nat)
    /\ x' == sA (fst kl) (snd kl) 0%nat 0%nat * x + sA (fst kl) (snd kl) 0%nat 1%nat * y
    /\ y' == sA (fst kl) (snd kl) 1%nat 0%nat * x + sA (fst kl) (snd kl) 1%nat 1%nat * y
    /\ rho == quad 2 (sH (fst kl) (snd kl)) (v2 x y).
Proof.
  intros x y T c [k l]. do 3 eexists. split; [reflexivity|].
  unfold matA, matH, mat2, cmv. cbn [cmap fst snd].
  rewrite !cdot_val. cbn [ldot cmap fst snd]. rewrite !cdot_val. cbn [ldot]. rewrite !Qred_correct.
  unfold quad, v2. cbn [sum fst snd]. repeat split; ring.
Qed.

Lemma ref_u_su : forall k l x y, c9_domain k l -> ref_u k l x y == su k l x y.
Proof.
  intros k l x y Hd. pose proof (c9_den k l Hd) as Hn.
  destruct (rma_c9_1_scalar_residual k l x y Hd) as [_ [_ Hu]].
  unfold ref_u. rewrite Qred_correct.
  setoid_replace ((1 - l) * (x - y) - k * x) with ((1 + l) * (su k l x y - x)) by (rewrite Hu; ring).
  field. exact Hn.
Qed.

Lemma drun_ok : forall word x y T c x0 y0 T0,
  Forall (fun kl => c9_domain (fst kl) (snd kl)) word ->
  x == x0 -> y == y0 -> leq T T0 ->
  exists x' y' T' c',
    fold_left dstep word ([x; y], T, c) = ([x'; y'], T', c')
    /\ c' = cplus c (10 * length word, 10 * length word)%nat
    /\ (let '(xr, yr, Tr) := fold_left ref_step word (x0, y0, T0) in
        x' == xr /\ y' == yr /\ leq T' Tr).
Proof.
  induction word as [|[k l] word IH]; intros x y T c x0 y0 T0 Hw Hx Hy HT.
  - exists x, y, T, c. split; [reflexivity|]. split; [destruct c; unfold cplus; simpl; f_equal; lia|].
    simpl. auto.
  - inversion Hw as [|? ? Hd Hw']; subst. simpl in Hd.
    destruct (dstep_shape x y T c (k, l)) as [x1 [y1 [rho [Hs [Hx1 [Hy1 Hr]]]]]].
    change (fold_left dstep ((k, l) :: word) ([x; y], T, c))
      with (fold_left dstep word (dstep ([x; y], T, c) (k, l))). rewrite Hs.
    change (fold_left ref_step ((k, l) :: word) (x0, y0, T0))
      with (fold_left ref_step word (ref_u k l x0 y0, x0,
              T0 ++ [Qred (l * ((ref_u k l x0 y0 - y0) * (ref_u k l x0 y0 - y0)))])).
    destruct (IH x1 y1 (T ++ [rho]) (cplus c (10, 10)%nat) (ref_u k l x0 y0) x0
                (T0 ++ [Qred (l * ((ref_u k l x0 y0 - y0) * (ref_u k l x0 y0 - y0)))]) Hw')
      as [x' [y' [T' [c' [H1 [H2 H3]]]]]].
    + rewrite ref_u_su by exact Hd. rewrite Hx1. unfold sA, su. cbn [m2 fst snd]. rewrite Hx, Hy. ring.
    + rewrite Hy1. unfold sA. cbn [m2 fst snd]. rewrite Hx. ring.
    + apply leq_app; [exact HT|]. constructor; [|constructor].
      rewrite Qred_correct, Hr. cbn [fst snd].
      destruct (rma_c9_3_quadratic_append k l x y Hd) as [_ [Hq _]]. rewrite Hq.
      rewrite ref_u_su by exact Hd. unfold srho, su. rewrite Hx, Hy. reflexivity.
    + exists x', y', T', c'. split; [exact H1|]. split.
      * rewrite H2. destruct c. unfold cplus. simpl. f_equal; lia.
      * exact H3.
Qed.

Definition seed2 (z : list Q) : Prop := exists x y, z = [x; y].

Theorem rma_c15_2_direct_counts : forall word seeds,
  Forall (fun kl => c9_domain (fst kl) (snd kl)) word ->
  Forall seed2 seeds ->
  Forall2 (fun o z => leq (out_list o) (ref_out word z)) (fst (D_eval word seeds)) seeds
  /\ snd (D_eval word seeds) = (10 * length word * length seeds, 10 * length word * length seeds)%nat
  /\ (0, 0)%nat = (0 * length word, 0 * length word)%nat.
Proof.
  intros word seeds Hw Hs. split; [|split; [|reflexivity]].
  - induction Hs as [|z seeds [x [y ->]] Hs IH]; [constructor|].
    unfold D_eval in *. cbn [cmap fst]. constructor; [|exact IH].
    destruct (drun_ok word x y [] ((0, 0)%nat : C) x y [] Hw (Qeq_refl _) (Qeq_refl _) (leq_refl _))
      as [x' [y' [T' [c' [H1 [_ H3]]]]]].
    unfold drun. rewrite H1. unfold ref_out, ref_run. cbn [nth].
    destruct (fold_left ref_step word (x, y, [])) as [[xr yr] Tr].
    destruct H3 as [Hx [Hy HT]]. unfold out_list. cbn [fst snd app].
    constructor; [exact Hx|]. constructor; [exact Hy|]. exact HT.
  - unfold D_eval. rewrite (cmap_count _ _ (10 * length word, 10 * length word)%nat).
    + simpl. f_equal; lia.
    + intros z Hz. rewrite Forall_forall in Hs. destruct (Hs z Hz) as [x [y ->]].
      destruct (drun_ok word x y [] ((0, 0)%nat : C) x y [] Hw (Qeq_refl _) (Qeq_refl _) (leq_refl _))
        as [x' [y' [T' [c' [H1 [H2 _]]]]]].
      unfold drun. rewrite H1. cbn [fst snd]. rewrite H2. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C15.3: precomposed kernels F and S, output and operation count  *)
(* ------------------------------------------------------------------ *)

Lemma cdot2 : forall p q r t, fst (cdot [p; q] [r; t]) = qa (qa 0 (qm p r)) (qm q t).
Proof. reflexivity. Qed.

Ltac qsimp := cbn [pU prows pc ptm ptr map nth fst snd cmap app];
  repeat rewrite cdot2; unfold qm, qa; rewrite ?Qred_correct.

(* Value of a prepared row on (x,y): w0*x*x + w1*x*y + w2*y*y. *)
Definition qform (w : list Q) (x y : Q) : Q :=
  nth 0 w 0 * (x * x) + nth 1 w 0 * (x * y) + nth 2 w 0 * (y * y).

Lemma pstep_val : forall a b c e rows cnt tm tr k l,
  exists a' b' c' e' w0 w1 w2 L12,
    pstep (mkP [[a; b]; [c; e]] rows cnt tm tr) (k, l)
      = mkP [[a'; b']; [c'; e']] (rows ++ [[w0; w1; w2]]) (cplus cnt (25, 24)%nat)
            (tm ++ L12) (tr ++ [w0; w1; w2])
    /\ length L12 = 12%nat
    /\ a' == sA k l 0%nat 0%nat * a + sA k l 0%nat 1%nat * c
    /\ b' == sA k l 0%nat 0%nat * b + sA k l 0%nat 1%nat * e
    /\ c' == sA k l 1%nat 0%nat * a + sA k l 1%nat 1%nat * c
    /\ e' == sA k l 1%nat 0%nat * b + sA k l 1%nat 1%nat * e
    /\ forall x y, qform [w0; w1; w2] x y == quad 2 (sH k l) (v2 (a * x + b * y) (c * x + e * y)).
Proof.
  intros. do 8 eexists. split; [reflexivity|]. split; [reflexivity|].
  unfold matA, matH, mat2, cmm, transposeL, qform. cbn [cmap map seq nth fst snd app].
  split; [|split; [|split; [|split]]]; [| | | |intros x y];
    qsimp; unfold sH, sA, quad, v2; cbn [sum m2 nth]; ring.
Qed.

Definition c9dom (kl : Q * Q) : Prop := c9_domain (fst kl) (snd kl).

Lemma ref_run_snoc : forall word kl x y,
  ref_run (word ++ [kl]) x y = ref_step (ref_run word x y) kl.
Proof. intros. unfold ref_run. rewrite fold_left_app. reflexivity. Qed.

Lemma prep_snoc : forall word kl, prep (word ++ [kl]) = pstep (prep word) kl.
Proof. intros. unfold prep. rewrite fold_left_app. reflexivity. Qed.

Lemma prep_inv : forall word, Forall c9dom word ->
  exists a b c e, pU (prep word) = [[a; b]; [c; e]]
    /\ pc (prep word) = (25 * length word, 24 * length word)%nat
    /\ length (prows (prep word)) = length word
    /\ Forall (fun w => length w = 3%nat) (prows (prep word))
    /\ length (ptm (prep word)) = (12 * length word)%nat
    /\ length (ptr (prep word)) = (3 * length word)%nat
    /\ (forall x y, let '(xr, yr, Tr) := ref_run word x y in
          xr == a * x + b * y /\ yr == c * x + e * y
          /\ leq (map (fun w => qform w x y) (prows (prep word))) Tr).
Proof.
  induction word as [|kl word IH] using rev_ind; intros Hw.
  - exists 1, 0, 0, 1. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor|]. split; [reflexivity|]. split; [reflexivity|].
    intros x y. unfold ref_run. simpl fold_left. split; [ring|]. split; [ring|]. constructor.
  - apply Forall_app in Hw. destruct Hw as [Hw Hkl]. inversion Hkl as [|? ? Hd _]; subst.
    destruct (IH Hw) as [a [b [c [e [HU [Hc [Hl [Hr3 [Htm [Htr Href]]]]]]]]]].
    destruct kl as [k l]. unfold c9dom in Hd. simpl in Hd.
    destruct (prep word) as [U rows cnt tm tr] eqn:Hp. simpl in HU, Hc, Hl, Hr3, Htm, Htr, Href. subst U.
    destruct (pstep_val a b c e rows cnt tm tr k l)
      as [a' [b' [c' [e' [w0 [w1 [w2 [L12 [Hs [HL [Ha [Hb [Hc' [He Hq]]]]]]]]]]]]]].
    exists a', b', c', e'. rewrite prep_snoc, Hp, Hs. cbn [pU pc prows ptm ptr].
    rewrite !length_app. simpl length.
    split; [reflexivity|]. split; [rewrite Hc; unfold cplus; simpl; f_equal; lia|].
    split; [lia|]. split; [apply Forall_app; split; [exact Hr3|constructor; [reflexivity|constructor]]|].
    split; [lia|]. split; [lia|].
    intros x y. rewrite ref_run_snoc. specialize (Href x y).
    destruct (ref_run word x y) as [[xr yr] Tr]. destruct Href as [Hx [Hy HT]].
    unfold ref_step. cbn [fst snd].
    split; [|split].
    + rewrite ref_u_su by exact Hd. rewrite Ha, Hb. unfold su, sA. cbn [m2]. rewrite Hx, Hy. ring.
    + rewrite Hc', He, Hx. unfold sA. cbn [m2]. ring.
    + rewrite map_app. apply leq_app; [exact HT|]. cbn [map]. constructor; [|constructor].
      rewrite Hq. rewrite Qred_correct. rewrite ref_u_su by exact Hd.
      destruct (rma_c9_3_quadratic_append k l (a * x + b * y) (c * x + e * y) Hd) as [_ [Hq3 _]].
      rewrite Hq3. unfold srho, su. rewrite Hx, Hy. reflexivity.
Qed.

Fixpoint lsumn (F : nat -> Q) (l : list nat) : Q :=
  match l with [] => 0 | c :: l' => F c + lsumn F l' end.

Lemma ldot_map : forall (f g : nat -> Q) l,
  ldot (map f l) (map g l) == lsumn (fun c => f c * g c) l.
Proof. intros f g l. induction l as [|x l IH]; cbn [map ldot lsumn]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma lsumn_perm : forall F l l', Permutation l l' -> lsumn F l == lsumn F l'.
Proof.
  intros F l l' H. induction H; cbn [lsumn]; try reflexivity.
  - rewrite IHPermutation. reflexivity.
  - ring.
  - rewrite IHPermutation1. exact IHPermutation2.
Qed.

Lemma lsumn_filter : forall F (p : nat -> bool) l,
  (forall c, In c l -> p c = false -> F c == 0) -> lsumn F (filter p l) == lsumn F l.
Proof.
  intros F p l H. induction l as [|x l IH]; [reflexivity|].
  assert (IH' : lsumn F (filter p l) == lsumn F l)
    by (apply IH; intros c Hc Hp; apply H; [right; exact Hc|exact Hp]).
  change (filter p (x :: l)) with (if p x then x :: filter p l else filter p l).
  change (lsumn F (x :: l)) with (F x + lsumn F l).
  destruct (p x) eqn:Ep.
  - change (lsumn F (x :: filter p l)) with (F x + lsumn F (filter p l)). rewrite IH'. reflexivity.
  - rewrite IH', (H x (or_introl eq_refl) Ep). ring.
Qed.

Definition insel (sel : list nat) (c : nat) : bool := existsb (Nat.eqb c) sel.

Lemma insel_spec : forall sel c, insel sel c = true <-> In c sel.
Proof.
  intros sel c. unfold insel. rewrite existsb_exists. split.
  - intros [x [Hx E]]. apply Nat.eqb_eq in E. subst. exact Hx.
  - intros H. exists c. split; [exact H|apply Nat.eqb_refl].
Qed.

Lemma sel_perm : forall sel, NoDup sel -> Forall (fun c => (c < 3)%nat) sel ->
  Permutation sel (filter (insel sel) sel_full).
Proof.
  intros sel Hn Hb. apply NoDup_Permutation; [exact Hn| |].
  - apply NoDup_filter. unfold sel_full. repeat constructor; simpl; intuition lia.
  - intros c. rewrite filter_In, insel_spec. split; [|tauto].
    intros Hc. split; [|exact Hc]. rewrite Forall_forall in Hb. specialize (Hb c Hc).
    unfold sel_full. simpl. lia.
Qed.

Lemma filter_split_len : forall (p : nat -> bool) l,
  (length (filter p l) + length (filter (fun c => negb (p c)) l) = length l)%nat.
Proof. intros p l. induction l as [|x l IH]; simpl; [reflexivity|]. destruct (p x); simpl; lia. Qed.

Lemma omitted_len : forall sel, NoDup sel -> Forall (fun c => (c < 3)%nat) sel ->
  length (omitted sel) = (3 - length sel)%nat.
Proof.
  intros sel Hn Hb. pose proof (Permutation_length (sel_perm sel Hn Hb)) as E.
  pose proof (filter_split_len (insel sel) sel_full) as F.
  change (length sel_full) with 3%nat in F.
  change (omitted sel) with (filter (fun c => negb (insel sel c)) sel_full). lia.
Qed.

(* Selected decoder dot equals the full quadratic form when every omitted
   coefficient is zero. *)
Lemma sel_dot : forall sel w x y, NoDup sel -> Forall (fun c => (c < 3)%nat) sel ->
  (forall c, In c (omitted sel) -> nth c w 0 == 0) ->
  ldot (selrow sel w)
       (map (fun c => fst (let '(i, j) := nth c pairs3 (0, 0)%nat in
                           (qm (nth i [x; y] 0) (nth j [x; y] 0), (1, 0)%nat))) sel)
  == qform w x y.
Proof.
  intros sel w x y Hn Hb Hz. unfold selrow. rewrite ldot_map.
  set (F := fun c => nth c w 0 * fst (let '(i, j) := nth c pairs3 (0, 0)%nat in
                       (qm (nth i [x; y] 0) (nth j [x; y] 0), (1, 0)%nat))).
  change (lsumn F sel == qform w x y).
  rewrite (lsumn_perm F _ _ (sel_perm sel Hn Hb)).
  rewrite lsumn_filter.
  - unfold F, sel_full, qform, pairs3, qm. cbn [lsumn nth fst]. rewrite !Qred_correct. ring.
  - intros c Hc Hp. unfold F. rewrite (Hz c).
    + ring.
    + unfold omitted. apply filter_In. split; [exact Hc|]. fold (insel sel c). rewrite Hp. reflexivity.
Qed.

Lemma ocheck_zero : forall rows sel, fst (ocheck rows sel) = true ->
  forall w, In w rows -> forall c, In c (omitted sel) -> nth c w 0 == 0.
Proof.
  intros rows sel H w Hw c Hc. unfold ocheck in H. simpl in H.
  rewrite forallb_forall in H. specialize (H w Hw). rewrite forallb_forall in H.
  apply Qeq_bool_iff. apply H. exact Hc.
Qed.

Lemma leq_map_in : forall (F G : list Q -> Q) l L,
  (forall w, In w l -> F w == G w) -> leq (map G l) L -> leq (map F l) L.
Proof.
  intros F G l. induction l as [|w l IH]; intros L H HL; inversion HL; subst; simpl; constructor.
  - rewrite H by (left; reflexivity). assumption.
  - apply IH; [intros; apply H; right; assumption|assumption].
Qed.

Theorem rma_c15_3_precomposed_counts : forall word sel seeds,
  Forall c9dom word -> Forall seed2 seeds ->
  NoDup sel -> Forall (fun c => (c < 3)%nat) sel ->
  (forall w, In w (prows (prep word)) -> forall c, In c (omitted sel) -> nth c w 0 == 0) ->
  pc (prep word) = (25 * length word, 24 * length word)%nat
  /\ Forall2 (fun o z => leq (out_list o) (ref_out word z)) (fst (S_eval word sel seeds)) seeds
  /\ snd (S_eval word sel seeds)
     = (length seeds * (4 + length sel + length word * length sel),
        length seeds * (4 + length word * length sel))%nat
  /\ snd (ocheck (prows (prep word)) sel) = (length word * (3 - length sel))%nat
  /\ pU (prep []) = I2.
Proof.
  intros word sel seeds Hw Hs Hn Hb Hz.
  destruct (prep_inv word Hw) as [a [b [c0 [e0 [HU [Hc [Hl [Hr3 [_ [_ Href]]]]]]]]]].
  split; [exact Hc|]. split; [|split; [|split; [|reflexivity]]].
  - unfold S_eval, prepS. induction Hs as [|z seeds [x [y ->]] Hs IH]; [constructor|].
    cbn [cmap fst]. constructor; [|exact IH].
    unfold evalS1. rewrite HU. specialize (Href x y). unfold ref_out, ref_run in *. cbn [nth].
    destruct (fold_left ref_step word (x, y, [])) as [[xr yr] Tr].
    destruct Href as [Hx [Hy HT]]. unfold out_list, cmv. cbn [cmap fst snd app].
    constructor; [qsimp; rewrite Hx; ring|]. constructor; [qsimp; rewrite Hy; ring|].
    rewrite cmap_fst, map_map. rewrite cmap_fst.
    apply (leq_map_in _ (fun w => qform w x y)); [|exact HT].
    intros w Hw'. rewrite cdot_val. apply sel_dot; auto.
  - unfold S_eval, prepS. rewrite HU.
    rewrite (cmap_count _ _ (4 + length sel + length word * length sel,
                             4 + length word * length sel)%nat); [reflexivity|].
    intros z Hz'. rewrite Forall_forall in Hs. destruct (Hs z Hz') as [x [y ->]].
    unfold evalS1, cmv. cbn [cmap snd fst].
    rewrite (cmap_count (fun c => let '(i, j) := nth c pairs3 (0, 0)%nat in
                          (qm (nth i [x; y] 0) (nth j [x; y] 0), (1, 0)%nat)) sel (1, 0)%nat).
    2:{ intros c _. destruct (nth c pairs3 (0, 0)%nat). reflexivity. }
    rewrite (cmap_count _ _ (length sel, length sel)).
    + rewrite length_map, Hl. unfold cplus, cdot. cbn. f_equal; lia.
    + intros w Hw'. apply in_map_iff in Hw'. destruct Hw' as [w0 [<- _]].
      apply (proj1 rma_c15_1_primitive_counts).
      * unfold selrow. apply length_map.
      * rewrite cmap_length. reflexivity.
  - unfold ocheck. simpl. rewrite Hl, omitted_len by assumption. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C15.4: declared coordinate-selection admission                  *)
(* ------------------------------------------------------------------ *)

Definition rotdom (kl : Q * Q) : Prop := fst kl == 2 /\ c9dom kl.

Lemma rot_inv : forall word, Forall rotdom word ->
  exists a b c e, pU (prep word) = [[a; b]; [c; e]]
    /\ ((b == 0 /\ c == 0) \/ (a == 0 /\ e == 0))
    /\ Forall (fun w => nth 1 w 0 == 0) (prows (prep word)).
Proof.
  induction word as [|kl word IH] using rev_ind; intros Hw.
  - exists 1, 0, 0, 1. split; [reflexivity|]. split; [left; split; reflexivity|constructor].
  - apply Forall_app in Hw. destruct Hw as [Hw Hkl]. inversion Hkl as [|? ? [Hk Hd] _]; subst.
    destruct (IH Hw) as [a [b [c [e [HU [Hpat Hrows]]]]]].
    destruct kl as [k l]. cbn [fst] in Hk.
    destruct (prep word) as [U rows cnt tm tr] eqn:Hp. simpl in HU, Hrows. subst U.
    destruct (pstep_val a b c e rows cnt tm tr k l)
      as [a' [b' [c' [e' [w0 [w1 [w2 [L12 [Hs [_ [Ha [Hb [Hc' [He Hq]]]]]]]]]]]]]].
    assert (Hsa : sa k l == 0) by (unfold sa; rewrite Hk; unfold Qdiv; ring).
    assert (A00 : sA k l 0%nat 0%nat == 0) by (unfold sA; cbn [m2]; exact Hsa).
    assert (A10 : sA k l 1%nat 0%nat == 1) by reflexivity.
    assert (A11 : sA k l 1%nat 1%nat == 0) by reflexivity.
    exists a', b', c', e'. rewrite prep_snoc, Hp, Hs. cbn [pU prows].
    split; [reflexivity|]. split.
    + rewrite Ha, Hb, Hc', He, A00, A10, A11.
      destruct Hpat as [[Hb0 Hc0]|[Ha0 He0]].
      * right. split; [rewrite Hc0; ring|rewrite Hb0; ring].
      * left. split; [rewrite He0; ring|rewrite Ha0; ring].
    + apply Forall_app. split; [exact Hrows|]. constructor; [|constructor]. cbn [nth].
      assert (E : w1 * 2 == qform [w0; w1; w2] 1 1 - qform [w0; w1; w2] 1 (-1))
        by (unfold qform; cbn [nth]; ring).
      rewrite (Hq 1 1), (Hq 1 (-1)) in E. unfold quad, sH, v2 in E. cbn [sum m2] in E.
      rewrite Hsa in E.
      destruct Hpat as [[_ Hc0]|[_ He0]]; [rewrite Hc0 in E|rewrite He0 in E]; lra.
Qed.

Theorem rma_c15_4_coordinate_admission : forall word_rot word_mixed,
  Forall rotdom word_rot -> Forall c9dom word_mixed ->
  fst (ocheck (prows (prep word_rot)) [0; 2]%nat) = true
  /\ length [0; 2]%nat = 2%nat
  /\ fst (ocheck (prows (prep word_mixed)) sel_full) = true
  /\ length sel_full = 3%nat.
Proof.
  intros wr wm Hr Hm. split; [|split; [reflexivity|split; [|reflexivity]]].
  - destruct (rot_inv wr Hr) as [a [b [c [e [_ [_ Hrows]]]]]].
    unfold ocheck. cbn [fst]. apply forallb_forall. intros w Hw.
    rewrite Forall_forall in Hrows. pose proof (Hrows w Hw) as H1.
    unfold omitted, sel_full. cbn. rewrite andb_true_r. apply Qeq_bool_iff. exact H1.
  - unfold ocheck. cbn [fst]. apply forallb_forall. intros w _. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* D56.8, RMA-C15.5: logical retained-slot identities                  *)
(* ------------------------------------------------------------------ *)

Definition input_arr (word : list (Q * Q)) (seeds : list (list Q)) : list Q :=
  concat (map (fun kl => concat (matA kl) ++ concat (matH kl)) word) ++ concat seeds.
Definition prepared_D : list Q := [].
Definition prepared_S (word : list (Q * Q)) (sel : list nat) : list Q :=
  concat (fst (prepS word sel)) ++ concat (snd (prepS word sel)).
Definition output_arr (outs : list (list Q * list Q)) : list Q := concat (map out_list outs).
Definition meta_D : list nat := [].
Definition meta_S (sel : list nat) : list nat :=
  concat (map (fun c => let '(i, j) := nth c pairs3 (0, 0)%nat in [i; j]) sel).
Definition common_int (word : list (Q * Q)) (seeds : list (list Q)) : list nat :=
  [length word; length seeds].

Lemma concat_len_const : forall {A} (l : list (list A)) k,
  Forall (fun x => length x = k) l -> length (concat l) = (length l * k)%nat.
Proof.
  intros A l k H. induction H as [|x l Hx _ IH]; simpl; [reflexivity|].
  rewrite length_app, Hx, IH. lia.
Qed.

Lemma drun_len : forall word z T c,
  length (snd (fst (fold_left dstep word (z, T, c)))) = (length T + length word)%nat
  /\ (length z = 2%nat -> length (fst (fst (fold_left dstep word (z, T, c)))) = 2%nat).
Proof.
  induction word as [|kl word IH]; intros z T c; [simpl; split; [lia|auto]|].
  change (fold_left dstep (kl :: word) (z, T, c)) with (fold_left dstep word (dstep (z, T, c) kl)).
  destruct (dstep (z, T, c) kl) as [[z1 T1] c1] eqn:Hd.
  assert (HT1 : length T1 = S (length T)).
  { unfold dstep in Hd. injection Hd as _ <- _. rewrite length_app. simpl. lia. }
  assert (Hz1 : length z1 = 2%nat).
  { unfold dstep in Hd. injection Hd as <- _ _. reflexivity. }
  destruct (IH z1 T1 c1) as [H1 H2]. split.
  - rewrite H1, HT1. simpl. lia.
  - intros _. apply H2. exact Hz1.
Qed.

Theorem rma_c15_5_storage_slots : forall word sel seeds,
  Forall c9dom word -> Forall seed2 seeds -> NoDup sel -> Forall (fun c => (c < 3)%nat) sel ->
  length (input_arr word seeds) = (8 * length word + 2 * length seeds)%nat
  /\ length (output_arr (fst (D_eval word seeds))) = (length seeds * (length word + 2))%nat
  /\ length (output_arr (fst (S_eval word sel seeds))) = (length seeds * (length word + 2))%nat
  /\ length prepared_D = 0%nat
  /\ length (prepared_S word sel) = (4 + length word * length sel)%nat
  /\ length meta_D = 0%nat
  /\ length (meta_S sel) = (2 * length sel)%nat
  /\ length (common_int word seeds) = 2%nat
  /\ length (ptm (prep word)) = (12 * length word)%nat
  /\ length (ptr (prep word)) = (3 * length word)%nat
  /\ pU (prep []) = I2 /\ length (concat I2) = 4%nat.
Proof.
  intros word sel seeds Hw Hs Hn Hb.
  destruct (prep_inv word Hw) as [a [b [c [e [HU [_ [Hl [Hr3 [Htm [Htr _]]]]]]]]]].
  split; [|split; [|split; [|split; [reflexivity|split; [|split; [reflexivity|split; [|split;
    [reflexivity|split; [exact Htm|split; [exact Htr|split; reflexivity]]]]]]]]]].
  - unfold input_arr. rewrite length_app.
    rewrite (concat_len_const _ 8%nat).
    + rewrite (concat_len_const seeds 2%nat), length_map; [lia|].
      eapply Forall_impl; [|exact Hs]. intros z [x [y ->]]. reflexivity.
    + apply Forall_forall. intros u Hu. apply in_map_iff in Hu. destruct Hu as [kl [<- _]].
      reflexivity.
  - unfold output_arr, D_eval. rewrite cmap_fst, map_map.
    rewrite (concat_len_const _ (length word + 2)%nat), length_map; [lia|].
    apply Forall_forall. intros u Hu. apply in_map_iff in Hu. destruct Hu as [z [<- Hz]].
    rewrite Forall_forall in Hs. destruct (Hs z Hz) as [x [y ->]].
    unfold drun. destruct (drun_len word [x; y] [] ((0, 0)%nat : C)) as [H1 H2].
    destruct (fold_left dstep word ([x; y], [], ((0, 0)%nat : C))) as [[z' T'] c'].
    unfold out_list. simpl in *. rewrite length_app, H1, H2 by reflexivity. simpl. lia.
  - unfold output_arr, S_eval, prepS. rewrite HU, cmap_fst, map_map.
    rewrite (concat_len_const _ (length word + 2)%nat), length_map; [lia|].
    apply Forall_forall. intros u Hu. apply in_map_iff in Hu. destruct Hu as [z [<- _]].
    unfold evalS1, out_list, cmv. cbn [fst]. rewrite length_app. simpl.
    rewrite !cmap_length, length_map, Hl. lia.
  - unfold prepared_S, prepS. rewrite HU, length_app. simpl length.
    rewrite (concat_len_const _ (length sel)), length_map, Hl; [lia|].
    apply Forall_forall. intros u Hu. apply in_map_iff in Hu. destruct Hu as [w [<- _]].
    unfold selrow. apply length_map.
  - unfold meta_S. rewrite (concat_len_const _ 2%nat), length_map; [lia|].
    apply Forall_forall. intros u Hu. apply in_map_iff in Hu. destruct Hu as [cc [<- _]].
    destruct (nth cc pairs3 (0, 0)%nat). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* D56.8, RMA-C15.6: exact finite payload count                        *)
(* ------------------------------------------------------------------ *)

(* bitlen with finite natural fuel: bitlen(0)=0, bitlen(a)=1+bitlen(a div 2). *)
Fixpoint bitlenF (fuel : nat) (a : N) : nat :=
  match fuel with
  | O => O
  | S f => match a with N0 => O | Npos _ => S (bitlenF f (N.div2 a)) end
  end.
(* Fuel = N.size_nat a, proved sufficient below (and <= a). *)
Definition bitlen (a : N) : nat := bitlenF (N.size_nat a) a.

Lemma psize_pos : forall p, (1 <= Pos.size_nat p)%nat.
Proof. intros p. destruct p; simpl; lia. Qed.

Lemma size_div2 : forall p, N.size_nat (N.div2 (Npos p)) = Nat.pred (Pos.size_nat p).
Proof. intros p. destruct p; reflexivity. Qed.

Lemma bitlenF_size : forall f a, (N.size_nat a <= f)%nat -> bitlenF f a = N.size_nat a.
Proof.
  induction f as [|f IH]; intros a H.
  - destruct a as [|p]; [reflexivity|]. simpl in H. pose proof (psize_pos p). lia.
  - destruct a as [|p]; [reflexivity|]. destruct p as [p|p|]; simpl in *.
    + rewrite IH by (simpl; lia). reflexivity.
    + rewrite IH by (simpl; lia). reflexivity.
    + destruct f; reflexivity.
Qed.

Lemma size_le_self : forall a, (N.size_nat a <= N.to_nat a)%nat.
Proof.
  intros [|p]; [reflexivity|]. simpl. induction p as [p IH|p IH|]; simpl.
  - rewrite Pos2Nat.inj_xI. lia.
  - rewrite Pos2Nat.inj_xO. pose proof (Pos2Nat.is_pos p). lia.
  - lia.
Qed.

Theorem rma_c15_6_bitlen :
  bitlen 0 = 0%nat
  /\ (forall a, (0 < a)%N -> bitlen a = S (bitlen (a / 2)%N))
  /\ (forall f a, (N.size_nat a <= f)%nat -> bitlenF f a = bitlen a)
  /\ (forall f a, (N.to_nat a <= f)%nat -> bitlenF f a = bitlen a).
Proof.
  assert (F : forall f a, (N.size_nat a <= f)%nat -> bitlenF f a = bitlen a).
  { intros f a H. unfold bitlen. rewrite !bitlenF_size; lia. }
  split; [reflexivity|]. split; [|split; [exact F|]].
  - intros [|p] Hp; [discriminate|]. unfold bitlen.
    rewrite <- N.div2_div. rewrite !bitlenF_size by lia. destruct p; reflexivity.
  - intros f a H. apply F. pose proof (size_le_self a). lia.
Qed.

(* bits_Q on the canonical reduced representative: sign slot, numerator
   magnitude bits, denominator bits. *)
Definition bitsQ (q : Q) : nat :=
  let r := Qred q in (1 + bitlen (Z.to_N (Z.abs (Qnum r))) + bitlen (Npos (Qden r)))%nat.
Fixpoint payload (l : list Q) : nat :=
  match l with [] => O | q :: l' => (bitsQ q + payload l')%nat end.
Definition bits_int (i : nat) : nat := Nat.max 1 (bitlen (N.of_nat i)).
Fixpoint mpayload (l : list nat) : nat :=
  match l with [] => O | i :: l' => (bits_int i + mpayload l')%nat end.

Theorem rma_c15_6_payload :
  payload [] = 0%nat
  /\ (forall q V, payload (q :: V) = (bitsQ q + payload V)%nat)
  /\ (forall U V, payload (U ++ V) = (payload U + payload V)%nat)
  /\ (forall q q', q == q' -> bitsQ q = bitsQ q')
  /\ (forall U V, leq U V -> payload U = payload V)
  /\ (forall I J, mpayload (I ++ J) = (mpayload I + mpayload J)%nat).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  { intros U V. induction U as [|q U IH]; simpl; [reflexivity|]. rewrite IH. lia. }
  assert (HQ : forall q q', q == q' -> bitsQ q = bitsQ q').
  { intros q q' H. unfold bitsQ. rewrite (Qred_complete q q' H). reflexivity. }
  split; [exact HQ|]. split.
  - intros U V H. induction H as [|a b U V Hab _ IH]; cbn [payload]; [reflexivity|].
    rewrite (HQ a b Hab), IH. reflexivity.
  - intros I J. induction I as [|i I IH]; simpl; [reflexivity|]. rewrite IH. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C15.7: frozen finite workload table (section 8)                 *)
(* ------------------------------------------------------------------ *)

(* Alphabet of section 7.1 (k, lambda). *)
Definition gQ : Q * Q := (2, 0).
Definition gL : Q * Q := (2, 1 # 2).
Definition gR : Q * Q := (2, 1 # 4).
Definition gM : Q * Q := (1, 1 # 2).

Definition m2l (a b c e : Q) : list (list Q) := [[a; b]; [c; e]].

(* The literal matrices of section 7.1 equal the materialized generators. *)
Theorem rma_c15_7_alphabet :
  matA gQ = m2l 0 (-1) 1 0 /\ matH gQ = m2l 0 0 0 0
  /\ matA gL = m2l 0 (-1 # 3) 1 0 /\ matH gL = m2l 0 0 0 (8 # 9)
  /\ matA gR = m2l 0 (-3 # 5) 1 0 /\ matH gR = m2l 0 0 0 (16 # 25)
  /\ matA gM = m2l (2 # 3) (-1 # 3) 1 0 /\ matH gM = m2l (2 # 9) (-4 # 9) (-4 # 9) (8 # 9).
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition pattern (p : nat) : list (Q * Q) :=
  match p with O => [gL; gQ; gR; gQ] | _ => [gL; gQ; gM; gR] end.
Definition mkword (p n : nat) : list (Q * Q) :=
  map (fun i => nth (i mod 4) (pattern p) gQ) (seq 0 n).
Definition grid : list Q := [-1; 0; 1].
Definition mkseeds (b : nat) : list (list Q) :=
  match b with
  | 1%nat => [[1; 1]]
  | _ => flat_map (fun x => map (fun y => [x; y]) grid) grid
  end.
Definition selS (p : nat) : list nat := match p with O => [0; 2]%nat | _ => sel_full end.

(* Table literals are binary naturals (N); measured counts are nat. *)
Record row := mkRow {
  rpat : N; rn : N; rb : N; rmeth : N; rr : N;
  rprep : N * N; reval : N * N; rinput : N * N; rprepared : N * N;
  routput : N * N; rmeta : N * N; rerr : N }.

Fixpoint errs (outs : list (list Q * list Q)) (word : list (Q * Q)) (seeds : list (list Q)) : Q :=
  match outs, seeds with
  | o :: outs', z :: seeds' => Qred (err (out_list o) (ref_out word z) + errs outs' word seeds')
  | _, _ => 0
  end.

(* Everything the method actually computes and retains, by definition. *)
Definition measure (p n b m : nat) :
    nat * (nat * nat) * (nat * nat) * (nat * nat) * (nat * nat) * (nat * nat) * (nat * nat)
    * Q * nat * bool :=
  let word := mkword p n in
  let seeds := mkseeds b in
  let inp := input_arr word seeds in
  match m with
  | O => let o := D_eval word seeds in
         (0%nat, (0, 0)%nat, snd o, (length inp, payload inp), (0, 0)%nat,
          (length (output_arr (fst o)), payload (output_arr (fst o))), (0, 0)%nat,
          errs (fst o) word seeds, 0%nat, true)
  | _ => let sel := match m with 1%nat => sel_full | _ => selS p end in
         let o := S_eval word sel seeds in
         let ps := prepared_S word sel in
         let oc := ocheck (prows (prep word)) sel in
         (length sel, pc (prep word), snd o, (length inp, payload inp),
          (length ps, payload ps),
          (length (output_arr (fst o)), payload (output_arr (fst o))),
          (length (meta_S sel), mpayload (meta_S sel)),
          errs (fst o) word seeds, snd oc, fst oc)
  end.

Definition expected_omit (rw : row) : N :=
  match rpat rw, rmeth rw with N0, 2%N => rn rw | _, _ => N0 end.

Definition npair (a : nat * nat) : N * N := (N.of_nat (fst a), N.of_nat (snd a)).
Definition pair_eqb (a : nat * nat) (b : N * N) : bool :=
  N.eqb (N.of_nat (fst a)) (fst b) && N.eqb (N.of_nat (snd a)) (snd b).

Definition meas (rw : row) :=
  measure (N.to_nat (rpat rw)) (N.to_nat (rn rw)) (N.to_nat (rb rw)) (N.to_nat (rmeth rw)).

Definition row_okb (rw : row) : bool :=
  let '(r, pr, ev, inp, prp, out, meta, er, om, okc) := meas rw in
  N.eqb (N.of_nat r) (rr rw) && pair_eqb pr (rprep rw) && pair_eqb ev (reval rw)
  && pair_eqb inp (rinput rw) && pair_eqb prp (rprepared rw) && pair_eqb out (routput rw)
  && pair_eqb meta (rmeta rw) && Qeq_bool er (inject_Z (Z.of_N (rerr rw)))
  && N.eqb (N.of_nat om) (expected_omit rw) && okc
  && Nat.eqb (length (common_int (mkword (N.to_nat (rpat rw)) (N.to_nat (rn rw)))
                                 (mkseeds (N.to_nat (rb rw))))) 2.

Definition row_ok (rw : row) : Prop :=
  let '(r, pr, ev, inp, prp, out, meta, er, om, okc) := meas rw in
  N.of_nat r = rr rw /\ npair pr = rprep rw /\ npair ev = reval rw /\ npair inp = rinput rw
  /\ npair prp = rprepared rw /\ npair out = routput rw /\ npair meta = rmeta rw
  /\ er == inject_Z (Z.of_N (rerr rw))
  /\ N.of_nat om = expected_omit rw /\ okc = true
  /\ length (common_int (mkword (N.to_nat (rpat rw)) (N.to_nat (rn rw)))
                        (mkseeds (N.to_nat (rb rw)))) = 2%nat.

Lemma pair_eqb_spec : forall a b, pair_eqb a b = true -> npair a = b.
Proof.
  intros [a1 a2] [b1 b2] H. unfold pair_eqb in H. simpl in H.
  apply andb_prop in H. destruct H as [H1 H2]. apply N.eqb_eq in H1, H2. subst. reflexivity.
Qed.

Lemma row_okb_spec : forall rw, row_okb rw = true -> row_ok rw.
Proof.
  intros rw H. unfold row_okb, row_ok in *.
  destruct (meas rw)
    as [[[[[[[[[r pr] ev] inp] prp] out] meta] er] om] okc].
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[[[[[[[H1 H2] H3] H4] H5] H6] H7] H8] H9] H10] H11].
  apply N.eqb_eq in H1, H9. apply Nat.eqb_eq in H11. apply pair_eqb_spec in H2, H3, H4, H5, H6, H7.
  apply Qeq_bool_iff in H8. repeat split; assumption.
Qed.
Definition table : list row := [
  mkRow 0 0 1 0 0 (0, 0) (0, 0) (2, 6) (0, 0) (2, 6) (0, 0) 0;
  mkRow 0 0 1 1 3 (0, 0) (7, 4) (2, 6) (4, 10) (2, 6) (6, 6) 0;
  mkRow 0 0 1 2 2 (0, 0) (6, 4) (2, 6) (4, 10) (2, 6) (4, 4) 0;
  mkRow 0 0 9 0 0 (0, 0) (0, 0) (18, 48) (0, 0) (18, 48) (0, 0) 0;
  mkRow 0 0 9 1 3 (0, 0) (63, 36) (18, 48) (4, 10) (18, 48) (6, 6) 0;
  mkRow 0 0 9 2 2 (0, 0) (54, 36) (18, 48) (4, 10) (18, 48) (4, 4) 0;
  mkRow 0 1 1 0 0 (0, 0) (10, 10) (10, 32) (0, 0) (3, 16) (0, 0) 0;
  mkRow 0 1 1 1 3 (25, 24) (10, 7) (10, 32) (7, 24) (3, 16) (6, 6) 0;
  mkRow 0 1 1 2 2 (25, 24) (8, 6) (10, 32) (6, 22) (3, 16) (4, 4) 0;
  mkRow 0 1 9 0 0 (0, 0) (90, 90) (26, 74) (0, 0) (27, 114) (0, 0) 0;
  mkRow 0 1 9 1 3 (25, 24) (90, 63) (26, 74) (7, 24) (27, 114) (6, 6) 0;
  mkRow 0 1 9 2 2 (25, 24) (72, 54) (26, 74) (6, 22) (27, 114) (4, 4) 0;
  mkRow 0 4 1 0 0 (0, 0) (40, 40) (34, 98) (0, 0) (6, 35) (0, 0) 0;
  mkRow 0 4 1 1 3 (100, 96) (19, 16) (34, 98) (16, 55) (6, 35) (6, 6) 0;
  mkRow 0 4 1 2 2 (100, 96) (14, 12) (34, 98) (12, 47) (6, 35) (4, 4) 0;
  mkRow 0 4 9 0 0 (0, 0) (360, 360) (50, 140) (0, 0) (54, 246) (0, 0) 0;
  mkRow 0 4 9 1 3 (100, 96) (171, 144) (50, 140) (16, 55) (54, 246) (6, 6) 0;
  mkRow 0 4 9 2 2 (100, 96) (126, 108) (50, 140) (12, 47) (54, 246) (4, 4) 0;
  mkRow 0 16 1 0 0 (0, 0) (160, 160) (130, 374) (0, 0) (18, 179) (0, 0) 0;
  mkRow 0 16 1 1 3 (400, 384) (55, 52) (130, 374) (52, 247) (18, 179) (6, 6) 0;
  mkRow 0 16 1 2 2 (400, 384) (38, 36) (130, 374) (36, 215) (18, 179) (4, 4) 0;
  mkRow 0 16 9 0 0 (0, 0) (1440, 1440) (146, 416) (0, 0) (162, 1182) (0, 0) 0;
  mkRow 0 16 9 1 3 (400, 384) (495, 468) (146, 416) (52, 247) (162, 1182) (6, 6) 0;
  mkRow 0 16 9 2 2 (400, 384) (342, 324) (146, 416) (36, 215) (162, 1182) (4, 4) 0;
  mkRow 0 64 1 0 0 (0, 0) (640, 640) (514, 1478) (0, 0) (66, 1589) (0, 0) 0;
  mkRow 0 64 1 1 3 (1600, 1536) (199, 196) (514, 1478) (196, 1849) (66, 1589) (6, 6) 0;
  mkRow 0 64 1 2 2 (1600, 1536) (134, 132) (514, 1478) (132, 1721) (66, 1589) (4, 4) 0;
  mkRow 0 64 9 0 0 (0, 0) (5760, 5760) (530, 1520) (0, 0) (594, 9930) (0, 0) 0;
  mkRow 0 64 9 1 3 (1600, 1536) (1791, 1764) (530, 1520) (196, 1849) (594, 9930) (6, 6) 0;
  mkRow 0 64 9 2 2 (1600, 1536) (1206, 1188) (530, 1520) (132, 1721) (594, 9930) (4, 4) 0;
  mkRow 1 0 1 0 0 (0, 0) (0, 0) (2, 6) (0, 0) (2, 6) (0, 0) 0;
  mkRow 1 0 1 1 3 (0, 0) (7, 4) (2, 6) (4, 10) (2, 6) (6, 6) 0;
  mkRow 1 0 1 2 3 (0, 0) (7, 4) (2, 6) (4, 10) (2, 6) (6, 6) 0;
  mkRow 1 0 9 0 0 (0, 0) (0, 0) (18, 48) (0, 0) (18, 48) (0, 0) 0;
  mkRow 1 0 9 1 3 (0, 0) (63, 36) (18, 48) (4, 10) (18, 48) (6, 6) 0;
  mkRow 1 0 9 2 3 (0, 0) (63, 36) (18, 48) (4, 10) (18, 48) (6, 6) 0;
  mkRow 1 1 1 0 0 (0, 0) (10, 10) (10, 32) (0, 0) (3, 16) (0, 0) 0;
  mkRow 1 1 1 1 3 (25, 24) (10, 7) (10, 32) (7, 24) (3, 16) (6, 6) 0;
  mkRow 1 1 1 2 3 (25, 24) (10, 7) (10, 32) (7, 24) (3, 16) (6, 6) 0;
  mkRow 1 1 9 0 0 (0, 0) (90, 90) (26, 74) (0, 0) (27, 114) (0, 0) 0;
  mkRow 1 1 9 1 3 (25, 24) (90, 63) (26, 74) (7, 24) (27, 114) (6, 6) 0;
  mkRow 1 1 9 2 3 (25, 24) (90, 63) (26, 74) (7, 24) (27, 114) (6, 6) 0;
  mkRow 1 4 1 0 0 (0, 0) (40, 40) (34, 126) (0, 0) (6, 46) (0, 0) 0;
  mkRow 1 4 1 1 3 (100, 96) (19, 16) (34, 126) (16, 82) (6, 46) (6, 6) 0;
  mkRow 1 4 1 2 3 (100, 96) (19, 16) (34, 126) (16, 82) (6, 46) (6, 6) 0;
  mkRow 1 4 9 0 0 (0, 0) (360, 360) (50, 168) (0, 0) (54, 336) (0, 0) 0;
  mkRow 1 4 9 1 3 (100, 96) (171, 144) (50, 168) (16, 82) (54, 336) (6, 6) 0;
  mkRow 1 4 9 2 3 (100, 96) (171, 144) (50, 168) (16, 82) (54, 336) (6, 6) 0;
  mkRow 1 16 1 0 0 (0, 0) (160, 160) (130, 486) (0, 0) (18, 461) (0, 0) 0;
  mkRow 1 16 1 1 3 (400, 384) (55, 52) (130, 486) (52, 832) (18, 461) (6, 6) 0;
  mkRow 1 16 1 2 3 (400, 384) (55, 52) (130, 486) (52, 832) (18, 461) (6, 6) 0;
  mkRow 1 16 9 0 0 (0, 0) (1440, 1440) (146, 528) (0, 0) (162, 3102) (0, 0) 0;
  mkRow 1 16 9 1 3 (400, 384) (495, 468) (146, 528) (52, 832) (162, 3102) (6, 6) 0;
  mkRow 1 16 9 2 3 (400, 384) (495, 468) (146, 528) (52, 832) (162, 3102) (6, 6) 0;
  mkRow 1 64 1 0 0 (0, 0) (640, 640) (514, 1926) (0, 0) (66, 6523) (0, 0) 0;
  mkRow 1 64 1 1 3 (1600, 1536) (199, 196) (514, 1926) (196, 11774) (66, 6523) (6, 6) 0;
  mkRow 1 64 1 2 3 (1600, 1536) (199, 196) (514, 1926) (196, 11774) (66, 6523) (6, 6) 0;
  mkRow 1 64 9 0 0 (0, 0) (5760, 5760) (530, 1968) (0, 0) (594, 42816) (0, 0) 0;
  mkRow 1 64 9 1 3 (1600, 1536) (1791, 1764) (530, 1968) (196, 11774) (594, 42816) (6, 6) 0;
  mkRow 1 64 9 2 3 (1600, 1536) (1791, 1764) (530, 1968) (196, 11774) (594, 42816) (6, 6) 0
]%N.

Lemma table_okb : forallb row_okb table = true.
Proof. vm_compute. reflexivity. Qed.

Theorem rma_c15_7_frozen_table :
  length table = 60%nat /\ Forall row_ok table.
Proof.
  split; [reflexivity|]. apply Forall_forall. intros rw Hin.
  apply row_okb_spec. pose proof table_okb as H. rewrite forallb_forall in H. apply H, Hin.
Qed.
