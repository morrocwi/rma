(* SPDX-License-Identifier: MIT *)
(* RMA C1-C4 on MathComp matrices over rat. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac RMA_MC_Base.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* D04 carrier: every form of an operator is in Sym(d). *)
Definition wf d (p : op d) : bool := all (@sym d) (opH p).

Lemma symP d (H : 'M[rat]_d) : sym H -> forall i j, H j i = H i j.
Proof. by move=> /eqP e i j; rewrite -{1}e mxE. Qed.

Ltac mxring := apply/matrixP => ? ?; rewrite !mxE; rring.

(* ---------------- C1 ---------------- *)
Theorem mc_C1_1 d (p q : op d) z (T : Tape) :
  (0 < d)%N -> wf p -> wf q ->
  run (star p q) z T = (let: (z1, T1) := run p z T in run q z1 T1).
Proof.
move=> _ _ _; rewrite /run /star /= /read map_cat catA.
by rewrite -/(read _ _) -/(read _ _) read_pull mulmxA.
Qed.

Theorem mc_C1_2 d (p q r : op d) :
  (0 < d)%N -> wf p -> wf q -> wf r ->
  star (star p q) r = star p (star q r).
Proof.
move=> _ _ _ _; case: p q r => [A Hl] [B Kl] [C Ll]; rewrite /star /=.
rewrite mulmxA -catA /pull_list map_cat -map_comp; congr (P _ (_ ++ (_ ++ _))).
by apply: eq_map => L /=; rewrite pull_mul.
Qed.

Theorem mc_C1_3 d (p : op d) :
  (0 < d)%N -> wf p -> star (unit d) p = p /\ star p (unit d) = p.
Proof.
move=> _ _; case: p => A Hl; rewrite /star /unit /=; split.
  by rewrite mulmx1 /pull_list (eq_map (@pull1 d)) map_id.
by rewrite mul1mx cats0.
Qed.

Theorem mc_C1_4 d (p q : op d) :
  (0 < d)%N -> wf p -> wf q -> (0 < size (opH p))%N ->
  [/\ size (forms (star p q)) = (size (opH p) + size (opH q))%N,
      size (forms (star q p)) = (size (opH q) + size (opH p))%N,
      star p q <> unit d & star q p <> unit d].
Proof.
move=> _ _ _ hm; rewrite /forms /star /= !size_cat !size_map; split=> //.
  by move=> /(congr1 (fun o => size (opH o))) /=; rewrite size_cat; case: (opH p) hm.
move=> /(congr1 (fun o => size (opH o))) /=; rewrite size_cat size_map.
by case: (opH p) hm => //= ? ? _; rewrite addnS.
Qed.

Lemma iota_rc m n : iota m n.+1 = rcons (iota m n) (m + n).
Proof. by rewrite -cats1 -(iotaD m n 1) addn1. Qed.
Lemma iota1S n : iota 1 n.+1 = rcons (iota 1 n) n.+1.
Proof. by rewrite iota_rc. Qed.

Theorem mc_C1_5 d (As Hs : nat -> 'M[rat]_d) n :
  (0 < d)%N -> (forall i, (1 <= i <= n)%N -> sym (Hs i)) ->
  fold (word As Hs n) = P (Upre As n) [seq Jf As Hs i | i <- iota 1 n]
  /\ Upre As 0 = 1%:M /\ forms (fold ([::] : seq (op d))) = [::].
Proof.
move=> _ _; split=> //; elim: n => [|n IH] //.
rewrite /word iota1S map_rcons fold_rcons -/(word As Hs n) IH /star /=.
by rewrite map_rcons -cats1 /Jf /=.
Qed.

Theorem mc_C1_6 d (A H : 'M[rat]_d) : (0 < d)%N -> sym H -> (pull A H)^T = pull A H.
Proof. by move=> _ /eqP sH; rewrite /pull !trmx_mul trmxK sH mulmxA. Qed.

(* ---------------- C2 ---------------- *)
Definition E0 d (p q : op d) := opA p = opA q.
Definition E1 d (p q : op d) := opA p = opA q /\ total (opH p) = total (opH q).
Definition E2 d (p q : op d) := opA p = opA q /\ opH p = opH q.
Definition Ej (j : nat) d (p q : op d) :=
  match j with 0 => E0 p q | 1 => E1 p q | _ => E2 p q end.

Theorem mc_C2_1 d (p q : op d) :
  (0 < d)%N -> wf p -> wf q -> (E2 p q -> E1 p q) /\ (E1 p q -> E0 p q).
Proof. by rewrite /E0 /E1 /E2 => _ _ _; split => [[-> ->]|[]]. Qed.

Theorem mc_C2_2 d (p q : op d) :
  (0 < d)%N -> wf p -> wf q ->
  endpoint (star p q) = opA q *m opA p /\
  aggregate (star p q) = total (opH p) + (opA p)^T *m total (opH q) *m opA p.
Proof. by move=> _ _ _; split=> //; rewrite /aggregate /star /= total_cat total_pull. Qed.

Theorem mc_C2_3 d (p p' q q' : op d) (j : nat) :
  (0 < d)%N -> wf p -> wf p' -> wf q -> wf q' -> (j <= 2)%N ->
  Ej j p p' -> Ej j q q' -> Ej j (star p q) (star p' q').
Proof.
move=> _ _ _ _ _; case: j => [|[|[|//]]] _ /=.
- by rewrite /E0 /star /= => -> ->.
- move=> [eA eH] [eB eK]; split; first by rewrite /star /= eA eB.
  by rewrite /star /= !total_cat !total_pull eA eH eK.
- by move=> [eA eH] [eB eK]; rewrite /E2 /star /= eA eH eB eK.
Qed.

Lemma quad_ev d (H : 'M[rat]_d) i : quad H (ev i) = H i i.
Proof. by rewrite quad_bil bil_ev. Qed.
Lemma quad_ev2 d (H : 'M[rat]_d) i j :
  quad H (ev i + ev j) = H i i + H i j + H j i + H j j.
Proof. by rewrite quad_bil !bilDl !bilDr !bil_ev !addrA. Qed.

Theorem mc_C2_4 d (H K : 'M[rat]_d) :
  (0 < d)%N -> sym H -> sym K ->
  (forall z, z \in Seeds d -> quad H z = quad K z) -> H = K.
Proof.
move=> _ sH sK hz.
have dg i : H i i = K i i by rewrite -!quad_ev hz // seeds_ev.
have off i j : (nat_of_ord i < nat_of_ord j)%N -> H i j = K i j.
  move=> lt; have := hz _ (seeds_pair lt).
  rewrite !quad_ev2 (symP sH i j) (symP sK i j) !dg => e.
  have e2 : (1 + 1) * H i j = (1 + 1) * K i j.
    apply/eqP; rewrite -subr_eq0; apply/eqP.
    transitivity ((K i i + H i j + H i j + K j j) - (K i i + K i j + K i j + K j j)).
      by rring.
    by rewrite e subrr.
  by apply: (mulfI _ e2); rewrite (_ : 1 + 1 = 2%:R) // pnatr_eq0.
apply/matrixP => i j; case: (ltngtP i j) => [lt|gt|eq]; first exact: off.
  by rewrite -(symP sH) -(symP sK) off.
by have -> : i = j by apply: val_inj. 
Qed.

Theorem mc_C2_5 d (p q : op d) (m : nat) :
  (0 < d)%N -> wf p -> wf q -> size (opH p) = m -> size (opH q) = m ->
  (forall z, z \in Seeds d -> opA p *m z = opA q *m z /\ read (opH p) z = read (opH q) z) ->
  E2 p q.
Proof.
case: p q => [A Hl] [B Kl] hd wp wq sp sq hz; rewrite /wf /= in wp wq sp sq hz; split.
  apply/matrixP => i j; have [e _] := hz _ (seeds_ev j).
  by move/matrixP: e => /(_ i 0); rewrite /ev -!colE !mxE.
apply: (@eq_from_nth _ 0); first by rewrite sp sq.
move=> k lk; apply: (mc_C2_4 hd).
- by apply: (allP wp); rewrite mem_nth.
- by apply: (allP wq); rewrite mem_nth // sq -sp.
move=> z /hz [_ e]; move: (congr1 (fun s => nth 0 s k) e).
by rewrite /read !(nth_map 0) // sq -sp.
Qed.

Definition mx2 (a b c e : rat) : 'M[rat]_2 :=
  \matrix_(i < 2, j < 2) nth 0 (nth [::] [:: [:: a; b]; [:: c; e]] i) j.

Definition hC26 := mx2 1 0 0 0.
Definition jC26 := mx2 0 0 0 1.

Theorem mc_C2_6 :
  let p := P (1%:M : 'M[rat]_2) [:: hC26; jC26] in
  let q := P (1%:M : 'M[rat]_2) [:: jC26; hC26] in
  let a := P (1%:M : 'M[rat]_2) [:: 0] in
  let b := P (1%:M : 'M[rat]_2) [:: 1%:M] in
  (E1 p q /\ ~ E2 p q) /\ (E0 a b /\ ~ E1 a b).
Proof.
rewrite /E0 /E1 /E2 /total /=; split; split => //.
- by split=> //; rewrite !big_cons big_nil !addr0 addrC.
- move=> [_ [e _]]; move/matrixP: e => /(_ 0 0); rewrite !mxE /=.
  by move/eqP; rewrite oner_eq0.
- move=> [_]; rewrite !big_cons !big_nil !addr0.
  by move/matrixP => /(_ 0 0); rewrite !mxE /= => /eqP; rewrite eq_sym oner_eq0.
Qed.

(* ---------------- C3 ---------------- *)
Definition transform d (p : op d) (S V : 'M[rat]_d) : op d :=
  P (V *m opA p *m S) (pull_list S (opH p)).

Theorem mc_C3_1 d (S V : 'M[rat]_d) (p : op d) w T :
  (0 < d)%N -> wf p -> V *m S = 1%:M -> S *m V = 1%:M ->
  let: (u, T1) := run (transform p S V) w T in run p (S *m w) T = (S *m u, T1).
Proof.
move=> _ _ _ SV; rewrite /run /transform /= read_pull.
by rewrite !mulmxA SV mul1mx.
Qed.

Theorem mc_C3_2 d (S V : 'M[rat]_d) (p q : op d) :
  (0 < d)%N -> wf p -> wf q -> V *m S = 1%:M -> S *m V = 1%:M ->
  transform (star p q) S V = star (transform p S V) (transform q S V).
Proof.
move=> _ _ _ _ SV; case: p q => [A Hl] [B Kl]; rewrite /transform /star /=.
congr P; first by rewrite !mulmxA -(mulmxA _ S V) SV mulmx1.
rewrite /pull_list map_cat -!map_comp; congr (_ ++ _); apply: eq_map => K /=.
by rewrite -!pull_mul !mulmxA SV mul1mx.
Qed.

Theorem mc_C3_3 d (S V : 'M[rat]_d) (p : op d) :
  (0 < d)%N -> wf p -> V *m S = 1%:M -> S *m V = 1%:M ->
  transform (transform p S V) V S = p.
Proof.
move=> _ _ VS SV; case: p => A Hl; rewrite /transform /=.
congr P; first by rewrite !mulmxA SV mul1mx -mulmxA SV mulmx1.
rewrite /pull_list -map_comp -[RHS]map_id; apply: eq_map => H /=.
by rewrite -pull_mul SV pull1.
Qed.

(* ---------------- C4 ---------------- *)
(* Common C4 carrier: n >= 1; A_i in Mat(d,d), H_i, G_i in Sym(d) for i=1..n. *)
Definition C4carrier d (Hs Gs : nat -> 'M[rat]_d) n :=
  (0 < d)%N /\ (1 <= n)%N /\ (forall i, (1 <= i <= n)%N -> sym (Hs i) /\ sym (Gs i)).

Lemma C4_1_gen d (As Hs : nat -> 'M[rat]_d) (G : 'M[rat]_d) n :
  (forall i, (1 <= i <= n)%N -> Hs i = G - (As i)^T *m G *m As i) ->
  \sum_(1 <= i < n.+1) Jf As Hs i = G - (Upre As n)^T *m G *m Upre As n.
Proof.
elim: n => [|n IH] h.
  by rewrite big_geq // /= trmx1 mulmx1 mul1mx subrr.
rewrite [in LHS]big_nat_recr //= IH; last by move=> i /andP [a b]; apply: h; rewrite a ltnW.
rewrite /Jf /= h ?leqnn // trmx_mul.
rewrite mulmxBr mulmxBl !mulmxA.
move: ((Upre As n)^T *m G *m Upre As n) => X.
by rewrite addrA subrK.
Qed.

Theorem mc_C4_1 d (As Hs Gs : nat -> 'M[rat]_d) (G : 'M[rat]_d) n :
  C4carrier Hs Gs n -> sym G ->
  (forall i, (1 <= i <= n)%N -> Hs i = G - (As i)^T *m G *m As i) ->
  \sum_(1 <= i < n.+1) Jf As Hs i = G - (Upre As n)^T *m G *m Upre As n.
Proof. by move=> _ _; apply: C4_1_gen. Qed.

Theorem mc_C4_1_empty d (As Hs : nat -> 'M[rat]_d) (G : 'M[rat]_d) :
  \sum_(1 <= i < 1) Jf As Hs i = 0 /\ G - (Upre As 0)^T *m G *m Upre As 0 = 0.
Proof. by rewrite big_geq //= trmx1 mulmx1 mul1mx subrr. Qed.


Lemma fold_word d (As Hs : nat -> 'M[rat]_d) n :
  fold (word As Hs n) = P (Upre As n) [seq Jf As Hs i | i <- iota 1 n].
Proof.
elim: n => [|n IH] //.
rewrite /word iota1S map_rcons fold_rcons -/(word As Hs n) IH /star /=.
by rewrite map_rcons -cats1 /Jf /=.
Qed.

Lemma aggregate_fold d (As Hs : nat -> 'M[rat]_d) n :
  aggregate (fold (word As Hs n)) = \sum_(1 <= i < n.+1) Jf As Hs i.
Proof. by rewrite fold_word /aggregate /total /= big_map /index_iota subSS subn0. Qed.

Theorem mc_C4_2 d (As1 Hs1 Gs1 As2 Hs2 Gs2 : nat -> 'M[rat]_d) (G : 'M[rat]_d) n1 n2 :
  C4carrier Hs1 Gs1 n1 -> C4carrier Hs2 Gs2 n2 -> sym G ->
  (forall i, (1 <= i <= n1)%N -> Hs1 i = G - (As1 i)^T *m G *m As1 i) ->
  (forall i, (1 <= i <= n2)%N -> Hs2 i = G - (As2 i)^T *m G *m As2 i) ->
  Upre As1 n1 = Upre As2 n2 ->
  aggregate (fold (word As1 Hs1 n1)) = aggregate (fold (word As2 Hs2 n2)).
Proof.
move=> _ _ _ h1 h2 e.
by rewrite !aggregate_fold (C4_1_gen h1) (C4_1_gen h2) e.
Qed.

Lemma zmod5 d (G Y S X Z : 'M[rat]_d) :
  G - Y + S + (X - Z) = G - Z + (S + (X - Y)).
Proof. by mxring. Qed.

Definition Work d (As Gs : nat -> 'M[rat]_d) i :=
  (Upre As i)^T *m (Gs i.+1 - Gs i) *m Upre As i.

Lemma C4_3_gen d (As Hs Gs : nat -> 'M[rat]_d) n :
  (1 <= n)%N ->
  (forall i, (1 <= i <= n)%N -> Hs i = Gs i - (As i)^T *m Gs i *m As i) ->
  \sum_(1 <= i < n.+1) Jf As Hs i =
  Gs 1%N - (Upre As n)^T *m Gs n *m Upre As n + \sum_(1 <= i < n) Work As Gs i.
Proof.
elim: n => [//|[|n] IH] _ h.
  rewrite big_nat1 big_geq // addr0 /Jf /= h // trmx1 mul1mx.
  by rewrite !mulmx1.
rewrite [in LHS]big_nat_recr //= IH //; last by move=> i /andP [a b]; apply: h; rewrite a ltnW.
rewrite [in RHS]big_nat_recr //= /Jf /Work /= h ?leqnn // trmx_mul.
rewrite !mulmxBr !mulmxBl !trmx_mul !mulmxA.
by apply: zmod5.
Qed.

Theorem mc_C4_3 d (As Hs Gs : nat -> 'M[rat]_d) n :
  C4carrier Hs Gs n ->
  (forall i, (1 <= i <= n)%N -> Hs i = Gs i - (As i)^T *m Gs i *m As i) ->
  \sum_(1 <= i < n.+1) Jf As Hs i =
  Gs 1%N - (Upre As n)^T *m Gs n *m Upre As n + \sum_(1 <= i < n) Work As Gs i.
Proof. by move=> [_ [n1 _]]; apply: C4_3_gen. Qed.

Lemma quad_big d (I : Type) (s : seq I) (F : I -> 'M[rat]_d) z :
  quad (\sum_(i <- s) F i) z = \sum_(i <- s) quad (F i) z.
Proof.
elim: s => [|x s IH]; first by rewrite !big_nil quadE mulmx0 mul0mx mxE.
by rewrite !big_cons quadD IH.
Qed.

Theorem mc_C4_4 d (As Hs Gs : nat -> 'M[rat]_d) n (z : 'cV[rat]_d) :
  C4carrier Hs Gs n ->
  (forall i, (1 <= i <= n)%N -> Hs i = Gs i - (As i)^T *m Gs i *m As i) ->
  let zi i := Upre As i *m z in
  let rho i := quad (Hs i) (zi i.-1) in
  let E_initial := quad (Gs 1%N) z in
  let E_final := quad (Gs n) (zi n) in
  let work i := quad (Gs i.+1 - Gs i) (zi i) in
  E_final + \sum_(1 <= i < n.+1) rho i = E_initial + \sum_(1 <= i < n) work i.
Proof.
move=> C h zi rho Ei Ef work.
have e := congr1 (fun M => quad M z) (mc_C4_3 C h); rewrite /= in e.
rewrite quad_big quadD quadB quad_big in e.
have e1 : \sum_(1 <= i < n.+1) quad (Jf As Hs i) z = \sum_(1 <= i < n.+1) rho i.
  by apply: eq_bigr => i _; exact: (quad_pull (Upre As i.-1) (Hs i) z).
have e2 : \sum_(1 <= i < n) quad (Work As Gs i) z = \sum_(1 <= i < n) work i.
  by apply: eq_bigr => i _; exact: (quad_pull (Upre As i) (Gs i.+1 - Gs i) z).
have e3 : quad ((Upre As n)^T *m Gs n *m Upre As n) z = Ef.
  exact: (quad_pull (Upre As n) (Gs n) z).
rewrite e1 e2 e3 -/Ei in e; rewrite e.
move: (\sum_(1 <= i < n) work i) => W.
by rring.
Qed.
