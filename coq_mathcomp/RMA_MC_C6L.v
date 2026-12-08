(* SPDX-License-Identifier: MIT *)
(* RMA C6.1, C6.2, C6.3, C6.5 on MathComp matrices over rat.
   Lifted coordinates: s = d(d+1)/2, J(d) = [(i,j) | 0 <= i <= j < d]
   in lexicographic order, lift(z)[(i,j)] = z[i]*z[j],
   row(H)[(i,j)] = H[i,i] if i=j, 2*H[i,j] if i<j. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac RMA_MC_Base RMA_MC_C1_C4 RMA_MC_C5_C6.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Notation sdim d := ((d * d.+1)./2)%N.

(* J(d): outer index i, inner index j, i <= j *)
Definition Jd d : seq ('I_d * 'I_d) :=
  [seq (i, j) | i <- enum 'I_d,
                j <- [seq j <- enum 'I_d | (nat_of_ord i <= nat_of_ord j)%N]].

Definition liftc d (z : 'cV[rat]_d) (p : 'I_d * 'I_d) : rat := z p.1 0 * z p.2 0.
Definition rowc d (H : 'M[rat]_d) (p : 'I_d * 'I_d) : rat :=
  if p.1 == p.2 then H p.1 p.1 else 2%:R * H p.1 p.2.

Definition liftz d (z : 'cV[rat]_d) : 'cV[rat]_(sdim d) :=
  \col_(k < sdim d) nth 0 [seq liftc z p | p <- Jd d] k.
Definition rowH d (H : 'M[rat]_d) : 'rV[rat]_(sdim d) :=
  \row_(k < sdim d) nth 0 [seq rowc H p | p <- Jd d] k.
(* W in Mat(m,s), W[a,:] = row(H_a) *)
Definition Wof d (Hl : seq 'M[rat]_d) : 'M[rat]_(size Hl, sdim d) :=
  \matrix_(a < size Hl, k < sdim d) rowH (nth 0 Hl a) 0 k.
(* a column vector read as an ordered list *)
Definition cvseq m (v : 'cV[rat]_m) : seq rat := [seq v a 0 | a <- enum 'I_m].

(* ---------- size of J(d) ---------- *)
Lemma count_leq_iota i d : (i <= d)%N -> count (leq i) (iota 0 d) = (d - i)%N.
Proof.
move=> hid; rewrite -{1}(subnKC hid) iotaD count_cat add0n.
rewrite (@eq_in_count _ (leq i) pred0); last first.
  by move=> x; rewrite mem_iota => /andP [_ h]; rewrite /= leqNgt (h : (x < i)%N).
rewrite (@eq_in_count _ (leq i) predT); last by move=> x; rewrite mem_iota => /andP [h _]; rewrite /= h.
by rewrite count_pred0 count_predT size_iota.
Qed.

Lemma sum_sub_iota d : sumn [seq (d - i)%N | i <- iota 0 d] = 'C(d.+1, 2).
Proof.
have -> : iota 0 d = index_iota 0 d by rewrite /index_iota subn0.
rewrite sumnE big_map big_nat_rev /=.
rewrite (@eq_big_nat _ _ _ 0 d _ (fun i => i.+1)); last first.
  by move=> i /andP [_ hi]; rewrite add0n subKn.
by rewrite -bin2_sum big_nat_recl.
Qed.

Lemma size_Jd d : size (Jd d) = sdim d.
Proof.
rewrite /Jd size_allpairs_dep.
have -> : [seq size [seq j <- enum 'I_d | (nat_of_ord i <= nat_of_ord j)%N] | i <- enum 'I_d]
        = [seq (d - i)%N | i <- iota 0 d].
  rewrite -val_enum_ord -map_comp; apply: eq_map => i /=.
  by rewrite size_filter -(count_map val (leq i)) val_enum_ord count_leq_iota // ltnW.
by rewrite sum_sub_iota bin2 /= mulnC.
Qed.

(* ---------- sums over J(d) ---------- *)
Lemma sum_Jd d (hd : (0 < d)%N) (f g : 'I_d * 'I_d -> rat) :
  \sum_(k < sdim d) nth 0 [seq f p | p <- Jd d] k * nth 0 [seq g p | p <- Jd d] k
  = \sum_(p <- Jd d) f p * g p.
Proof.
pose x0 := (Ordinal hd, Ordinal hd).
rewrite -(big_mkord xpredT (fun k => nth 0 [seq f p | p <- Jd d] k *
                                    nth 0 [seq g p | p <- Jd d] k)).
rewrite -size_Jd (big_nth x0); apply: eq_big_nat => k /andP [_ hk].
by rewrite !(nth_map x0).
Qed.

Lemma big_enum_ord d (P : pred 'I_d) (F : 'I_d -> rat) :
  \sum_(i <- enum 'I_d | P i) F i = \sum_(i < d | P i) F i.
Proof. by rewrite [index_enum _]unlock -enumT. Qed.

Lemma sum_Jd_square d (F : 'I_d * 'I_d -> rat) :
  \sum_(p <- Jd d) F p =
  \sum_(i < d) \sum_(j < d) (if (nat_of_ord i <= nat_of_ord j)%N then F (i, j) else 0).
Proof.
rewrite /Jd big_allpairs_dep -(big_enum_ord xpredT) /=; apply: eq_bigr => i _.
by rewrite big_filter (big_enum_ord (fun j : 'I_d => (nat_of_ord i <= nat_of_ord j)%N)) big_mkcond.
Qed.

(* ---------- C6.1 ---------- *)
Lemma quad_row d (hd : (0 < d)%N) (H : 'M[rat]_d) (z : 'cV[rat]_d) :
  sym H -> quad H z = (rowH H *m liftz z) 0 0.
Proof.
move=> /eqP sH.
have sHij i j : H j i = H i j by rewrite -[in LHS]sH mxE.
rewrite mxE.
rewrite (eq_bigr (fun k : 'I_(sdim d) => nth 0 [seq rowc H p | p <- Jd d] k *
                                       nth 0 [seq liftc z p | p <- Jd d] k)); last first.
  by move=> k _; rewrite !mxE.
rewrite sum_Jd // sum_Jd_square /quad.
pose f (i j : 'I_d) := z i 0 * H i j * z j 0.
have split1 : \sum_(i < d) \sum_(j < d) z i 0 * H i j * z j 0 =
    \sum_(i < d) \sum_(j < d) (if (nat_of_ord i <= nat_of_ord j)%N then f i j else 0) +
    \sum_(i < d) \sum_(j < d) (if (nat_of_ord j < nat_of_ord i)%N then f i j else 0).
  rewrite -big_split /=; apply: eq_bigr => i _; rewrite -big_split /=.
  apply: eq_bigr => j _; rewrite /f.
  by case: leqP => _; rewrite ?addr0 ?add0r.
have swap : \sum_(i < d) \sum_(j < d) (if (nat_of_ord j < nat_of_ord i)%N then f i j else 0) =
            \sum_(i < d) \sum_(j < d) (if (nat_of_ord i < nat_of_ord j)%N then f i j else 0).
  rewrite exchange_big /=; apply: eq_bigr => i _; apply: eq_bigr => j _.
  by case: ifP => // _; rewrite /f sHij; rring.
rewrite split1 swap -big_split /=; apply: eq_bigr => i _; rewrite -big_split /=.
apply: eq_bigr => j _; rewrite /rowc /liftc /f /=.
case: (ltngtP i j) => hij.
- have nij : (i == j) = false by apply/negbTE; rewrite neq_ltn hij.
  rewrite nij; rring.
- by rewrite add0r.
- have eij : i = j by apply: val_inj.
  by rewrite eij eqxx addr0; rring.
Qed.

Lemma Wof_mul d (Hl : seq 'M[rat]_d) z (a : 'I_(size Hl)) :
  (Wof Hl *m liftz z) a 0 = (rowH (nth 0 Hl a) *m liftz z) 0 0.
Proof. by rewrite !mxE; apply: eq_bigr => k _; rewrite !mxE. Qed.

Lemma read_W d (Hl : seq 'M[rat]_d) (z : 'cV[rat]_d) :
  (0 < d)%N -> all (@sym d) Hl -> read Hl z = cvseq (Wof Hl *m liftz z).
Proof.
move=> hd sHl; rewrite /read /cvseq.
have -> : [seq quad H0 z | H0 <- Hl] = [seq quad (nth 0 Hl a) z | a <- iota 0 (size Hl)].
  by rewrite -{1}(mkseq_nth 0 Hl) /mkseq -map_comp.
rewrite -val_enum_ord -map_comp; apply: eq_map => a /=.
by rewrite Wof_mul quad_row // (allP sHl) // mem_nth.
Qed.

Theorem mc_C6_1 d (H : 'M[rat]_d) (z : 'cV[rat]_d) (Hl : seq 'M[rat]_d) :
  (0 < d)%N -> sym H -> all (@sym d) Hl ->
  quad H z = (rowH H *m liftz z) 0 0 /\
  read Hl z = cvseq (Wof Hl *m liftz z).
Proof. by move=> hd sH sHl; split; [exact: quad_row | exact: read_W]. Qed.

(* ---------- C6.2 ---------- *)
Theorem mc_C6_2 d r (Hl : seq 'M[rat]_d) (B : 'M[rat]_(r, sdim d))
  (L : 'M[rat]_(size Hl, r)) (z : 'cV[rat]_d) :
  (0 < d)%N -> all (@sym d) Hl -> Wof Hl = L *m B ->
  let query := B *m liftz z in
  let reconstruct (y : 'cV[rat]_r) := L *m y in
  cvseq (reconstruct query) = read Hl z.
Proof.
move=> hd sHl eW query reconstruct.
rewrite (read_W z hd sHl).
by rewrite /reconstruct /query mulmxA -eW.
Qed.

(* ---------- C6.3 ---------- *)
Lemma mem_Jd d (p : 'I_d * 'I_d) : (p \in Jd d) = (nat_of_ord p.1 <= nat_of_ord p.2)%N.
Proof.
case: p => i j /=; rewrite /Jd; apply/idP/idP => [/allpairsPdep [i' [j' [_]]]|h].
  by rewrite mem_filter => /andP [h _] [-> ->].
apply/allpairsPdep; exists i, j; split => //; first by rewrite mem_enum.
by rewrite mem_filter h mem_enum.
Qed.

Lemma uniq_Jd d : uniq (Jd d).
Proof.
apply: allpairs_uniq_dep; first exact: enum_uniq.
  by move=> i _; apply: filter_uniq; exact: enum_uniq.
by move=> [x y] [x' y'] _ _ /= [-> ->].
Qed.

Lemma liftz_nth d (hd : (0 < d)%N) z (k : 'I_(sdim d)) :
  liftz z k 0 = liftc z (nth (Ordinal hd, Ordinal hd) (Jd d) k).
Proof. by rewrite mxE (nth_map (Ordinal hd, Ordinal hd)) // size_Jd. Qed.

Lemma Jd_index d (hd : (0 < d)%N) (p : 'I_d * 'I_d) :
  (nat_of_ord p.1 <= nat_of_ord p.2)%N ->
  exists k : 'I_(sdim d), nth (Ordinal hd, Ordinal hd) (Jd d) k = p.
Proof.
move=> h; have hp : p \in Jd d by rewrite mem_Jd.
have hk : (index p (Jd d) < sdim d)%N by rewrite -size_Jd index_mem.
by exists (Ordinal hk); rewrite nth_index.
Qed.

Lemma Jd_nth_inj d (hd : (0 < d)%N) (k k' : 'I_(sdim d)) :
  (nth (Ordinal hd, Ordinal hd) (Jd d) k == nth (Ordinal hd, Ordinal hd) (Jd d) k') = (k == k').
Proof. by rewrite nth_uniq ?size_Jd ?uniq_Jd. Qed.

Lemma ev_entry d (a u : 'I_d) : ev a u 0 = (u == a)%:R.
Proof. by rewrite /ev mxE andbT. Qed.

Lemma liftz_ev d (hd : (0 < d)%N) (a : 'I_d) (ka : 'I_(sdim d)) :
  nth (Ordinal hd, Ordinal hd) (Jd d) ka = (a, a) -> liftz (ev a) = delta_mx ka 0.
Proof.
move=> hka; apply/matrixP => k j; rewrite (ord1 j) liftz_nth [RHS]mxE andbT.
rewrite -(Jd_nth_inj hd) hka /liftc.
case: (nth _ (Jd d) k) => u v /=; rewrite !ev_entry xpair_eqE.
by case: (u == a); case: (v == a); rewrite /= ?mulr1 ?mul1r ?mulr0 ?mul0r.
Qed.

Lemma pair_val d (a b u v : 'I_d) :
  (nat_of_ord a < nat_of_ord b)%N -> (nat_of_ord u <= nat_of_ord v)%N ->
  ((u == a)%:R + (u == b)%:R) * ((v == a)%:R + (v == b)%:R) =
  (((u, v) == (a, a))%:R + ((u, v) == (a, b))%:R + ((u, v) == (b, b))%:R : rat).
Proof.
move=> ab uv; rewrite !xpair_eqE.
have nab : (a == b) = false by apply/negbTE; rewrite neq_ltn ab.
case: (eqVneq u a) => [eua|nua]; case: (eqVneq u b) => [eub|nub];
case: (eqVneq v a) => [eva|nva]; case: (eqVneq v b) => [evb|nvb] => //=;
  rewrite ?addr0 ?add0r ?mulr1 ?mul1r ?mulr0 ?mul0r //;
  try (by move: nab; rewrite -?eua -?eub -?eva -?evb eqxx);
  try (by move: nab; rewrite -?eua -?eub -?eva -?evb eq_sym eqxx).
- by rewrite -eva -evb eqxx in nab.
- by move: uv; rewrite eub eva leqNgt ab.
Qed.

Lemma liftz_ev2 d (hd : (0 < d)%N) (a b : 'I_d) (ka kab kb : 'I_(sdim d)) :
  (nat_of_ord a < nat_of_ord b)%N ->
  nth (Ordinal hd, Ordinal hd) (Jd d) ka = (a, a) ->
  nth (Ordinal hd, Ordinal hd) (Jd d) kab = (a, b) ->
  nth (Ordinal hd, Ordinal hd) (Jd d) kb = (b, b) ->
  liftz (ev a + ev b) = delta_mx ka 0 + delta_mx kab 0 + delta_mx kb 0.
Proof.
move=> ab hka hkab hkb; apply/matrixP => k j; rewrite (ord1 j) liftz_nth !mxE !andbT.
rewrite -!(Jd_nth_inj hd) hka hkab hkb /liftc.
have := mem_nth (Ordinal hd, Ordinal hd) (_ : (k < size (Jd d))%N).
case: (nth _ (Jd d) k) => u v /= hm.
have uv : (nat_of_ord u <= nat_of_ord v)%N by rewrite -(mem_Jd (u, v)) hm // size_Jd.
by rewrite !mxE !andbT pair_val.
Qed.

Theorem mc_C6_3 d m (X Y : 'M[rat]_(m, sdim d)) :
  (0 < d)%N ->
  (forall z, z \in Seeds d -> X *m liftz z = Y *m liftz z) ->
  X = Y.
Proof.
move=> hd h; set x0 := (Ordinal hd, Ordinal hd).
have colD (a : 'I_d) : exists ka : 'I_(sdim d), nth x0 (Jd d) ka = (a, a) /\ col ka X = col ka Y.
  have [ka hka] := Jd_index hd (p := (a, a)) (leqnn _).
  exists ka; split => //; rewrite !colE -(liftz_ev hka); exact: h (seeds_ev a).
apply/matrixP => r k.
case hk: (nth x0 (Jd d) k) => [a b].
have ab : (nat_of_ord a <= nat_of_ord b)%N.
  by rewrite -(mem_Jd (a, b)) -hk mem_nth // size_Jd.
have [ka [hka ca]] := colD a.
case: (ltngtP a b) ab => // [lab|eab] _.
- have [kb [hkb cb]] := colD b.
  have e := h _ (seeds_pair lab).
  rewrite (liftz_ev2 lab hka hk hkb) !mulmxDr -!colE ca cb in e.
  by move/matrixP: e => /(_ r 0); rewrite !mxE => /addIr /addrI.
- have eab' : a = b by apply: val_inj.
  have kk : k = ka by apply/eqP; rewrite -(Jd_nth_inj hd) hk hka eab'.
  by move/matrixP: ca => /(_ r 0); rewrite kk !mxE.
Qed.

(* ---------- C6.5 ---------- *)
Theorem mc_C6_5 d m r t (W : 'M[rat]_(m, sdim d)) (B : 'M[rat]_(r, sdim d))
  (L : 'M[rat]_(m,r)) (R : 'M[rat]_(r,m)) (J : 'M[rat]_(sdim d, r))
  (E : 'M[rat]_(t, sdim d)) (F : 'M[rat]_(m,t)) :
  (0 < d)%N ->
  W = L *m B -> B = R *m W -> B *m J = 1%:M ->
  (forall z, z \in Seeds d -> W *m liftz z = F *m E *m liftz z) ->
  (r <= t)%N.
Proof.
move=> hd eW eB eJ hs.
exact: (mc_C6_4 hd eW eB eJ (mc_C6_3 hd hs)).
Qed.
