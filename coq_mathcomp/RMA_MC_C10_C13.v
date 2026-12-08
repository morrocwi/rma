(* SPDX-License-Identifier: MIT *)
(* RMA C10.1-C10.3, C12, C13 on MathComp primitives. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac RMA_MC_Base RMA_MC_C1_C4.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma run_star d (p q : op d) z T :
  run (star p q) z T = (let: (z1, T1) := run p z T in run q z1 T1).
Proof.
rewrite /run /star /= /read map_cat catA.
by rewrite -/(read _ _) -/(read _ _) read_pull mulmxA.
Qed.
Lemma star_assoc d (p q r : op d) : star (star p q) r = star p (star q r).
Proof.
case: p q r => [A Hl] [B Kl] [C Ll]; rewrite /star /=.
rewrite mulmxA -catA /pull_list map_cat -map_comp; congr (P _ (_ ++ (_ ++ _))).
by apply: eq_map => L /=; rewrite pull_mul.
Qed.
Lemma star_unitl d (p : op d) : star (unit d) p = p.
Proof. by case: p => A Hl; rewrite /star /= mulmx1 /pull_list (eq_map (@pull1 d)) map_id. Qed.
Lemma star_unitr d (p : op d) : star p (unit d) = p.
Proof. by case: p => A Hl; rewrite /star /= mul1mx cats0. Qed.

Lemma foldl_star d (q : op d) w : foldl (@star d) q w = star q (fold w).
Proof.
elim: w q => [|p w IH] q /=; first by rewrite star_unitr.
have e : fold (p :: w) = star p (fold w) by rewrite {1}/fold /= IH star_unitl.
by rewrite IH e star_assoc.
Qed.

(* C10 carrier: d >= 1, a context type Ctx declared by the caller, a supplied
   deterministic total selector, a finite context list.  Execution: *)
Fixpoint execute d (Ctx : Type) (sel : 'cV[rat]_d -> Tape -> Ctx -> op d)
  (cs : seq Ctx) (z : 'cV[rat]_d) (T : Tape) : 'cV[rat]_d * Tape * seq (op d) :=
  if cs is c :: cs' then
    let p := sel z T c in
    let zt := run p z T in
    let r := execute sel cs' zt.1 zt.2 in (r.1.1, r.1.2, p :: r.2)
  else (z, T, [::]).

Lemma fold_cons d (p : op d) w : fold (p :: w) = star p (fold w).
Proof. by rewrite {1}/fold /= foldl_star star_unitl. Qed.

Theorem mc_C10_1 d (Ctx : Type) (sel : 'cV[rat]_d -> Tape -> Ctx -> op d) cs z T :
  (0 < d)%N ->
  run (fold (execute sel cs z T).2) z T = ((execute sel cs z T).1.1, (execute sel cs z T).1.2).
Proof.
move=> _; elim: cs z T => [|c cs IH] z T.
  by rewrite /run /= mul1mx cats0.
rewrite [execute _ _ _ _]/= fold_cons run_star [run (sel z T c) z T]/=.
exact: IH.
Qed.

Lemma execute_cat d (Ctx : Type) (sel : 'cV[rat]_d -> Tape -> Ctx -> op d) C D z T :
  execute sel (C ++ D) z T =
  (let r1 := execute sel C z T in
   let r2 := execute sel D r1.1.1 r1.1.2 in (r2.1.1, r2.1.2, r1.2 ++ r2.2)).
Proof.
elim: C z T => [|c C IH] z T /=; first by case: (execute sel D z T) => [[]].
by rewrite IH.
Qed.

Theorem mc_C10_3 d (Ctx : Type) (sel : 'cV[rat]_d -> Tape -> Ctx -> op d) C D z T :
  (0 < d)%N ->
  execute sel (C ++ D) z T =
  (let r1 := execute sel C z T in
   let r2 := execute sel D r1.1.1 r1.1.2 in (r2.1.1, r2.1.2, r1.2 ++ r2.2)).
Proof. by move=> _; apply: execute_cat. Qed.

Lemma execute_rcons d Ctx (sel : 'cV[rat]_d -> Tape -> Ctx -> op d) C c z T :
  (execute sel (rcons C c) z T).1 =
  run (sel (execute sel C z T).1.1 (execute sel C z T).1.2 c)
      (execute sel C z T).1.1 (execute sel C z T).1.2.
Proof. by rewrite -cats1 execute_cat. Qed.

(* C10.2: prefix quantities state_i, tape_i, op_i; suffix_i by the stated recursion. *)
Definition st d Ctx (sel : 'cV[rat]_d -> Tape -> Ctx -> op d) cs z T i := (execute sel (take i cs) z T).1.1.
Definition tp d Ctx (sel : 'cV[rat]_d -> Tape -> Ctx -> op d) cs z T i := (execute sel (take i cs) z T).1.2.
Fixpoint suffix d Ctx (sel : 'cV[rat]_d -> Tape -> Ctx -> op d) (c0 : Ctx) cs z T i : Tape :=
  if i is i'.+1 then
    suffix sel c0 cs z T i' ++
    read (forms (sel (st sel cs z T i') (tp sel cs z T i') (nth c0 cs i'))) (st sel cs z T i')
  else [::].

Theorem mc_C10_2 d Ctx (sel : 'cV[rat]_d -> Tape -> Ctx -> op d) (c0 : Ctx) cs z T :
  (0 < d)%N ->
  forall i, (i <= size cs)%N ->
  [/\ tp sel cs z T i = T ++ suffix sel c0 cs z T i,
      (size T <= size (tp sel cs z T i))%N &
      take (size T) (tp sel cs z T i) = T].
Proof.
move=> _ i hi.
suff e : tp sel cs z T i = T ++ suffix sel c0 cs z T i.
  by rewrite e size_cat leq_addr take_size_cat.
elim: i hi => [|i IH] hi; first by rewrite /tp take0 /= cats0.
rewrite /tp (take_nth c0) // execute_rcons /= -/(tp sel cs z T i) -/(st sel cs z T i).
by rewrite IH ?(ltnW hi) // catA.
Qed.

(* ---------------- C12 ---------------- *)
(* Finite tables: states 'I_N, contexts 'I_C, labels 'I_R, questions 'I_M. *)
Section C12.
Definition fq N C R (f : 'I_N -> 'I_C -> 'I_N) (q : 'I_N -> 'I_R) (rep : 'I_R -> 'I_N) a j :=
  q (f (rep a) j).
Definition oq N M R (obs : 'I_N -> 'I_M -> rat) (rep : 'I_R -> 'I_N) a k := obs (rep a) k.
End C12.

Definition C12carrier N C R M (q : 'I_N -> 'I_R) (rep : 'I_R -> 'I_N) :=
  [/\ (1 <= N)%N, (1 <= C)%N, (1 <= R)%N & forall a, q (rep a) = a] /\ (0 <= M)%N.

Definition C12hyp N C R M (f : 'I_N -> 'I_C -> 'I_N) (q : 'I_N -> 'I_R) (obs : 'I_N -> 'I_M -> rat) :=
  forall i i', q i = q i' -> (forall j, q (f i j) = q (f i' j)) /\ (forall k, obs i k = obs i' k).

Theorem mc_C12_1 N C R M (f : 'I_N -> 'I_C -> 'I_N) (q : 'I_N -> 'I_R) (obs : 'I_N -> 'I_M -> rat) (rep : 'I_R -> 'I_N) :
  @C12carrier N C R M q rep -> C12hyp f q obs ->
  (forall i j, q (f i j) = fq f q rep (q i) j) /\ (forall i k, obs i k = oq obs rep (q i) k).
Proof.
move=> [[_ _ _ hr] _] h; split.
  by move=> i j; rewrite /fq; have [-> _] := h i (rep (q i)) (esym (hr _)).
by move=> i k; rewrite /oq; have [_ ->] := h i (rep (q i)) (esym (hr _)).
Qed.

Theorem mc_C12_2 N C R M (f : 'I_N -> 'I_C -> 'I_N) (q : 'I_N -> 'I_R) (obs : 'I_N -> 'I_M -> rat) (rep : 'I_R -> 'I_N) (js : seq 'I_C) (i0 : 'I_N) :
  @C12carrier N C R M q rep -> C12hyp f q obs ->
  let i_ n := foldl f i0 (take n js) in
  let a_ n := foldl (fq f q rep) (q i0) (take n js) in
  forall n, (n <= size js)%N -> q (i_ n) = a_ n /\ (forall k, obs (i_ n) k = oq obs rep (a_ n) k).
Proof.
move=> Cr h i_ a_ n _.
have [hf ho] := mc_C12_1 Cr h.
have e : forall s i, q (foldl f i s) = foldl (fq f q rep) (q i) s.
  by elim=> [|j s IH] i //=; rewrite IH hf.
by split; [exact: e | move=> k; rewrite ho /a_ /i_ e].
Qed.

Theorem mc_C12_3 N C R M (f : 'I_N -> 'I_C -> 'I_N) (q : 'I_N -> 'I_R) (obs : 'I_N -> 'I_M -> rat) (rep : 'I_R -> 'I_N) (i i' : 'I_N) :
  @C12carrier N C R M q rep -> q i = q i' ->
  (exists j, q (f i j) <> q (f i' j)) \/ (exists k, obs i k <> obs i' k) ->
  forall (g : 'I_R -> 'I_C -> 'I_R) (h : 'I_R -> 'I_M -> rat),
    ~ ((forall i j, q (f i j) = g (q i) j) /\ (forall i k, obs i k = h (q i) k)).
Proof.
move=> _ e [[j hj]|[k hk]] g h [hg hh].
  by apply: hj; rewrite !hg e.
by apply: hk; rewrite !hh e.
Qed.

(* ---------------- C13 ---------------- *)
Definition C13hyp N C R (q : 'I_N -> 'I_R) (app : 'I_N -> 'I_C -> seq rat) :=
  forall i i' j, q i = q i' -> app i j = app i' j.
Definition appq N C R (app : 'I_N -> 'I_C -> seq rat) (rep : 'I_R -> 'I_N) a j := app (rep a) j.

Theorem mc_C13_1 N C R M (f : 'I_N -> 'I_C -> 'I_N) (q : 'I_N -> 'I_R) (obs : 'I_N -> 'I_M -> rat) (rep : 'I_R -> 'I_N) (app : 'I_N -> 'I_C -> seq rat) :
  @C12carrier N C R M q rep -> C12hyp f q obs -> @C13hyp N C R q app ->
  forall i j, app i j = appq app rep (q i) j.
Proof. by move=> [[_ _ _ hr] _] _ h i j; rewrite /appq (h i (rep (q i)) j (esym (hr _))). Qed.

Fixpoint ftape N C (f : 'I_N -> 'I_C -> 'I_N) (app : 'I_N -> 'I_C -> seq rat)
  (i : 'I_N) (js : seq 'I_C) (Tp : seq rat) : seq rat :=
  if js is j :: js' then ftape f app (f i j) js' (Tp ++ app i j) else Tp.

Theorem mc_C13_2 N C R M (f : 'I_N -> 'I_C -> 'I_N) (q : 'I_N -> 'I_R) (obs : 'I_N -> 'I_M -> rat) (rep : 'I_R -> 'I_N) (app : 'I_N -> 'I_C -> seq rat)
  (js : seq 'I_C) (i0 : 'I_N) (T : seq rat) :
  @C12carrier N C R M q rep -> C12hyp f q obs -> @C13hyp N C R q app ->
  forall n, (n <= size js)%N ->
  q (foldl f i0 (take n js)) = foldl (fq f q rep) (q i0) (take n js) /\
  ftape f app i0 (take n js) T = ftape (fq f q rep) (appq app rep) (q i0) (take n js) T.
Proof.
move=> Cr h hA n _; have [hf _] := mc_C12_1 Cr h; split.
  by elim: (take n js) i0 => [|j s IH] i //=; rewrite IH hf.
have ha := mc_C13_1 Cr h hA.
elim: (take n js) i0 T => [|j s IH] i Tp //=.
by rewrite IH hf ha.
Qed.

Theorem mc_C13_3 N C R M (f : 'I_N -> 'I_C -> 'I_N) (q : 'I_N -> 'I_R) (obs : 'I_N -> 'I_M -> rat) (rep : 'I_R -> 'I_N) (app : 'I_N -> 'I_C -> seq rat) (i i' : 'I_N) (j : 'I_C) :
  @C12carrier N C R M q rep ->
  q i = q i' -> q (f i j) = q (f i' j) -> app i j <> app i' j ->
  q (f i j) = q (f i' j) /\
  (forall g : 'I_R -> 'I_C -> seq rat, ~ (app i j = g (q i) j /\ app i' j = g (q i') j)).
Proof. by move=> _ e ef ne; split=> // g [h1 h2]; apply: ne; rewrite h1 h2 e. Qed.
