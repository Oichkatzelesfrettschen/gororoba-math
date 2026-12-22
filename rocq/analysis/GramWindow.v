(** The window bound of a measure from bounds on its singular intervals.

    Restatement over a realType of DyadicWindow (rocq/quantum/GramWindow.v),
    which states the scale steps over the Stdlib reals, and the
    measure form of Lean GramLimit.windowOfCompression (GramWindow.lean)
    for one measure in place of a weak limit: the bounds on the closed
    intervals edge r, for r below a larger radius d, are hypotheses.

    The import attribute is the one of GramAtom.v. *)
#[warnings="-notation-overridden,-ambiguous-paths,-notation-incompatible-prefix,-deprecated-transitive-library-file,-warn-transitive-library-file"]
From mathcomp Require Import boot order algebra boolp classical_sets functions
  reals ereal topology normedtype sequences exp measure
  lebesgue_stieltjes_measure lebesgue_measure arithmetic_tactic.
From GororobaAnalysis Require Import GramAtom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports MeasurableR.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Window.
Variable R : realType.

(** At radius t^3 the first dyadic block above 1/t^2 has size at most
    2/t^2. Index zero denotes the block of size two. *)
Lemma scale_exists (t : R) : 0 < t -> t <= 1 ->
  exists n, 1 <= 2 ^+ n.+1 * t ^+ 2 <= 2.
Proof.
move=> t0 t1; have s0 : 0 < t ^+ 2 by rw exprn_gt0.
have s1 : t ^+ 2 <= 1 by rw exprn_ile1 // ltW.
have ex : exists m, 1 <= 2 ^+ m * t ^+ 2 :> R.
  exists (Num.bound (t ^+ 2)^-1); rw -ler_pdivrMr // mul1r.
  apply: ltW; apply: (lt_le_trans (y := (Num.bound (t ^+ 2)^-1)%:R)).
    by apply: archi_boundP; rw invr_ge0 ltW.
  by rw -natrX ler_nat ltnW // ltn_expl.
case: (ex_minnP ex) => -[|n] big least.
  by exists 0%N; rw expr0 mul1r in big; rw expr1; apply/andP; split; lra.
exists n; rw big /=.
have small : 2 ^+ n * t ^+ 2 < 1 :> R.
  by rw ltNge; apply/negP => /least; rw ltnn.
by rw exprS -mulrA; lra.
Qed.

(** The interval bound at d = 17 t^3 / 16 and block size m is at most
    16 t^2. *)
Lemma scale_bound (t m : R) : 0 < t -> 0 <= m -> 1 <= m * t ^+ 2 <= 2 ->
  8 * (17 * t ^+ 3 / 16) * Num.sqrt m + 5 / (2 * m) <= 16 * t ^+ 2.
Proof.
move=> t0 m0 /andP[lo hi].
have mp : 0 < m.
  rw lt_neqAle m0 andbT; apply/negP => /eqP e.
  by move: lo; rw -e mul0r ler10.
have s0 : 0 <= Num.sqrt m by exact: sqrtr_ge0.
have ts : t * Num.sqrt m <= 3 / 2.
  have sq : (t * Num.sqrt m) ^+ 2 <= 2.
    by rw exprMn sqr_sqrtr // mulrC.
  have p : 0 <= t * Num.sqrt m by rw mulr_ge0 // ltW.
  move: sq p; set u := t * _ => sq p; nra.
have rem : 5 / (2 * m) <= 5 / 2 * t ^+ 2.
  have m2 : 0 < 2 * m by rw mulr_gt0.
  rw ler_pdivrMr //; nra.
have main : t ^+ 2 * (t * Num.sqrt m) <= t ^+ 2 * (3 / 2).
  by rw ler_wpM2l // sqr_ge0.
have -> : 8 * (17 * t ^+ 3 / 16) * Num.sqrt m
    = 17 / 2 * (t ^+ 2 * (t * Num.sqrt m)) by field.
have t2 : 0 <= t ^+ 2 by exact: sqr_ge0.
lra.
Qed.

Variable mu : {measure set R -> \bar R}.

(** For a measure of total mass at most one, the interval bounds, for every
    block size and every radius below a larger one, give the window bound.
    From t = 1/4 on the total mass suffices; below it the radius r = t^3
    takes d = 17 r / 16. *)
Theorem window_of_intervals :
  (forall n (r d : R), 0 < r -> r < d -> d <= 2^-1 ->
    (mu (edge r) <= (8 * d * Num.sqrt (2 ^+ n.+1)
      + 5 / (2 * 2 ^+ n.+1))%:E)%E) ->
  (mu setT <= 1%:E)%E ->
  window mu.
Proof.
move=> bound total r r0 r1.
have r2 : r < 2 by apply: le_lt_trans r1 _; lra.
have meas : measurable (edge r).
  by rw edge_itv ?(ltW r0) //; exact: measurable_itv.
pose t : R := r `^ 3^-1.
have t0 : 0 < t by rw powR_gt0.
have cube : t ^+ 3 = r.
  rw -powR_mulrn ?(ltW t0) // /t -powRrM mulVf ?pnatr_eq0 // powRr1 //.
  exact: ltW.
have square : t ^+ 2 = r `^ (2 / 3).
  rw -powR_mulrn ?(ltW t0) // /t -powRrM; congr (_ `^ _).
  by rw mulrC.
rw -square.
have [big|small] := leP 4^-1 t.
  apply: (le_trans (y := mu setT)).
    by apply: le_measure; rw ?inE.
  apply: (le_trans total); rw lee_fin.
  have : 4^-1 ^+ 2 <= t ^+ 2 by apply: lerXn2r; rw ?nnegrE ?invr_ge0 ?ler0n ?(ltW t0).
  by rw expr2; lra.
have t1 : t <= 1 by lra.
have [n hn] := scale_exists t0 t1.
have cube_small : t ^+ 3 < 4^-1 ^+ 3.
  by apply: ltrXn2r; rw ?nnegrE ?invr_ge0 ?ler0n ?(ltW t0).
have rsmall : r < 64^-1.
  by move: cube_small; rw cube exprVn -natrX.
have rd : r < 17 * t ^+ 3 / 16 by rw cube; lra.
have dh : 17 * t ^+ 3 / 16 <= 2^-1 by rw cube; lra.
apply: (le_trans (bound n _ _ r0 rd dh)); rw lee_fin.
by apply: scale_bound => //; rw exprn_ge0 // ler0n.
Qed.

(** Zero mass at four from the same hypotheses, through
    GramAtom.window_no_atom. *)
Corollary no_atom_of_intervals :
  (forall n (r d : R), 0 < r -> r < d -> d <= 2^-1 ->
    (mu (edge r) <= (8 * d * Num.sqrt (2 ^+ n.+1)
      + 5 / (2 * 2 ^+ n.+1))%:E)%E) ->
  (mu setT <= 1%:E)%E ->
  mu [set 4] = 0%E.
Proof. by move=> bound total; apply/window_no_atom/window_of_intervals. Qed.

End Window.
