(** Zero mass at four for a measure on the reals, from the singular window
    bound or from bounds on shrinking open intervals.

    Lean proves the conclusion for the limiting Gram law outright:
    GramLimit.gauss_window_law (GramSphereCoupling.lean) gives
    Window limitingLaw, and GramLimit.gauss_tail gives mass zero at four.
    The theorems here take the window bound, or the interval bounds, as a
    hypothesis on an arbitrary measure mu; no Rocq source constructs the
    limiting law yet.

    Each import of rocq-mathcomp-analysis 1.20.0 prints warnings of the
    library's own notations, coercion paths and internal files, three classes
    of them in the default set. The attribute disables those five classes for
    the import command alone; every later command compiles under
    -w all,+default. *)
#[warnings="-notation-overridden,-ambiguous-paths,-notation-incompatible-prefix,-deprecated-transitive-library-file,-warn-transitive-library-file"]
From mathcomp Require Import boot order algebra boolp classical_sets functions
  reals ereal topology normedtype sequences exp measure
  lebesgue_stieltjes_measure lebesgue_measure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports MeasurableR.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Atom.
Variable R : realType.

Lemma real_atom (x c : R) : 0 <= x -> (forall n, x <= c * 4^-1 ^+ n) -> x = 0.
Proof.
move=> x0 h; apply/eqP; rw eq_le x0 andbT leNgt; apply/negP => xp.
have h4 : `|(4^-1 : R)| < 1.
  by rw ger0_norm ?invr_ge0 ?ler0n // invf_lt1 ?ltr0n // ltr1n.
have [N _ hN] := cvgr_lt _ (cvg_geometric c h4) _ xp.
by move: (hN N (leqnn N)); rw /= ltNge h.
Qed.

Lemma ereal_atom (a : \bar R) (c : R) : (0 <= a)%E ->
  (forall n, a <= (c * 4^-1 ^+ n)%:E)%E -> a = 0%E.
Proof.
case: a => [x | |] a0 h.
- rw lee_fin in a0; congr (_%:E); apply: (real_atom (c := c) a0) => n.
  by move: (h n); rw lee_fin.
- by move: (h 0%N); rw leye_eq.
- by move: a0; rw leeNy_eq.
Qed.

(** The open interval of radius (1/8)^n about four. *)
Definition shrink (n : nat) : set R := `](4 - 8^-1 ^+ n), (4 + 8^-1 ^+ n)[%classic.

(** The squared singular values whose square root lies within r of two. *)
Definition edge (r : R) : set R := [set x | `|2 - Num.sqrt x| <= r].

Lemma sqrt4 : Num.sqrt 4 = 2 :> R.
Proof. by have := sqrtr_sqr (2 : R); rw ger0_norm // expr2 -natrM. Qed.

Lemma edge_itv (r : R) : 0 <= r -> r < 2 ->
  edge r = [set` `[(2 - r) ^+ 2, (2 + r) ^+ 2]].
Proof.
move=> r0 r2; have d0 : 0 <= 2 - r by rw subr_ge0 ltW.
rw /edge; apply/seteqP; split => x /=; rw in_itv /=.
- rw ler_distlC => /andP[lo hi].
  have s0 : 0 < Num.sqrt x by apply: lt_le_trans lo; rw subr_gt0.
  have x0 : 0 <= x by apply: ltW; rw -sqrtr_gt0.
  have p0 : 0 <= 2 + r by rw addr_ge0.
  by rw -(sqr_sqrtr x0) !ler_sqr ?nnegrE ?sqrtr_ge0 ?d0 ?p0 ?lo ?hi.
- case/andP => lo hi; rw ler_distlC.
  have x0 : 0 <= x by apply: le_trans lo; exact: sqr_ge0.
  rw -(ger0_norm d0) -sqrtr_sqr ler_wsqrtr //=.
  by rw -[2 + r]ger0_norm ?addr_ge0 // -sqrtr_sqr ler_wsqrtr.
Qed.

Variable mu : {measure set R -> \bar R}.

(** Measure form of StrictTail.atom (GramStrict.v) and of Lean
    GramLimit.atomFour: bounds on the shrinking open intervals give mass
    zero at four. The Lean theorem takes a finite measure; monotonicity
    alone carries the proof here, so mu may be any measure. *)
Theorem atom_four :
  (forall n, mu (shrink n) <= (16 * 4^-1 ^+ n)%:E)%E -> mu [set 4] = 0%E.
Proof.
move=> h; apply: (ereal_atom (c := 16)); first exact: measure_ge0.
move=> n; apply: le_trans (h n); apply: le_measure; rw ?inE.
- exact: measurable_set1.
- exact: measurable_itv.
- have e0 : 0 < 8^-1 ^+ n :> R by rw exprn_gt0 // invr_gt0 ltr0n.
  by move=> _ ->; rw /shrink /= in_itv /= ltrBlDr !ltrDl e0.
Qed.

(** The window bound of Lean GramLimit.Window: mass at most
    16 r^(2/3) for 0 < r <= 1/2, with measure values in the extended
    reals in place of Measure.real. *)
Definition window := forall r : R, 0 < r -> r <= 2^-1 ->
  (mu (edge r) <= (16 * r `^ (2 / 3))%:E)%E.

Lemma window_scale n : (2^-1 ^+ (3 * n.+1) : R) `^ (2 / 3) = 4^-1 * 4^-1 ^+ n.
Proof.
rw -powR_mulrn ?invr_ge0 ?ler0n // -powRrM.
have -> : ((3 * n.+1)%:R * (2 / 3) : R) = (2 * n.+1)%:R.
  by rw natrM natrM mulrC mulrA mulrC -!mulrA mulVf ?pnatr_eq0 // mulr1 mulrC.
rw powR_mulrn ?invr_ge0 ?ler0n // exprM -exprS.
by congr (_ ^+ _); rw exprVn expr2 -natrM.
Qed.

(** Measure form of Lean GramLimit.Window.noAtom: the window bound gives
    mass zero at four. Four lies in every window, since its square root
    is two, so the radii 2^(-3(n+1)) give mass at most 4 * (1/4)^n. *)
Theorem window_no_atom : window -> mu [set 4] = 0%E.
Proof.
move=> w; apply: (ereal_atom (c := 4)); first exact: measure_ge0.
move=> n; pose r : R := 2^-1 ^+ (3 * n.+1).
have r0 : 0 < r by rw exprn_gt0 // invr_gt0 ltr0n.
have h1 : (2^-1 : R) <= 1 by rw invf_le1 ?ltr0n // ler1n.
have r1 : r <= 2^-1.
  by rw /r -[leRHS]expr1; apply: ler_wiXn2l => //; rw invr_ge0 ler0n.
have r2 : r < 2.
  apply: le_lt_trans r1 _; apply: (le_lt_trans h1); by rw ltr1n.
have e : 16 * r `^ (2 / 3) = 4 * 4^-1 ^+ n.
  rw window_scale mulrA; congr (_ * _).
  by rw (_ : 16 = 4 * 4 :> R) ?mulfK ?pnatr_eq0 // -natrM.
rw -e; apply: le_trans (w r r0 r1); apply: le_measure; rw ?inE.
- exact: measurable_set1.
- by rw edge_itv ?(ltW r0) //; exact: measurable_itv.
- by move=> _ ->; rw /edge /= sqrt4 subrr normr0 ltW.
Qed.

End Atom.
