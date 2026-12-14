(** Real specialization of extendDerivation_bijective and derivationLieEquiv
    in lean/GororobaMath/CayleyDickson/DerivationRestriction.lean.
    Read n+3 as the level and law as membership in the derivation
    subspace. The inverse identities use pointwise equality on maps.
    The bracket is the endomorphism commutator. Read basis_octonions
    together with expansion3_sum, with natural indices below 14.

    star uses two rows of the coefficient equations. The unit column
    vanishes, and every other column has zero scalar component.
    Thus componentwise extension applies to every derivation. *)
From Stdlib Require Import Reals Lra Lia PeanoNat.
Require Import CdTowerIntegralDerivations CdTowerDomain CdTowerCrossRows CdTowerRealSpan.
Import CrossRows Sh Sh.A.NB.MB.BB RealSpan.
Import RealLifts.I.LS.BC.SB RealLifts.I.LS.BC.TB.

Module RealRestriction.

Lemma scalar_coordinate k : forall x, coord k x 0 = re k x.
Proof.
  induction k as [|k IH]; intro x; [reflexivity |].
  assert (H : 0 < 2 ^ k) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  cbn [coord re]. rewrite (proj2 (Nat.ltb_lt _ _) H).
  apply IH.
Qed.

Theorem star k F (L : law k F) : RealLifts.preserves_star k F.
Proof.
  destruct L as [A P]. pose proof (proj1 (leibniz_iff k F A) P) as E.
  destruct A as [U M]. unfold RealLifts.preserves_star.
  apply (linear_ext k (fun x => F (conjugate k x)) (fun x => conjugate k (F x))).
  - split; intros; [rewrite conj_add, U | rewrite conj_scale, M]; reflexivity.
  - split; intros; [rewrite U, conj_add | rewrite M, conj_scale]; reflexivity.
  - intros i Hi. rewrite conj_basis, M by assumption.
    destruct i as [|i].
    + assert (Z : F (basis k 0) = zero k).
      { apply ext. intros w Hw. rewrite coord_zero.
        pose proof (unit_entry _ F E w Hw) as H. unfold entry in H.
        now rewrite Nat.lxor_0_l in H. }
      rewrite Z, conj_zero.
      change (scale k (unit_conj 0) (F (basis k 0)) = zero k).
      rewrite Z. apply scale_zero.
    + symmetry. apply re_zero_pure. rewrite <- scalar_coordinate.
      pose proof (scalar_entry _ F E regular _ Hi) as H.
      unfold entry in H. now rewrite Nat.lxor_nilpotent in H.
Qed.

Lemma extend_law k F (L : law k F) : law (S k) (diag k F).
Proof.
  destruct (RealLifts.step k F (proj1 L) (star k F L) (proj2 L)) as [A [_ P]].
  exact (conj A P).
Qed.

Theorem reconstruct k (hk : 3 <= k) F (L : law (S k) F) :
  forall x, F x = diag k (read k F) x.
Proof.
  apply (read_injective k hk _ _ L (extend_law k _ (read_law k F L))).
  reflexivity.
Qed.

Definition bracket k (F G : cd k -> cd k) x :=
  add k (F (G x)) (scale k (-1)%R (G (F x))).

Lemma bracket_law k F G (LF : law k F) (LG : law k G) :
  law k (bracket k F G).
Proof.
  destruct LF as [[A M] P], LG as [[B N] Q]. unfold bracket. split.
  - split; intros; [rewrite !A, !B, !A | rewrite !M, !N, !M]; coordinates.
  - intros x y. rewrite Q, P, A, B, !P, !Q, mul_add_l, mul_add_r,
      mul_scale_l, mul_scale_r. coordinates.
Qed.

Fixpoint up n (F : cd 3 -> cd 3) : cd (n+3) -> cd (n+3) :=
  match n as m return cd (m+3) -> cd (m+3) with
  | 0 => F
  | S m => diag (m+3) (up m F)
  end.

Fixpoint down n : (cd (n+3) -> cd (n+3)) -> cd 3 -> cd 3 :=
  match n as m return (cd (m+3) -> cd (m+3)) -> cd 3 -> cd 3 with
  | 0 => fun F => F
  | S m => fun F => down m (read (m+3) F)
  end.

Lemma up_law n F : law 3 F -> law (n+3) (up n F).
Proof.
  induction n as [|n IH]; [exact (fun L => L) |].
  intro L. exact (extend_law (n+3) _ (IH L)).
Qed.

Lemma down_law n : forall F, law (n+3) F -> law 3 (down n F).
Proof.
  induction n as [|n IH]; intros F L; [exact L |].
  exact (IH _ (read_law (n+3) F L)).
Qed.

Lemma down_up n F : down n (up n F) = F.
Proof. induction n as [|n IH]; [reflexivity | exact IH]. Qed.

Lemma up_down n : forall F, law (n+3) F -> forall x, up n (down n F) x = F x.
Proof.
  induction n as [|n IH]; intros F L x; [reflexivity |].
  specialize (IH _ (read_law (n+3) F L)).
  transitivity (diag (n+3) (read (n+3) F) x).
  - cbn [up down]. unfold diag. now rewrite !IH.
  - symmetry. exact (reconstruct (n+3) (ltac:(lia)) F L x).
Qed.

Lemma up_linear n F G a b : forall x,
  up n (fun t => add 3 (scale 3 a (F t)) (scale 3 b (G t))) x =
  add (n+3) (scale (n+3) a (up n F x)) (scale (n+3) b (up n G x)).
Proof.
  induction n as [|n IH]; intro x; [reflexivity |].
  cbn [up]. unfold diag. rewrite !IH. reflexivity.
Qed.

Lemma up_bracket n F G : forall x,
  up n (bracket 3 F G) x = bracket (n+3) (up n F) (up n G) x.
Proof.
  induction n as [|n IH]; intro x; [reflexivity |].
  cbn [up]. unfold diag. rewrite !IH. reflexivity.
Qed.

Lemma down_ext n : forall F G, (forall x, F x = G x) ->
  forall x, down n F x = down n G x.
Proof.
  induction n as [|n IH]; intros F G H; [exact H |].
  apply (IH (read (n+3) F) (read (n+3) G)). intro x. unfold read. now rewrite H.
Qed.

Lemma up_ext n F G (H : forall x, F x = G x) :
  forall x, up n F x = up n G x.
Proof.
  induction n as [|n IH]; [exact H |].
  intro x. cbn [up]. unfold diag. now rewrite !IH.
Qed.

Lemma down_linear n : forall F G a b x,
  down n (fun t => add (n+3) (scale (n+3) a (F t)) (scale (n+3) b (G t))) x =
  add 3 (scale 3 a (down n F x)) (scale 3 b (down n G x)).
Proof.
  induction n as [|n IH]; intros F G a b x; [reflexivity |].
  exact (IH (read (n+3) F) (read (n+3) G) a b x).
Qed.

Lemma down_bracket n F G (LF : law (n+3) F) (LG : law (n+3) G) x :
  down n (bracket (n+3) F G) x = bracket 3 (down n F) (down n G) x.
Proof.
  transitivity (down n (up n (bracket 3 (down n F) (down n G))) x).
  - apply down_ext. intro y. rewrite up_bracket. unfold bracket.
    now rewrite !(up_down n F LF), !(up_down n G LG).
  - now rewrite down_up.
Qed.

Lemma jacobi k F G H (LF : law k F) (LG : law k G) (LH : law k H) x :
  bracket k F (bracket k G H) x =
  add k (bracket k (bracket k F G) H x) (bracket k G (bracket k F H) x).
Proof.
  destruct LF as [[A M] _], LG as [[B N] _], LH as [[C P] _].
  unfold bracket. rewrite A, M, C, P, B, N. coordinates.
Qed.

Lemma bracket_ext k F G U V (A : forall t, F t = U t) (B : forall t, G t = V t) x :
  bracket k F G x = bracket k U V x.
Proof. unfold bracket. now rewrite !A, !B. Qed.

(** The reverse identity fails on a map that exchanges the two halves. *)
Lemma swap_obstruction :
  exists x, up 1 (down 1 (fun p => (snd p, fst p))) x <> (snd x, fst x).
Proof.
  exists (one 3, zero 3). intro H.
  pose proof (f_equal (fun p : cd 4 => re 3 (snd p)) H) as E.
  change (0%R = 1%R) in E. lra.
Qed.

Definition column t := read 3 (RealLifts.column 0 t).
Definition expansion3 a := read 3 (expansion 0 a).

Lemma expansion3_sum a x :
  expansion3 a x = tsum 3 14 (fun i => scale 3 (a i) (column i x)).
Proof. exact (read_sum 3 14 a (RealLifts.column 0) x). Qed.

Theorem basis_octonions :
  (forall t, t < 14 -> law 3 (column t)) /\
  (forall a, (forall x, expansion3 a x = zero 3) -> forall t, t < 14 -> a t = 0%R) /\
  (forall F, law 3 F -> exists a, forall x, F x = expansion3 a x).
Proof.
  split.
  - intros t Ht. apply read_law. exact (proj1 (basis_fourteen 0) t Ht).
  - split.
    + intros a H. apply (RealLifts.independent 0 a).
      intro x. change (expansion 0 a x = zero 4).
      rewrite (reconstruct 3 (le_n 3) _ (expansion_law 0 a)).
      change (diag 3 (expansion3 a) x = zero 4).
      unfold diag. rewrite !H. reflexivity.
    + intros F L. destruct (spanning 0 _ (extend_law 3 F L)) as [a H].
      exists a. intro x. exact (f_equal (@fst (cd 3) (cd 3)) (H (x, zero 3))).
Qed.

End RealRestriction.
