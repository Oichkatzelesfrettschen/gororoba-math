(** Componentwise extension of the integral derivation family. *)

From Stdlib Require Import Ring Lia.
Require Import CdTowerRing CdTowerRingBasis CdTowerRingBaseChange.
Require Import MatrixSplittingCertificate CdTowerIntegralDerivations.

Module DerivationLifts (D : CommutativeRing).
Module I := IntegralDerivations D.
Import I I.LS I.LS.BC.
Add Ring lift_ring : D.ring_th.

Definition preserves_star k (f : TB.cd k -> TB.cd k) :=
  forall x, f (TB.conjugate k x) = TB.conjugate k (f x).

Lemma table_star t (Ht : t < 14) : preserves_star 4 (target_map 4 (table t)).
Proof.
  pose proof (target_map_linear 4 (table t)) as [A S].
  unfold preserves_star.
  apply (SB.linear_ext 4
    (fun x => target_map 4 (table t) (TB.conjugate 4 x))
    (fun x => TB.conjugate 4 (target_map 4 (table t) x))).
  - split; intros; [rewrite TB.conj_add, A | rewrite TB.conj_scale, S]; reflexivity.
  - split; intros; [rewrite A, TB.conj_add | rewrite S, TB.conj_scale]; reflexivity.
  - intros i Hi. rewrite <- tmap_basis, <- tmap_conj, !target_map_tmap, <- tmap_conj.
    f_equal. apply equal_sound.
    assert (E : forall_below 14 (fun n => forall_below 16 (fun j =>
      let f := source_map 4 (table n) in let u := SA.basis 4 j in
      equal 4 (f (TA.conjugate 4 u)) (TA.conjugate 4 (f u)))) = true)
      by (vm_compute; reflexivity).
    exact (forall_below_spec _ _ (forall_below_spec _ _ E t Ht) i Hi).
Qed.

Definition leibniz k (f : TB.cd k -> TB.cd k) :=
  forall x y, f (TB.mul k x y) = TB.add k (TB.mul k (f x) y) (TB.mul k x (f y)).

Lemma step k f : SB.linear k f -> preserves_star k f -> leibniz k f ->
  SB.linear (S k) (TB.diag k f) /\ preserves_star (S k) (TB.diag k f) /\
  leibniz (S k) (TB.diag k f).
Proof.
  intros [A M] C P. unfold preserves_star in C. unfold leibniz in P.
  split.
  - split; intros; unfold TB.diag; cbn [TB.add TB.scale fst snd];
      [rewrite !A | rewrite !M]; reflexivity.
  - split.
    + intro x. unfold TB.diag. cbn [TB.conjugate fst snd]. now rewrite C, M.
    + intros x y. unfold TB.diag. cbn [TB.mul TB.add fst snd].
      rewrite !A, !M, !P, !C.
      f_equal; apply TB.ext; intros i _; rewrite !TB.coord_add;
        try rewrite !TB.coord_scale, !TB.coord_add; ring.
Qed.

Fixpoint extend k (f : TB.cd 4 -> TB.cd 4) : TB.cd (k + 4) -> TB.cd (k + 4) :=
  match k as n return TB.cd (n + 4) -> TB.cd (n + 4) with
  | O => f
  | S n => TB.diag (n + 4) (extend n f)
  end.

Definition column k t := extend k (target_map 4 (table t)).

Theorem column_laws k t (Ht : t < 14) :
  SB.linear (k + 4) (column k t) /\ preserves_star (k + 4) (column k t) /\
  leibniz (k + 4) (column k t).
Proof.
  induction k as [|k [L [C P]]].
  - split; [apply target_map_linear | exact (conj (table_star t Ht) (derivation t Ht))].
  - exact (step _ _ L C P).
Qed.

Theorem extend_commutator k f g x :
  extend k (fun z => TB.add 4 (f (g z)) (TB.scale 4 TB.neg_one (g (f z)))) x =
  TB.add (k + 4) (extend k f (extend k g x))
    (TB.scale (k + 4) TB.neg_one (extend k g (extend k f x))).
Proof.
  induction k as [|k IH]; [reflexivity |].
  destruct x as [x y]. exact (f_equal2 pair (IH x) (IH y)).
Qed.

Lemma column_lift k t (Ht : t < 14) x :
  column k t (TB.lift 4 k x) = TB.lift 4 k (column 0 t x).
Proof.
  induction k as [|k IH]; [reflexivity |].
  change ((column k t (TB.lift 4 k x), column k t (TB.zero (k + 4))) =
    (TB.lift 4 k (column 0 t x), TB.zero (k + 4))).
  now rewrite IH, (SB.linear_zero _ _ (proj1 (column_laws k t Ht))).
Qed.

Lemma lift_sum k n g :
  SB.tsum (k + 4) n (fun i => TB.lift 4 k (g i)) = TB.lift 4 k (SB.tsum 4 n g).
Proof.
  induction n as [|n IH]; cbn [SB.tsum].
  - symmetry. apply TB.lift_zero.
  - now rewrite IH, TB.lift_add.
Qed.

(** Independent Rocq proof of the specialization of
    CayleyDickson.Tower.independent_sedenion_columns in
    lean/GororobaMath/CayleyDickson/DerivationLifts.lean with R = D (identity star),
    F t = target_map 4 (table t), h = derivations_independent n = k,
    and the same coefficient function a.
    Bounded indices t < 14 encode Fin 14. The pair recursion writes
    k + 4 for the level that Lean writes 4 + k. *)
Theorem independent k (a : nat -> D.t) :
  (forall x, SB.tsum (k + 4) 14 (fun t => TB.scale (k + 4) (a t) (column k t x)) =
    TB.zero (k + 4)) -> forall t, t < 14 -> a t = D.zero.
Proof.
  intro Hrel. apply derivations_independent. intro x.
  apply (TB.lift_zero_inv 4 k). rewrite <- lift_sum, <- (Hrel (TB.lift 4 k x)).
  apply SB.tsum_ext. intros t Ht. rewrite column_lift by exact Ht.
  symmetry. apply TB.lift_scale.
Qed.

End DerivationLifts.

Module RealLifts := DerivationLifts CdTowerDomain.RDomain.
