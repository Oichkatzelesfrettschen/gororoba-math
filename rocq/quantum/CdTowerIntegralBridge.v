(** Instance of CayleyDickson.Tower.derivationBasis_of_regular in
    lean/GororobaMath/CayleyDickson/RegularDerivationBasis.lean.
    R is D with identity star, k = 4, n = 14, T t is target_map 4
    (table t), and d is H.h 6. Fin 14 reads as the naturals below 14,
    and the finite sum reads as SB.tsum 4 14. The linearity field of
    each Lean map reads as SB.linear. The integer certificate supplies
    hT by derivation, hind by derivations_independent and hsplit by
    scaled_split. The remaining hypothesis hreg is the premise of
    derivation_basis. The conclusion basis_certificate expands the
    three clauses of DerivationBasis with these substitutions. *)

From Stdlib Require Import BinInt Ring.
Require Import CdTowerRing CdTowerIntegralDerivations.

Module IntegralBridge (D : CommutativeRing).
Module B := IntegralDerivations D.
Import B B.LS B.LS.BC.

Theorem scaled_split (F : TB.cd 4 -> TB.cd 4) (Lin : SB.linear 4 F)
    (Leib : forall x y, F (TB.mul 4 x y) = TB.add 4 (TB.mul 4 (F x) y) (TB.mul 4 x (F y))) :
    exists c : nat -> D.t, forall x,
      TB.scale 4 (H.h 6%Z) (F x) =
      SB.tsum 4 14 (fun t => TB.scale 4 (D.mul (H.h 6%Z) (c t)) (target_map 4 (table t) x)).
Proof.
  exists (reduced_coefficient F). intro x.
  assert (L : forall a b, (a < Nat.pow 2 4)%nat -> (b < Nat.pow 2 4)%nat ->
    F (TB.mul 4 (SB.basis 4 a) (SB.basis 4 b)) =
    TB.add 4 (TB.mul 4 (F (SB.basis 4 a)) (SB.basis 4 b))
             (TB.mul 4 (SB.basis 4 a) (F (SB.basis 4 b)))) by (intros; apply Leib).
  change 6%Z with scalar.
  rewrite (derivations_spanned F Lin L x).
  apply SB.tsum_ext. intros t _. rewrite span_coefficient_scalar. reflexivity.
Qed.

Theorem derivation_basis :
    (forall y, D.mul (H.h 6%Z) y = D.zero -> y = D.zero) -> basis_certificate.
Proof.
  intro Reg. split.
  - intros t Ht. split; [apply target_map_linear | exact (derivation t Ht)].
  - split; [exact derivations_independent |].
    intros F Lin Leib. destruct (scaled_split F Lin Leib) as [c E].
    exists c. intro x. apply TB.ext. intros i _.
    pose proof (f_equal (fun w => TB.coord 4 w i) (E x)) as Hx.
    cbn beta in Hx. rewrite TB.coord_scale, SB.coord_tsum in Hx.
    rewrite SB.coord_tsum.
    assert (S : forall n,
      SB.dsum n (fun t => TB.coord 4
        (TB.scale 4 (D.mul (H.h 6%Z) (c t)) (target_map 4 (table t) x)) i) =
      D.mul (H.h 6%Z) (SB.dsum n (fun t => TB.coord 4
        (TB.scale 4 (c t) (target_map 4 (table t) x)) i))).
    { intro n. induction n as [|m IH]; cbn [SB.dsum]; [ring |].
      rewrite IH, !TB.coord_scale. ring. }
    rewrite (S 14%nat) in Hx.
    set (a := TB.coord 4 (F x) i) in *.
    set (b := SB.dsum 14 (fun t => TB.coord 4
      (TB.scale 4 (c t) (target_map 4 (table t) x)) i)) in *.
    assert (Z : D.mul (H.h 6%Z) (D.sub a b) = D.zero).
    { transitivity (D.sub (D.mul (H.h 6%Z) a) (D.mul (H.h 6%Z) b)); [ring |].
      rewrite Hx. ring. }
    apply Reg in Z. transitivity (D.add (D.sub a b) b); [ring | rewrite Z; ring].
Qed.

End IntegralBridge.
