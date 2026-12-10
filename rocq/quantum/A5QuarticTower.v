(** The signed entries of the pathion Gram matrix are the coordinates of
    multiplication in the recursive real pair tower. A right basis factor
    selects one input coordinate on its XOR diagonal at every level. *)
From Stdlib Require Import Reals ZArith Lia Ring.
Require Import CdTowerBasisSign CdTowerRing CdTowerRingBasis CdTowerBasisBridge CdTowerModuleBridge.
Require Import CdTowerDomain A5QuarticMaximum.

Module RightBasisAction (D : CommutativeRing).
Module M := TowerModuleBridge D.
Import M M.BB M.BB.B M.BB.B.T.


Theorem mul_basis_coordinate k x j r : (j < Nat.pow 2 k)%nat -> (r < Nat.pow 2 k)%nat ->
  coord k (mul k x (basis k j)) r = D.mul (coord k x (Nat.lxor r j)) (ring_sign k (Nat.lxor r j) j).
Proof.
  intros Hj Hr.
  assert (Hshift := CdTowerBasisSign.lxor_lt k r j Hr Hj).
  assert (expand : mul k x (basis k j) =
    mul k (tsum k (Nat.pow 2 k) (fun m => scale k (coord k x m) (basis k m))) (basis k j))
    by (f_equal; apply decompose).
  rewrite expand. change (coord k ((fun z => mul k z (basis k j))
    (tsum k (Nat.pow 2 k) (fun m => scale k (coord k x m) (basis k m)))) r =
      D.mul (coord k x (Nat.lxor r j)) (ring_sign k (Nat.lxor r j) j)).
  pose proof (linear_tsum k (fun z => mul k z (basis k j)) (Nat.pow 2 k)
    (fun m => scale k (coord k x m) (basis k m)) (proj1 (mul_bilinear k) (basis k j))) as Hlinear.
  cbv beta in Hlinear. cbv beta. rewrite Hlinear, coord_tsum.
  rewrite (dsum_ext _ _ (fun m => D.mul (D.mul (coord k x m) (ring_sign k m j))
    (if Nat.eqb m (Nat.lxor r j) then D.one else D.zero))).
  - rewrite dsum_delta, (proj2 (Nat.ltb_lt _ _) Hshift). reflexivity.
  - intros m Hm. pose proof (CdTowerBasisSign.lxor_lt k m j Hm Hj) as Hmj.
    rewrite mul_scale_l, coord_scale, basis_mul_ring_sign, coord_scale, coord_basis by assumption.
    rewrite (Nat.lxor_comm m j), lxor_eqb_shift, (Nat.lxor_comm j r).
    apply (Rmul_assoc D.ring_th).
Qed.
End RightBasisAction.

Module RealBasisAction := RightBasisAction RDomain.
Module PathionTower.
Module B := RealBasisAction.M.BB.B.
Local Open Scope R_scope.

Theorem real_left_entry (x : RTower.cd 5) j r : (j < 32)%nat -> (r < 32)%nat ->
  RTower.coord 5 (RTower.mul 5 x (B.basis 5 j)) r =
  PathionGram.left_entry (RTower.coord 5 x) r j.
Proof.
  intros Hj Hr. pose proof (RealBasisAction.mul_basis_coordinate 5 x j r Hj Hr) as H.
  unfold PathionGram.left_entry. rewrite <- TowerSign.sign_sigma.
  assert (coords : RTower.coord = B.T.coord) by reflexivity.
  assert (products : RTower.mul = B.T.mul) by reflexivity.
  rewrite products, coords.
  rewrite H. unfold RealBasisAction.M.BB.ring_sign, TowerSign.sign.
  destruct (TowerSign.neg_sign 5 (Nat.lxor r j) j); apply Rmult_comm.
Qed.

(** Expansion in the real basis realizes every 32-coordinate operand. *)
Theorem coordinates_cover (f : nat -> R) :
  exists x : RTower.cd 5, forall j, (j < 32)%nat -> RTower.coord 5 x j = f j.
Proof.
  exists (B.tsum 5 32 (fun i => B.T.scale 5 (f i) (B.basis 5 i))).
  intros j Hj. assert (coords : RTower.coord = B.T.coord) by reflexivity. rewrite coords.
  exact (RealBasisAction.M.coord_combination 5 f j Hj).
Qed.

End PathionTower.
