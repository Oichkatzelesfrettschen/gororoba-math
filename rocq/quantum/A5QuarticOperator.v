(** The recursive Cayley-Dickson product and inner product realize the
    sharp real pathion Gram bound and its equality cases. *)
From Stdlib Require Import Reals Lia Lra List.
Require Import A5QuarticMaximum A5QuarticFrames A5QuarticTower CdTowerDomain.
Module RecursiveGram.
Import PathionGram PathionFrames PathionTower.
Local Open Scope R_scope.

Lemma dot_coordinates (x y : RTower.cd 5) :
  RTower.dot 5 x y = rsum 32 (fun r => RTower.coord 5 x r * RTower.coord 5 y r).
Proof.
  unfold rsum. cbn [seq map fold_right RTower.dot RTower.coord Nat.pow Nat.ltb Nat.leb
    Nat.sub Nat.mul Nat.add].
  match goal with |- ?a = ?b => change (@eq R a b) end.
  unfold RDomain.add, RDomain.mul. ring.
Qed.

(** The Gram entry pairs the images of two basis elements under left
    multiplication by x. The sum of its squares equals the trace of the
    square of the symmetric Gram matrix. *)
Definition gram_entry (x : RTower.cd 5) (i j : nat) :=
  RTower.dot 5 (RTower.mul 5 x (B.basis 5 i)) (RTower.mul 5 x (B.basis 5 j)).
Definition gram_quartic (x : RTower.cd 5) :=
  rsum 32 (fun i => rsum 32 (fun j => gram_entry x i j * gram_entry x i j)).

Lemma gram_coordinates x : gram_quartic x = gram_trace_square (RTower.coord 5 x).
Proof.
  unfold gram_quartic, gram_trace_square. apply rsum_on. intros i Hi.
  apply rsum_on. intros j Hj. cbv zeta.
  assert (entries : gram_entry x i j =
      rsum 32 (fun r => left_entry (RTower.coord 5 x) r i * left_entry (RTower.coord 5 x) r j)).
  { unfold gram_entry. rewrite dot_coordinates. apply rsum_on. intros r Hr. now rewrite !real_left_entry by assumption. }
  now rewrite entries.
Qed.

Lemma coordinate_observables f g :
  (forall i, (i < 32)%nat -> f i = g i) ->
  length_square f = length_square g /\ gram_trace_square f = gram_trace_square g.
Proof.
  intro H. split.
  - apply rsum_on. intros i Hi. now rewrite H.
  - unfold gram_trace_square. apply rsum_on. intros i Hi.
    apply rsum_on. intros j Hj. cbv zeta.
    assert (E : rsum 32 (fun r => left_entry f r i * left_entry f r j) =
                rsum 32 (fun r => left_entry g r i * left_entry g r j)).
    { apply rsum_on. intros r Hr. unfold left_entry.
      rewrite (H (Nat.lxor r i)), (H (Nat.lxor r j)); try reflexivity;
        apply (CdTowerBasisSign.lxor_lt 5); assumption. }
    now rewrite E.
Qed.

Theorem recursive_bound (x : RTower.cd 5) :
  gram_quartic x <= 88 * (RTower.dot 5 x x * RTower.dot 5 x x).
Proof. rewrite gram_coordinates, dot_coordinates. apply trace_square_le. Qed.

Theorem recursive_unit_maximum :
  (forall x : RTower.cd 5, RTower.dot 5 x x = 1 -> gram_quartic x / 32 - 1 <= 7 / 4) /\
  (exists x : RTower.cd 5, RTower.dot 5 x x = 1 /\ gram_quartic x / 32 - 1 = 7 / 4).
Proof.
  destruct unit_alternativity_maximum as [bound [f [unit attains]]]. split.
  - intros x Hx. rewrite gram_coordinates. apply bound. exact (eq_trans (eq_sym (dot_coordinates x x)) Hx).
  - destruct (coordinates_cover f) as [x Hx].
    destruct (coordinate_observables _ _ Hx) as [length value].
    exists x. split.
    + rewrite dot_coordinates. exact (eq_trans length unit).
    + now rewrite gram_coordinates, value.
Qed.

Theorem recursive_unit_frames (x : RTower.cd 5) (unit : RTower.dot 5 x x = 1) :
  let f := RTower.coord 5 x in
  gram_quartic x / 32 - 1 = 7 / 4 <->
  pure f /\ dot7 (block f 0) (block f 0) = 1 / 4 /\ dot7 (block f 8) (block f 8) = 1 / 4 /\
    dot7 (block f 0) (block f 8) = 0 /\ frame_branches f.
Proof.
  cbv zeta. rewrite gram_coordinates. apply unit_maximizers.
  exact (eq_trans (eq_sym (dot_coordinates x x)) unit).
Qed.
End RecursiveGram.
