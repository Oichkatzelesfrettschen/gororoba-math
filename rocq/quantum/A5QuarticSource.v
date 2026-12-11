(** The source interpreter supplies every sign in the left matrix.
    The generator checks the source bytes outside the kernel. *)
From Stdlib Require Import Reals List Qreals QArith ZArith.
From Stdlib.micromega Require Import RMicromega RingMicromega EnvRing.
Require Import A5QuarticTower A5QuarticMaximum A5QuarticFrames A5QuarticOperator CdTowerDomain
  CdTowerBasisSign CdSignPythonSemantics CdSignAstTranslation CdSignSourceCertificate.
Import ListNotations PathionGram PathionFrames RecursiveGram.
Local Open Scope R_scope.

Definition source_entry (fuel : nat) (x : RTower.cd 5) (r j : nat) :=
  let p := Nat.lxor r j in
  match source_run fuel cd_sign_source [32%Z; Z.of_nat p; Z.of_nat j] with
  | Returned z => IZR z * RTower.coord 5 x p
  | _ => 0
  end.

Definition source_quartic fuel x :=
  rsum 32 (fun i => rsum 32 (fun j =>
    let g := rsum 32 (fun r => source_entry fuel x r i * source_entry fuel x r j) in g * g)).

Section Certified.
Variable fuel : nat.
Hypothesis enough : (12 <= fuel)%nat.

Lemma source_entry_correct x r j (Hr : (r < 32)%nat) (Hj : (j < 32)%nat) :
  source_entry fuel x r j = left_entry (RTower.coord 5 x) r j.
Proof.
  unfold source_entry, left_entry.
  pose proof (cd_sign_source_returns_sigma 5 (Nat.lxor r j) j fuel enough
    (lxor_lt 5 r j Hr Hj) Hj) as H.
  change (source_run fuel cd_sign_source [32%Z; Z.of_nat (Nat.lxor r j); Z.of_nat j] =
    Returned (sigma 5 (Nat.lxor r j) j)) in H.
  now rewrite H.
Qed.

Lemma source_coordinates x : source_quartic fuel x = RecursiveGram.gram_quartic x.
Proof.
  rewrite gram_coordinates. unfold source_quartic, gram_trace_square.
  apply rsum_on. intros i Hi. apply rsum_on. intros j Hj. cbv zeta.
  f_equal; apply rsum_on; intros r Hr; now rewrite !source_entry_correct by assumption.
Qed.

Theorem source_maximum_and_frames :
  (forall x, source_quartic fuel x <= 88 * (RTower.dot 5 x x * RTower.dot 5 x x)) /\
  (exists x, RTower.dot 5 x x = 1 /\ source_quartic fuel x / 32 - 1 = 7 / 4) /\
  (forall x, RTower.dot 5 x x = 1 ->
    let f := RTower.coord 5 x in
    source_quartic fuel x / 32 - 1 = 7 / 4 <->
    pure f /\ dot7 (block f 0) (block f 0) = 1 / 4 /\ dot7 (block f 8) (block f 8) = 1 / 4 /\
    dot7 (block f 0) (block f 8) = 0 /\ frame_branches f).
Proof.
  split.
  - intro x. rewrite source_coordinates. apply recursive_bound.
  - split.
    + destruct (proj2 recursive_unit_maximum) as [x [unit value]].
      exists x. now rewrite source_coordinates.
    + intros x unit. rewrite source_coordinates. exact (recursive_unit_frames x unit).
Qed.
End Certified.

Definition second_witness (i : nat) : Q :=
  match i with 1%nat | 10%nat | 18%nat => (1#2)%Q | 25%nat => (-1#2)%Q | _ => 0%Q end.

Theorem source_witnesses fuel (enough : (12 <= fuel)%nat) :
  forall f, f = witness \/ f = second_witness ->
  exists x, (forall i, (i < 32)%nat -> RTower.coord 5 x i = Q2R (f i)) /\
    RTower.dot 5 x x = 1 /\ source_quartic fuel x = 88.
Proof.
  intros f H.
  set (env := fun p => f (Nat.pred (Pos.to_nat p))).
  assert (values : Qeq_bool (qeval env squared_length) 1%Q &&
    Qeq_bool (qeval env PathionGram.gram_quartic) (inject_Z 88) = true).
  { unfold env. destruct H as [-> | ->]. exact witness_values. vm_compute. reflexivity. }
  apply Bool.andb_true_iff in values as [Hn Hf].
  apply Qeq_bool_iff, Qeq_eqR in Hn. apply Qeq_bool_iff, Qeq_eqR in Hf.
  rewrite qeval_real, Q2R_1 in Hn. rewrite qeval_real in Hf.
  destruct (PathionTower.coordinates_cover (fun i => Q2R (f i))) as [x coords].
  exists x. split; [exact coords|].
  destruct (coordinate_observables _ _ coords) as [len value].
  rewrite (source_coordinates fuel enough), gram_coordinates, value, dot_coordinates.
  split.
  - refine (eq_trans len _). rewrite <- eval_length. exact Hn.
  - rewrite <- eval_gram_quartic.
    change (QReval_expr (fun p => Q2R (env p)) PathionGram.gram_quartic = IZR 88).
    rewrite Hf. apply RMicromega.Rinv_1.
Qed.
