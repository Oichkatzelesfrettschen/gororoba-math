(** Pair insertion and convergence of the sphere correction at every order. *)
From Stdlib Require Import Reals Lra Lia List Permutation.
Import ListNotations.
Open Scope R_scope.

Module PairInsertion.

Fixpoint insert (i a : nat) (w : list nat) :=
  match i, w with
  | S j, b :: v => b :: insert j a v
  | _, _ => a :: w
  end.

Fixpoint words (k : nat) : list (list nat) :=
  match k with
  | O => [[]]
  | S j => flat_map (fun w =>
      map (fun i => j :: insert i j w) (seq 0 (2*j+1))) (words j)
  end.

Fixpoint labels (k : nat) : list nat :=
  match k with O => [] | S j => j :: labels j end.

Lemma move_front i a w : Permutation (insert i a w) (a :: w).
Proof.
  revert i. induction w as [|b v ih]; intros [|i]; simpl; try reflexivity.
  eapply Permutation_trans; [apply perm_skip, ih|apply perm_swap].
Qed.

Theorem doubled k w :
  In w (words k) -> Permutation w (labels k ++ labels k).
Proof.
  revert w. induction k as [|k ih]; intros w hw.
  - simpl in hw. destruct hw as [<-|[]]. reflexivity.
  - cbn [words] in hw. apply in_flat_map in hw.
    destruct hw as [v [hv hw]]. apply in_map_iff in hw.
    destruct hw as [i [<- _]]. cbn [labels app]. apply perm_skip.
    eapply Permutation_trans; [apply move_front|].
    eapply Permutation_trans; [apply perm_skip, ih, hv|apply Permutation_middle].
Qed.

Fixpoint count (k : nat) : nat :=
  match k with O => 1%nat | S j => ((2*j+1)*count j)%nat end.

Theorem word_count k : length (words k) = count k.
Proof.
  induction k as [|k ih]; [reflexivity|].
  cbn [words count]. rewrite <- ih. clear ih.
  induction (words k) as [|w l h]; [simpl; lia|].
  cbn [flat_map]. rewrite length_app, length_map, length_seq, h.
  simpl. lia.
Qed.

Fixpoint correction (k n : nat) : R :=
  match k with
  | O => 1
  | S j => correction j n * / (1 + 2 * INR j / 2^n)
  end.

Lemma constant a : Un_cv (fun _ => a) a.
Proof.
  intros eps he. exists O. intros n _. unfold Rdist.
  rewrite Rminus_diag, Rabs_R0. exact he.
Qed.

Lemma factor_limit k : Un_cv (fun n => / (1 + 2 * INR k / 2^n)) 1.
Proof.
  intros eps he.
  destruct (cv_pow_half (2 * INR k) eps he) as [N h].
  exists N. intros n hn. specialize (h n hn).
  assert (ht : 0 <= 2 * INR k / 2^n).
  { unfold Rdiv. apply Rmult_le_pos; [pose proof (pos_INR k); lra|left; apply Rinv_0_lt_compat, pow_lt; lra]. }
  unfold Rdist in *. rewrite Rminus_0_r, Rabs_pos_eq in h by exact ht.
  set (t := 2 * INR k / 2^n) in *.
  assert (eq : / (1+t) * (1+t) = 1) by (apply Rinv_l; lra).
  apply Rabs_def1; nra.
Qed.

Theorem correction_limit k : Un_cv (correction k) 1.
Proof.
  induction k as [|k ih]; [apply constant|].
  pose proof (CV_mult _ _ _ _ ih (factor_limit k)) as h.
  rewrite Rmult_1_r in h. exact h.
Qed.

Fixpoint total (f : list nat -> R) (l : list (list nat)) :=
  match l with [] => 0 | w :: t => f w + total f t end.

(** The signed walk limit for each doubled word remains an input. *)
Theorem assemble k (term : nat -> list nat -> R) (value : list nat -> R) :
  (forall w, Permutation w (labels k ++ labels k) ->
    Un_cv (fun n => term n w) (value w)) ->
  Un_cv (fun n => correction k n * total (term n) (words k)) (total value (words k)).
Proof.
  intro h.
  assert (hs : forall l, (forall w, In w l -> In w (words k)) ->
    Un_cv (fun n => total (term n) l) (total value l)).
  { induction l as [|w l ih]; intro hl.
    - exact (constant 0).
    - cbn [total]. apply CV_plus.
      + apply h, doubled, hl. now left.
      + apply ih. intros v hv. apply hl. now right. }
  pose proof (CV_mult _ _ _ _ (correction_limit k) (hs (words k) (fun _ p => p))) as hc.
  now rewrite Rmult_1_l in hc.
Qed.

End PairInsertion.
