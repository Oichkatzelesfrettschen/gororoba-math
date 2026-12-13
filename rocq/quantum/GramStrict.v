(** Consequences of the compression and approximation estimates.
    The mass bound and the two error estimates remain hypotheses. *)
From Stdlib Require Import Reals Lra.
Open Scope R_scope.

Module StrictTail.

Lemma compression p r c :
  0 <= p -> 0 <= r -> r <= 1 -> c^2 <= p*r^2 ->
  (2-r^3/2)*p <= 4*r^2+c -> p <= 9/2*r^2.
Proof.
  intros hp hr hu hs hd.
  assert (hc : c <= (p+r^2)/2).
  { destruct (Rle_dec c ((p+r^2)/2)); [assumption|].
    pose proof (pow2_ge_0 (p-r^2)). nra. }
  pose proof (pow_incr r 1 3 (conj hr hu)). simpl in *. nra.
Qed.

Lemma small eps : 0 < eps ->
  exists N, forall n, (n >= N)%nat -> 50*(1/4)^n < eps.
Proof.
  intro he.
  destruct (pow_lt_1_zero (1/4) ltac:(rewrite Rabs_pos_eq; lra)
    (eps/50) ltac:(lra)) as [N h].
  exists N. intros n hn. specialize (h n hn). pose proof (Rle_abs ((1/4)^n)). lra.
Qed.

Lemma atom a : 0 <= a -> (forall n, a <= 16*(1/4)^n) -> a = 0.
Proof.
  intros ha h. destruct (Rle_dec a 0); [lra|].
  destruct (small a ltac:(lra)) as [N he].
  specialize (he N (Nat.le_refl N)). specialize (h N). lra.
Qed.

Section Series.
Variables (A J : nat -> R) (p : R).
Hypothesis kernel : forall n, Rabs (p-J n) <= 1/2*(1/8)^n + 48*(1/4)^n.
Hypothesis taylor : forall n, Rabs (J n-A n) <= (1/4)^n.

Theorem truncation n : Rabs (p-A n) <= 50*(1/4)^n.
Proof.
  replace (p-A n) with (p-J n+(J n-A n)) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  specialize (kernel n). specialize (taylor n).
  pose proof (pow_incr (1/8) (1/4) n ltac:(lra)).
  pose proof (Rabs_pos (J n-A n)). lra.
Qed.

Fixpoint increments n :=
  match n with O => 0 | S i => increments i + (A (S i)-A i) end.

Lemma telescope n : increments n = A n-A O.
Proof. induction n; cbn [increments] in *; lra. Qed.

Theorem series : Un_cv increments (p-A O).
Proof.
  intros eps he. destruct (small eps he) as [N h]. exists N.
  intros n hn. unfold Rdist. rewrite telescope.
  replace (A n - A O - (p-A O)) with (A n-p) by ring.
  rewrite Rabs_minus_sym. eapply Rle_lt_trans; [apply truncation|auto].
Qed.

Theorem absolute n : Rabs (A (S n)-A n) <= 63*(1/4)^n.
Proof.
  replace (A (S n)-A n) with (A (S n)-p+(p-A n)) by ring.
  eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_minus_sym.
  pose proof (truncation (S n)) as h. cbn [pow] in h.
  pose proof (truncation n). pose proof (Rabs_pos (p-A n)). lra.
Qed.
Theorem absolute_convergence :
    {l : R | Un_cv (fun n => sum_f_R0 (fun j => Rabs (A (S j)-A j)) n) l}.
Proof.
  apply (Rseries_CV_comp _ (fun n => 63*(1/4)^n)).
  - intro n. split; [apply Rabs_pos|apply absolute].
  - exists 84. intros eps he.
    destruct (small eps he) as [N h]. exists N. intros n hn.
    assert (form : forall j, sum_f_R0 (fun i => 63*(1/4)^i) j = 84 - 21*(1/4)^j).
    { intro j. induction j; cbn [sum_f_R0 pow]; lra. }
    unfold Rdist. rewrite form. specialize (h n hn).
    pose proof (pow_le (1/4) n ltac:(lra)). apply Rabs_def1; lra.
Qed.
End Series.
End StrictTail.
