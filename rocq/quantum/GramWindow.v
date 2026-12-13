(** Dyadic compression and the scalar remainder of the sine integral. *)
From Stdlib Require Import Reals Lra Lia.
Open Scope R_scope.

Module DyadicWindow.

(** At radius t^3 the first dyadic block above 1/t^2 has size
    at most 2/t^2. Index zero denotes the block of size two. *)
Lemma scale_exists t : 0 < t -> t <= 1 ->
  exists n, 1 <= 2^(S n)*t^2 <= 2.
Proof.
  intros ht hu.
  destruct (pow_lt_1_zero (1/2) ltac:(rewrite Rabs_pos_eq; lra)
    (t^2) ltac:(nra)) as [N hn].
  specialize (hn N (Nat.le_refl N)).
  rewrite Rabs_pos_eq in hn by (apply pow_le; lra).
  assert (big : 1 <= 2^(S N)*t^2).
  { assert (id : (1/2)^N * 2^N = 1).
    { rewrite <- Rpow_mult_distr. replace (1/2*2) with 1 by field. apply pow1. }
    assert (h : (1/2)^N * 2^N < t^2 * 2^N) by (apply Rmult_lt_compat_r; [apply pow_lt; lra|exact hn]).
    rewrite id in h. change (1 <= (2*2^N)*t^2).
    replace (2*2^N*t^2) with (2*(t^2*2^N)) by ring. lra. }
  clear hn. induction N.
  - exists O. cbn [pow] in *. nra.
  - destruct (Rle_dec 1 (2^(S N)*t^2)) as [h|h]; [exact (IHN h)|].
    exists (S N). split; [exact big|].
    change (2 * 2^(S N)*t^2 <= 2). nra.
Qed.

Lemma scale_bound t m : 0 < t -> 0 < m -> 1 <= m*t^2 <= 2 ->
  8*(17*t^3/16)*sqrt m + 5/(2*m) <= 16*t^2.
Proof.
  intros ht hm [hl hu].
  assert (hs : t * sqrt m <= 3/2).
  { assert (h : (t*sqrt m)^2 <= 2).
    { rewrite Rpow_mult_distr, pow2_sqrt by lra. nra. }
    nra. }
  assert (hd : 5/(2*m) <= 5/2*t^2).
  { apply (Rmult_le_reg_r (2*m)); [nra|]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by nra. nra. }
  pose proof (Rmult_le_compat_l _ _ _ (pow2_ge_0 t) hs). nra.
Qed.

(** W r is closed-window mass at singular radius r.
    The hypothesis includes passage from an open interval of larger radius. *)
Theorem window (W : R -> R)
    (bound : forall n r d, 0 < r -> r < d -> d <= 1/2 ->
      W r <= 8*d*sqrt (2^(S n)) + 5/(2*2^(S n)))
    (prob : forall r, W r <= 1) t :
    0 < t -> t <= 1 -> W (t^3) <= 16*t^2.
Proof.
  intros ht hu. destruct (Rle_dec (1/4) t) as [h|h].
  - specialize (prob (t^3)). nra.
  - destruct (scale_exists t ht hu) as [n hn].
    eapply Rle_trans; [apply (bound n _ (17*t^3/16))|].
    + apply pow_lt. exact ht.
    + pose proof (pow_lt t 3 ht). lra.
    + pose proof (pow_incr t 1 3 (conj (Rlt_le _ _ ht) hu)).
      pose proof (Rmult_le_compat_l _ _ _ (pow2_ge_0 t) hu). nra.
    + apply scale_bound; [exact ht|apply pow_lt; lra|exact hn].
Qed.

Lemma normalized_tail p z r : 2 <= p -> 0 < z -> 0 <= r ->
    2*r <= p -> z*r <= 2 ->
    Rabs ((p/2-r)/p-1/2) <= / Rmax 1 z.
Proof.
  intros hp hz hr hu ht.
  replace ((p/2-r)/p-1/2) with (-(r/p)) by (field; lra).
  rewrite Rabs_Ropp, Rabs_pos_eq by (unfold Rdiv; apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]).
  apply (Rmult_le_reg_r p); [lra|]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r.
  unfold Rmax. destruct Rle_dec.
  - apply (Rmult_le_reg_l z); [lra|].
    rewrite <- Rmult_assoc, Rinv_r by lra. lra.
  - rewrite Rinv_1. lra.
Qed.

End DyadicWindow.
