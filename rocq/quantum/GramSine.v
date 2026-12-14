(** Uniform Taylor bound for the odd sine polynomial at arbitrary arguments. *)
From Stdlib Require Import Reals Lra Lia Arith.Factorial.
Open Scope R_scope.
Module SineEnvelope.

Definition term n (x : R) := / INR (fact n) * x^n.

Lemma fact_pos n : 0 < INR (fact n).
Proof. apply lt_0_INR. induction n; cbn [fact]; nia. Qed.

Lemma term_deriv n x : derivable_pt_lim (term (S n)) x (term n x).
Proof.
  unfold term. replace (/ INR (fact n) * x^n) with
    (/ INR (fact (S n)) * (INR (S n) * x^n)).
  - apply derivable_pt_lim_scal, derivable_pt_lim_pow.
  - cbn [fact]. rewrite mult_INR. pose proof (fact_pos n).
    assert (0 < INR (S n)) by (apply lt_0_INR; lia).
    field. split; lra.
Qed.

Lemma step f g n :
    f 0 = 0 -> (forall x, derivable_pt_lim f x (g x)) ->
    (forall x, 0 <= x -> Rabs (g x) <= term n x) ->
    forall x, 0 <= x -> Rabs (f x) <= term (S n) x.
Proof.
  intros h0 hd hg x hx.
  assert (hz : term (S n) 0 = 0) by (unfold term; rewrite pow_i by lia; ring).
  destruct (Req_dec x 0) as [->|ne]; [rewrite h0, hz, Rabs_R0; lra|].
  assert (pos : 0 < x) by lra.
  destruct (MVT_cor2 (fun t => term (S n) t - f t) (fun t => term n t - g t)
    0 x pos (fun t _ => derivable_pt_lim_minus _ _ _ _ _ (term_deriv n t) (hd t)))
    as [u [hu iu]].
  destruct (MVT_cor2 (fun t => term (S n) t + f t) (fun t => term n t + g t)
    0 x pos (fun t _ => derivable_pt_lim_plus _ _ _ _ _ (term_deriv n t) (hd t)))
    as [v [hv iv]].
  pose proof (hg u ltac:(lra)) as bu. pose proof (hg v ltac:(lra)) as bv.
  pose proof (Rle_abs (g u)). pose proof (Rle_abs (-g v)). rewrite Rabs_Ropp in *.
  apply Rabs_le. split; nra.
Qed.

Fixpoint odd n x := match n with
  | O => 0
  | S j => odd j x + (-1)^j * term (S (2*j)) x
  end.
Fixpoint even n x := match n with
  | O => 0
  | S j => even j x + (-1)^j * term (2*j) x
  end.

Lemma odd_deriv n x : derivable_pt_lim (odd n) x (even n x).
Proof.
  induction n as [|n ih].
  - apply derivable_pt_lim_const.
  - cbn [odd even]. apply derivable_pt_lim_plus; [exact ih|].
    apply derivable_pt_lim_scal, term_deriv.
Qed.

Lemma even_deriv n x : derivable_pt_lim (even (S n)) x (- odd n x).
Proof.
  induction n as [|n ih].
  - replace (- odd O x) with 0 by (cbn [odd]; ring).
    change (derivable_pt_lim (fun _ => 0 + 1 * (/ INR (fact O) * 1)) x 0).
    apply derivable_pt_lim_const.
  - change (derivable_pt_lim (fun y => even (S n) y + (-1)^(S n)*term (2*S n) y) x
      (- (odd n x + (-1)^n * term (S (2*n)) x))).
    replace (2*S n)%nat with (S (S (2*n))) by lia.
    replace (- (odd n x + (-1)^n * term (S (2*n)) x)) with
      (- odd n x + (-1)^(S n)*term (S (2*n)) x) by (cbn [pow]; ring).
    apply derivable_pt_lim_plus; [exact ih|].
    apply derivable_pt_lim_scal, term_deriv.
Qed.

Lemma odd_zero n : odd n 0 = 0.
Proof. induction n; cbn [odd]; [reflexivity|]. rewrite IHn. unfold term. rewrite pow_i by lia. ring. Qed.

Lemma even_zero n : even (S n) 0 = 1.
Proof.
  induction n as [|n ih].
  - change (0 + 1 * (/ 1 * 1) = 1). field.
  - change (even (S n) 0 + (-1)^S n * term (2*S n) 0 = 1).
    rewrite ih. unfold term. rewrite pow_i by lia. ring.
Qed.

Lemma nonnegative n : forall x, 0 <= x -> Rabs (sin x - odd n x) <= term (2*n) x.
Proof.
  induction n as [|n ih].
  - intros x _. change (Rabs (sin x - 0) <= / 1 * 1).
    rewrite Rminus_0_r, Rinv_1, Rmult_1_l. apply Rabs_le, SIN_bound.
  - replace (2*S n)%nat with (S (S (2*n))) by lia.
    apply (step (fun x => sin x - odd (S n) x) (fun x => cos x - even (S n) x)).
    + rewrite sin_0, odd_zero. ring.
    + intro x. apply derivable_pt_lim_minus; [apply derivable_pt_lim_sin|apply odd_deriv].
    + apply (step (fun x => cos x - even (S n) x) (fun x => -sin x - -odd n x)).
      * rewrite cos_0, even_zero. ring.
      * intro x. apply derivable_pt_lim_minus; [apply derivable_pt_lim_cos|apply even_deriv].
      * intros x hx. replace (-sin x - -odd n x) with (- (sin x - odd n x)) by ring.
        rewrite Rabs_Ropp. exact (ih x hx).
Qed.

Lemma odd_neg n x : odd n (-x) = - odd n x.
Proof.
  induction n as [|n ih]; cbn [odd]; [ring|].
  rewrite ih. unfold term.
  replace (2*n)%nat with (n+n)%nat by lia.
  change (- odd n x + (-1)^n * (/ INR (fact (S (n+n))) * (-x * (-x)^(n+n))) =
    - (odd n x + (-1)^n * (/ INR (fact (S (n+n))) * (x * x^(n+n))))).
  rewrite !pow_add. replace ((-x)^n * (-x)^n) with (x^n * x^n)
    by (rewrite <- !Rpow_mult_distr; f_equal; ring).
  ring.
Qed.

Theorem sine_error n x :
    Rabs (sin x - odd n x) <= Rabs x^(2*n) / INR (fact (2*n)).
Proof.
  pose proof (nonnegative n (Rabs x) (Rabs_pos x)) as h.
  unfold term in h. unfold Rdiv. rewrite Rmult_comm.
  destruct (Rle_dec 0 x) as [hx|hx].
  - rewrite (Rabs_pos_eq x hx) in h |- *. exact h.
  - rewrite (Rabs_left x ltac:(lra)) in h |- *.
    rewrite sin_neg, odd_neg in h.
    replace (-sin x - -odd n x) with (- (sin x - odd n x)) in h by ring.
    now rewrite Rabs_Ropp in h.
Qed.
End SineEnvelope.
