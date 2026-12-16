(** Comparison of the two reflected radial formulas on the positive half-line. *)
From Stdlib Require Import Reals Lra.
Open Scope R_scope.
Module RadialComparison.

Definition quaternion x := exp (-4*x) * (1 + 4*x + 8*x^2) / 4.
Definition octonion x :=
  let y := 4*x in
  (exp (-(2*y)) * (3 + 2*y + (2*y)^2/2 + (2*y)^3/6 +
    (2*y)^4/24 + (2*y)^5/120 + (2*y)^6/720) +
    exp (-y) * (2*y + y^3/3 + y^5/60)) / 8.
Definition gain y := 1 + y^3/3 + 5*y^4/12 + 4*y^5/15 + 4*y^6/45.

Lemma lift_sign (f g : R -> R) :
    f 0 = 0 -> (forall y, derivable_pt_lim f y (g y)) ->
    (forall y, 0 <= y -> 0 <= g y) -> forall y, 0 <= y -> 0 <= f y.
Proof.
  intros hz hd hg y hy. destruct (Req_dec y 0) as [->|ne]; [lra|].
  destruct (MVT_cor2 f g 0 y ltac:(lra) (fun t _ => hd t)) as [t [ht it]].
  specialize (hg t ltac:(lra)). nra.
Qed.

Definition r0 y := exp y * (y^5/60 + y^3/3 - y^2 - 2) + y^4/4 + y^3 + 2*y^2 + 2*y + 2.
Definition r1 y := exp y * (y^5/60 + y^4/12 + y^3/3 - 2*y - 2) + y^3 + 3*y^2 + 4*y + 2.
Definition r2 y := exp y * (y^5/60 + y^4/6 + 2*y^3/3 + y^2 - 2*y - 4) + 3*y^2 + 6*y + 4.
Definition r3 y := exp y * (y^5/60 + y^4/4 + 4*y^3/3 + 3*y^2 - 6) + 6*y + 6.
Definition r4 y := exp y * (y^5/60 + y^4/3 + 7*y^3/3 + 7*y^2 + 6*y - 6) + 6.
Definition r5 y := exp y * (y^5/60 + 5*y^4/12 + 11*y^3/3 + 14*y^2 + 20*y).

Lemma change_derivative (f : R -> R) x a b :
  derivable_pt_lim f x a -> a = b -> derivable_pt_lim f x b.
Proof. intros h ->. exact h. Qed.

Ltac differentiate :=
  eapply change_derivative;
  [ repeat first [ apply derivable_pt_lim_exp | apply derivable_pt_lim_id
    | apply derivable_pt_lim_const | apply derivable_pt_lim_pow
    | eapply derivable_pt_lim_minus | eapply derivable_pt_lim_plus
    | eapply derivable_pt_lim_mult ]
  | cbn [INR Nat.pred id fct_cte]; field ].

Theorem remainder : forall y, 0 <= y -> 0 <= r0 y.
Proof.
  apply (lift_sign r0 r1); [unfold r0; rewrite exp_0; field|intro; unfold r0, r1, Rdiv; differentiate|].
  apply (lift_sign r1 r2); [unfold r1; rewrite exp_0; field|intro; unfold r1, r2, Rdiv; differentiate|].
  apply (lift_sign r2 r3); [unfold r2; rewrite exp_0; field|intro; unfold r2, r3, Rdiv; differentiate|].
  apply (lift_sign r3 r4); [unfold r3; rewrite exp_0; field|intro; unfold r3, r4, Rdiv; differentiate|].
  apply (lift_sign r4 r5); [unfold r4; rewrite exp_0; field|intro; unfold r4, r5, Rdiv; differentiate|].
  intros y hy. unfold r5. apply Rmult_le_pos; [left;apply exp_pos|].
  pose proof (pow_le y 3 hy). pose proof (pow_le y 5 hy). nra.
Qed.

Theorem compare x : 0 <= x ->
  quaternion x + exp (-8*x) * gain (4*x) / 8 <= octonion x.
Proof.
  intro hx. pose proof (remainder (4*x) ltac:(lra)) as h.
  assert (he : exp (-4*x) = exp (-8*x) * exp (4*x)).
  { rewrite <- exp_plus. f_equal. ring. }
  assert (e : octonion x - (quaternion x + exp (-8*x) * gain (4*x) / 8) =
      exp (-8*x) * r0 (4*x) / 8).
  { unfold quaternion, octonion, gain, r0.
    replace (- (2 * (4 * x))) with (-8*x) by ring.
    replace (- (4 * x)) with (-4*x) by ring. rewrite he. field. }
  pose proof (Rmult_le_pos _ _ (Rlt_le _ _ (exp_pos (-8*x))) h). lra.
Qed.

Theorem strict_gain x : 0 < x ->
    quaternion x + exp (-8*x) / 8 < octonion x.
Proof.
  intro hx. pose proof (compare x ltac:(lra)) as h.
  assert (hg : 1 < gain (4*x)).
  { unfold gain. pose proof (pow_lt (4*x) 3 ltac:(lra)).
    pose proof (pow_lt (4*x) 4 ltac:(lra)).
    pose proof (pow_lt (4*x) 5 ltac:(lra)).
    pose proof (pow_lt (4*x) 6 ltac:(lra)). lra. }
  pose proof (exp_pos (-8*x)). nra.
Qed.

Theorem at_zero : octonion 0 = quaternion 0 + 1/8.
Proof. unfold octonion, quaternion. rewrite !Rmult_0_r, Ropp_0, exp_0. field. Qed.
End RadialComparison.
