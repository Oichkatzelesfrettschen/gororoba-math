(** Integrate the sine remainder with its triangular weight intact. *)
From Stdlib Require Import Reals Lra Lia Arith.Factorial.
Require Import GramSine GramTaper.
Import SineEnvelope PairedTerms.
Open Scope R_scope.
Module IntegratedSine.

Definition residual n y u := sin (y*u) - odd (S n) (y*u).
Definition weighted n t y u := (1-u/t) * (residual n y u / u).

Lemma slope n y u : derivable_pt_lim (residual n y) u
    ((cos (y*u) - even (S n) (y*u))*y).
Proof.
  apply (derivable_pt_lim_comp (fun v => y*v) (fun x => sin x - odd (S n) x)).
  - pose proof (derivable_pt_lim_scal id y u 1 (derivable_pt_lim_id u)) as hl.
    rewrite Rmult_1_r in hl. exact hl.
  - apply derivable_pt_lim_minus; [apply derivable_pt_lim_sin|apply odd_deriv].
Qed.

Lemma quotient_cont n y : continuity (fun u => residual n y u / u).
Proof.
  intro u. destruct (Req_dec u 0) as [->|ne].
  - pose proof (slope n y 0) as h.
    rewrite Rmult_0_r, cos_0, even_zero, Rminus_diag, Rmult_0_l in h.
    assert (hz : residual n y 0 = 0).
    { unfold residual. rewrite Rmult_0_r, sin_0, odd_zero. ring. }
    intros eps hp. destruct (h eps hp) as [d hd].
    exists d. split; [apply cond_pos|].
    intros x [[_ nx] dx]. change (Rabs (x-0) < d) in dx.
    rewrite Rminus_0_r in dx. specialize (hd x (not_eq_sym nx) dx).
    rewrite Rplus_0_l, hz, !Rminus_0_r in hd.
    change (Rabs (residual n y x / x - residual n y 0 / 0) < eps).
    rewrite hz, Rdiv_0_l, Rminus_0_r. exact hd.
  - apply continuity_pt_div; [|apply derivable_continuous_pt, derivable_pt_id|exact ne].
    apply derivable_continuous_pt. eexists. apply slope.
Qed.

Lemma integrable n t y : 0 < t -> Riemann_integrable (weighted n t y) 0 t.
Proof.
  intro ht. apply continuity_implies_RiemannInt; [lra|].
  intros x _. apply continuity_pt_mult; [|apply quotient_cont].
  apply continuity_pt_minus; [apply derivable_continuous_pt, derivable_pt_const|].
  apply continuity_pt_div; [apply derivable_continuous_pt, derivable_pt_id|apply derivable_continuous_pt, derivable_pt_const|lra].
Qed.

Definition order n := (2 * S n)%nat.
Definition coeff n y := Rabs y ^ order n / INR (fact (order n)).

Lemma envelope n t y u : 0 < u < t ->
  Rabs (weighted n t y u) <= coeff n y * taper t (Nat.pred (order n)) u.
Proof.
  intros [hu ht]. assert (hp : 0 <= 1-u/t).
  { assert (hle : u/t <= 1); [|lra]. apply (Rmult_le_reg_r t); [lra|].
    replace (u/t*t) with u by (field; lra). lra. }
  unfold weighted, taper, residual, coeff, Rdiv.
  unfold Rdiv in hp. rewrite !Rabs_mult, (Rabs_pos_eq _ hp), Rabs_inv, (Rabs_pos_eq u (Rlt_le _ _ hu)).
  rewrite (Rmult_comm (1-u * / t) (u ^ Nat.pred (order n))), <- (Rmult_assoc _ _ (1-u * / t)), (Rmult_comm _ (1-u * / t)).
  apply Rmult_le_compat_l; [exact hp|].
  pose proof (sine_error (S n) (y*u)) as h.
  rewrite Rabs_mult, (Rabs_pos_eq u (Rlt_le _ _ hu)), Rpow_mult_distr in h.
  eapply Rle_trans; [apply Rmult_le_compat_r; [left;apply Rinv_0_lt_compat;exact hu|exact h]|].
  fold (order n).
  replace (u^order n) with (u * u^Nat.pred (order n)) by reflexivity.
  right. field. pose proof (fact_pos (order n)). split; lra.
Qed.

Theorem integrated n t y (ht : 0 < t) :
  Rabs (RiemannInt (integrable n t y ht)) <=
    coeff n y * (t^order n / (INR (order n) * INR (S (order n)))).
Proof.
  set (m := Nat.pred (order n)).
  assert (pt : Riemann_integrable (taper t m) 0 t).
  { apply continuity_implies_RiemannInt; [lra|intros;apply taper_cont]. }
  pose (pz := RiemannInt_P14 0 t 0).
  pose (pm := RiemannInt_P10 (coeff n y) pz pt).
  eapply Rle_trans; [apply (RiemannInt_P17 (integrable n t y ht) (RiemannInt_P16 (integrable n t y ht)) ltac:(lra))|].
  eapply Rle_trans; [apply (RiemannInt_P19 (RiemannInt_P16 (integrable n t y ht)) pm ltac:(lra))|].
  - intros u hu. unfold fct_cte. rewrite Rplus_0_l. apply envelope; exact hu.
  - rewrite (@RiemannInt_P13 _ _ _ _ _ pz pt pm), (RiemannInt_P15 pz),
      (integral_term t m ht pt), Rmult_0_l, Rplus_0_l. right. reflexivity.
Qed.
End IntegratedSine.
