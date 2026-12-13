(** The taper integral and the even moments of paired sine terms.
    The functional E acts on polynomials in the singular value.
    Linearity and its even moments are inputs. *)
From Stdlib Require Import Reals Lra Lia Arith.Factorial.
Open Scope R_scope.
Module PairedTerms.

Definition taper (t : R) (m : nat) (u : R) := (1-u/t)*u^m.
Definition primitiveTerm (t : R) (m : nat) (u : R) :=
  / INR (S m) * u^(S m) - / (t * INR (S (S m))) * u^(S (S m)).

Lemma pow_succ (x:R) n : x^(S n) = x * x^n. Proof. reflexivity. Qed.

Lemma primitive_deriv t m u : 0 < t ->
  derivable_pt_lim (primitiveTerm t m) u (taper t m u).
Proof.
  intro ht.
  pose proof (derivable_pt_lim_minus _ _ _ _ _
    (derivable_pt_lim_scal _ (/ INR (S m)) _ _ (derivable_pt_lim_pow u (S m)))
    (derivable_pt_lim_scal _ (/ (t*INR (S (S m)))) _ _ (derivable_pt_lim_pow u (S (S m))))) as H.
  assert (h1 : 0 < INR (S m)) by (apply lt_0_INR; lia).
  assert (h2 : 0 < INR (S (S m))) by (apply lt_0_INR; lia).
  unfold taper. replace ((1-u/t)*u^m) with
    (/ INR (S m) * (INR (S m)*u^m) -
     / (t*INR (S (S m))) * (INR (S (S m))*u^(S m))).
  - exact H.
  - rewrite pow_succ. field. repeat split; lra.
Qed.

Lemma taper_cont t m : continuity (taper t m).
Proof.
  intro x. unfold taper, Rdiv. apply derivable_continuous_pt.
  repeat first [apply derivable_pt_mult | apply derivable_pt_minus |
    apply derivable_pt_const | apply derivable_pt_id | apply derivable_pt_pow].
Qed.

Theorem integral_term t m (ht : 0 < t) (pr : Riemann_integrable (taper t m) 0 t) :
  RiemannInt pr = t^(S m) / (INR (S m)*INR (S (S m))).
Proof.
  assert (H : 0 <= t) by lra.
  assert (hc : forall x, 0 <= x <= t -> continuity_pt (taper t m) x)
    by (intros;apply taper_cont).
  assert (ha : antiderivative (taper t m) (primitiveTerm t m) 0 t).
  { split; [|exact H]. intros x _.
    exists (exist _ _ (primitive_deriv t m x ht)). reflexivity. }
  destruct (antiderivative_Ucte _ _ _ _ _ (RiemannInt_P29 H hc) ha) as [c he].
  rewrite (RiemannInt_P20 H (FTC_P1 H hc) pr), (he t ltac:(lra)), (he 0 ltac:(lra)).
  unfold primitiveTerm.
  assert (h1 : 0 < INR (S m)) by (apply lt_0_INR;lia).
  rewrite S_INR with (n := S m).
  rewrite (pow_succ t (S m)), (pow_succ 0 (S m)), (pow_succ 0 m).
  field. repeat split; lra.
Qed.

Lemma paired_sum (f : nat -> R) j :
  sum_f_R0 f (S (2*j)) = sum_f_R0 (fun i => f (2*i)%nat + f (S (2*i))) j.
Proof.
  induction j.
  - reflexivity.
  - replace (S (2*S j)) with (S (S (S (2*j)))) by lia.
    rewrite (tech5 f (S (S (2*j)))), (tech5 f (S (2*j))), IHj.
    rewrite (tech5 _ j). replace (2*S j)%nat with (S (S (2*j))) by lia. ring.
Qed.

Definition factor (j i : nat) :=
  2 * C (S (2*j)) (2*i) * 2^(S (2*j) - 2*i).

Lemma paired_binomial j s :
  (2+s)^(S (2*j)) + (2-s)^(S (2*j)) =
  sum_f_R0 (fun i => factor j i * (s*s)^i) j.
Proof.
  replace (2+s) with (s+2) by ring. replace (2-s) with (-s+2) by ring.
  rewrite (binomial s), (binomial (-s)), <- plus_sum, paired_sum.
  apply sum_eq. intros i _.
  rewrite (pow_succ s), (pow_succ (-s)), !pow_sqr.
  replace (-s * -s) with (s*s) by ring. unfold factor. ring.
Qed.

Inductive polynomial : (R -> R) -> Prop :=
| monomial : forall i, polynomial (fun s => (s*s)^i)
| add : forall f g, polynomial f -> polynomial g -> polynomial (fun s => f s + g s)
| scale : forall c f, polynomial f -> polynomial (fun s => c * f s)
| congr : forall f g, (forall x, f x = g x) -> polynomial g -> polynomial f.

Lemma poly_sum (F : nat -> R -> R) j :
  (forall i, polynomial (F i)) -> polynomial (fun s => sum_f_R0 (fun i => F i s) j).
Proof. intro h. induction j; [apply h|]. cbn [sum_f_R0]. apply add;auto. Qed.

Section Readout.
Variable E : (R -> R) -> R.
Variable moment : nat -> R.
Hypothesis linear_add : forall f g, polynomial f -> polynomial g ->
  E (fun x => f x + g x) = E f + E g.
Hypothesis linear_mul : forall c f, polynomial f -> E (fun x => c * f x) = c * E f.
Hypothesis ext : forall f g, (forall x, f x = g x) -> E f = E g.
Hypothesis moments : forall i, E (fun s => (s*s)^i) = moment i.

Lemma mean_sum (F : nat -> R -> R) j :
  (forall i, polynomial (F i)) ->
  E (fun s => sum_f_R0 (fun i => F i s) j) = sum_f_R0 (fun i => E (F i)) j.
Proof.
  intro h. induction j; [reflexivity|].
  cbn [sum_f_R0]. rewrite linear_add, IHj; [reflexivity|apply poly_sum|];auto.
Qed.

Lemma mean_pair j :
  E (fun s => (2+s)^(S (2*j)) + (2-s)^(S (2*j))) =
  sum_f_R0 (fun i => factor j i * moment i) j.
Proof.
  transitivity (E (fun s => sum_f_R0 (fun i => factor j i * (s*s)^i) j)).
  - apply ext. intro s. apply paired_binomial.
  - rewrite (mean_sum (fun i s => factor j i * (s*s)^i)).
    + apply sum_eq. intros i _. rewrite linear_mul, moments; [reflexivity|apply monomial].
    + intro i. apply scale, monomial.
Qed.

(** The paired taper coefficient matches coefficient in gororoba-quantum
    docs/evidence/cd-gram-tail/gram_tail_bounds.py. The Lean partner is
    GramLimit.tapered_eq in lean/GororobaMath/CayleyDickson/GramApproximation.lean. *)
Definition coeff (t : R) (j : nat) :=
  (-1)^j * t^S (2*j) /
    (INR (fact (S (2*j))) * INR (S (2*j)) * INR (S (S (2*j)))) *
  sum_f_R0 (fun i => factor j i * moment i) j.

Variable t : R.
Hypothesis ht : 0 < t.

Definition weight j := RiemannInt (FTC_P1 (Rlt_le _ _ ht)
  (fun x _ => taper_cont t (2*j) x) (Rlt_le _ _ ht) (Rle_refl _)).

Definition integrated (j : nat) (s : R) :=
  ((-1)^j * weight j / INR (fact (S (2*j)))) *
  ((2+s)^S (2*j) + (2-s)^S (2*j)).

Lemma poly_pair j : polynomial (fun s => (2+s)^S (2*j) + (2-s)^S (2*j)).
Proof.
  eapply congr with (g := fun s => sum_f_R0 (fun i => factor j i * (s*s)^i) j).
  - exact (paired_binomial j).
  - apply (poly_sum (fun i s => factor j i * (s*s)^i)). intro. apply scale, monomial.
Qed.

Theorem evaluate (j : nat) :
  E (fun s => sum_f_R0 (fun i => integrated i s) j) = sum_f_R0 (coeff t) j.
Proof.
  rewrite (mean_sum integrated) by (intro; apply scale, poly_pair). apply sum_eq. intros i _.
  unfold integrated, weight, coeff. rewrite linear_mul by apply poly_pair.
  rewrite mean_pair, integral_term by exact ht.
  unfold Rdiv. rewrite !Rinv_mult. ring.
Qed.
End Readout.
Theorem point_mass (t s : R) (ht : 0 < t) (j : nat) :
  sum_f_R0 (fun i => integrated t ht i s) j =
  sum_f_R0 (coeff (fun i => (s*s)^i) t) j.
Proof.
  apply (evaluate (fun f => f s) (fun i => (s*s)^i)); intros; auto.
Qed.

End PairedTerms.
