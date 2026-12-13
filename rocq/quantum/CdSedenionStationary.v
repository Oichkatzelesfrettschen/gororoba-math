(** On the unit sphere, x + t v has the prescribed tangent velocity
    whenever inner x v = 0. The quotient already normalizes the input,
    so differentiating this line tests the restriction to the sphere. *)
From Stdlib Require Import Reals Psatz FunctionalExtensionality.
Require Import CdSedenionGram.
Import SedenionGram.
Open Scope R_scope.

Module SedenionStationary.

Definition line (x v : vector) (t : R) : vector := fun i => x i + t * v i.
Definition change (x v : vector) :=
  let a := leftIm x in let b := rightIm x in
  let u := leftIm v in let w := rightIm v in
  2 * (dot a u * dot b b + dot a a * dot b w -
       dot a b * (dot u b + dot a w)).

Lemma quadratic a b c :
  derivable_pt_lim (fun t => a + t * b + t * t * c) 0 b.
Proof.
  pose proof (derivable_pt_lim_id 0) as H.
  pose proof (fun z => derivable_pt_lim_const z 0) as K.
  pose proof (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_plus _ _ _ _ _ (K a)
      (derivable_pt_lim_mult _ _ _ _ _ H (K b)))
    (derivable_pt_lim_mult _ _ _ _ _
      (derivable_pt_lim_mult _ _ _ _ _ H H) (K c))) as D.
  unfold plus_fct, mult_fct, id, fct_cte in D.
  ring_simplify in D.
  exact D.
Qed.

Lemma dot_line a b u w :
  derivable_pt_lim (fun t => dot (line a u t) (line b w t)) 0
    (dot u b + dot a w).
Proof.
  eapply derivable_pt_lim_ext; [|apply (quadratic (dot a b) _ (dot u w))].
  intro t. cbv [dot total line]. ring.
Qed.

Lemma inner_line x v :
  derivable_pt_lim (fun t => inner (line x v t) (line x v t)) 0
    (2 * inner x v).
Proof.
  eapply derivable_pt_lim_ext; [|apply (quadratic (inner x x) _ (inner v v))].
  intro t. cbv [inner dot total leftIm rightIm line Nat.add]. ring.
Qed.

Lemma dot_sym a b : dot a b = dot b a.
Proof. cbv [dot total]. ring. Qed.

Lemma line_zero x v : line x v 0 = x.
Proof.
  apply functional_extensionality. intro i. unfold line. ring.
Qed.

Lemma transfer f g l :
  derivable_pt_lim f 0 l -> forall k, (forall t, f t = g t) -> l = k -> derivable_pt_lim g 0 k.
Proof. intros D k E <-. eapply derivable_pt_lim_ext; eauto. Qed.

Lemma area_line x v :
  derivable_pt_lim (fun t => area (line x v t)) 0 (change x v).
Proof.
  set (a := leftIm x). set (b := rightIm x).
  set (u := leftIm v). set (w := rightIm v).
  pose proof (dot_line a b u w) as H.
  pose proof (derivable_pt_lim_minus _ _ _ _ _
    (derivable_pt_lim_mult _ _ _ _ _ (dot_line a a u u) (dot_line b b w w))
    (derivable_pt_lim_mult _ _ _ _ _ H H)) as D.
  cbv beta in D.
  rewrite !line_zero, (dot_sym u a), (dot_sym w b) in D.
  apply (transfer _ _ _ D).
  - intro t. unfold minus_fct, mult_fct, area.
    cbn [pow]. rewrite Rmult_1_r. reflexivity.
  - unfold change. fold a b u w. ring.
Qed.

Definition moment x := traceSquare x / inner x x ^ 2.
Definition stationary x :=
  forall v, inner x v = 0 ->
    derivable_pt_lim (fun t => moment (line x v t)) 0 0.

Lemma tangent_derivative x v (U : inner x x = 1) (T : inner x v = 0) :
  derivable_pt_lim (fun t => moment (line x v t)) 0 (32 * change x v).
Proof.
  pose proof (inner_line x v) as N.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ N N) as S.
  pose proof (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_const 16 0) S)
    (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_const 32 0)
      (area_line x v))) as P.
  assert (H : inner (line x v 0) (line x v 0) * inner (line x v 0) (line x v 0) <> 0).
  { rewrite line_zero, U. lra. }
  pose proof (derivable_pt_lim_div _ _ _ _ _ P S H) as D.
  apply (transfer _ _ _ D).
  - intro t. unfold moment. rewrite trace_identity.
    unfold div_fct, plus_fct, mult_fct, fct_cte. cbn [pow]. rewrite Rmult_1_r. reflexivity.
  - unfold Rsqr, plus_fct, mult_fct, fct_cte.
    cbv beta. rewrite line_zero, U, T. field.
Qed.

Lemma dot_shift a b c t :
  dot a (line b c t) = dot a b + t * dot a c.
Proof. cbv [dot total line]. ring. Qed.

Lemma projected x (U : inner x x = 1) (S : stationary x) v :
  change x v = 4 * area x * inner x v.
Proof.
  set (t := -inner x v).
  assert (T : inner x (line v x t) = 0).
  { replace (inner x (line v x t)) with (inner x v + t * inner x x)
      by (cbv [inner dot total leftIm rightIm line Nat.add]; ring).
    rewrite U. unfold t. ring. }
  pose proof (uniqueness_limite _ _ _ _ (tangent_derivative x _ U T)
    (S _ T)) as H.
  assert (E : change x (line v x t) = change x v + 4 * area x * t).
  { unfold change, area.
    change (leftIm (line v x t)) with (line (leftIm v) (leftIm x) t).
    change (rightIm (line v x t)) with (line (rightIm v) (rightIm x) t).
    rewrite (dot_sym (line (leftIm v) _ _) _), !dot_shift,
      (dot_sym (rightIm x) (leftIm v)), (dot_sym (rightIm x) (leftIm x)).
    ring. }
  rewrite E in H. unfold t in H. lra.
Qed.

(** Rescale each imaginary half separately, then shear the first
    along the second. Projection removes the radial derivative. *)
Definition halves (a b : vector) : vector := fun i =>
  match i with
  | O | 8%nat => 0
  | S j => if Nat.ltb j 7 then a j else b (j - 8)%nat
  end.
Definition zero : vector := fun _ => 0.

Local Ltac coordinates :=
  cbv [change area inner leftIm rightIm dot total halves zero
       Nat.add Nat.ltb Nat.leb Nat.sub]; ring.

Lemma critical_area x (U : inner x x = 1) (S : stationary x) :
  area x = 0 \/ area x = 1 / 4.
Proof.
  set (a := leftIm x). set (b := rightIm x).
  pose proof (projected x U S (halves a zero)) as L.
  pose proof (projected x U S (halves zero b)) as Rr.
  pose proof (projected x U S (halves b zero)) as M.
  assert (EL : 2 * area x = 4 * area x * dot a a).
  { transitivity (change x (halves a zero)).
    - unfold a. coordinates.
    - rewrite L. f_equal. unfold a.
      coordinates. }
  assert (ER : 2 * area x = 4 * area x * dot b b).
  { transitivity (change x (halves zero b)).
    - unfold b. coordinates.
    - rewrite Rr. f_equal. unfold b.
      coordinates. }
  assert (EM : 0 = 4 * area x * dot a b).
  { transitivity (change x (halves b zero)).
    - unfold b. coordinates.
    - rewrite M. f_equal. unfold a, b.
      coordinates. }
  destruct (Req_dec (area x) 0) as [H|H]; [left; exact H|right].
  assert (A : dot a a = 1 / 2) by (apply Rmult_eq_reg_l with (4 * area x); lra).
  assert (B : dot b b = 1 / 2) by (apply Rmult_eq_reg_l with (4 * area x); lra).
  assert (C : dot a b = 0) by (apply Rmult_eq_reg_l with (4 * area x); lra).
  unfold area. fold a b. rewrite A, B, C. field.
Qed.

Definition lower : vector := fun i => if Nat.eqb i 0 then 1 else 0.
Definition upper : vector := fun i =>
  match i with 1%nat | 2%nat | 11%nat | 12%nat => 1 / 2 | _ => 0 end.

Lemma realize x r (U : inner x x = 1) (V : 16 + 32 * area x = r)
    (D : forall v, change x v = inner x v * (4 * area x)) :
  inner x x = 1 /\ stationary x /\ moment x = r.
Proof.
  split; [exact U|]. split.
  - intros v T. pose proof (tangent_derivative x v U T) as H.
    rewrite D, T, Rmult_0_l, Rmult_0_r in H. exact H.
  - unfold moment. rewrite trace_identity, U, <- V. field.
Qed.

(** Instance of CayleyDickson.Sedenion.stationary_values in
    lean/GororobaMath/CayleyDickson/SedenionStationary.lean at the same
    real r. Point fields s,t,a,b correspond to x 0, x 8, leftIm x and
    rightIm x. Both blocks have length seven. Here trace_identity also
    identifies the polynomial numerator with the level-four Gram trace. *)
Theorem stationary_values r :
  (exists x, inner x x = 1 /\ stationary x /\ moment x = r) <->
  r = 16 \/ r = 24.
Proof.
  split.
  - intros [x [U [S <-]]]. unfold moment. rewrite trace_identity, U.
    destruct (critical_area x U S) as [E|E]; rewrite E; [left|right]; field.
  - intros [-> | ->].
    + exists lower. apply realize; try intro v;
        cbv [lower change area inner leftIm rightIm dot total Nat.eqb Nat.add]; ring.
    + exists upper. apply realize; try intro v;
        cbv [upper change area inner leftIm rightIm dot total Nat.add]; field.
Qed.
End SedenionStationary.
