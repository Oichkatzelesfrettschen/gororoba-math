(** The signed pivot Pfaffians of the two E8-bar Rees matrices.
    E8ConjugationMap supplies the zero-based tables Cm, Fm and Cp, Fp, the
    transpose product TD, and the reduced leading blocks Bm and Bp.
    The variable assignment xv sends 1 to i and 2 through 10 to s1 through
    s9. In the ring Q(i)[s1,...,s9] it sends those nine indices to the
    indeterminates. ci/compare_rees_matrices.sh binds the tables to the two
    characteristic-zero scripts of gororoba-quantum's e8-pfaffian-schur-identity. *)

From Stdlib Require Import List Ring Lia BinIntDef.
Require Import CdTowerRing E8ConjugationMap.
Import ListNotations.

Definition alternating_data (C : nat -> nat -> SPoly) : bool :=
  allpairs (fun a b => andb (checkEq (C a b) (scaleSP (-1)%Z (C b a))) (checkEq (C a a) [])).

Lemma minus_alternating_data : alternating_data Cm = true.
Proof. vm_compute. reflexivity. Qed.

Lemma plus_alternating_data : alternating_data Cp = true.
Proof. vm_compute. reflexivity. Qed.

Module E8Rees (D : CommutativeRingWithI).
Module M := ConjugationMap D.
Module P := M.SPf.P.
Import P.
Declare Scope rees_scope.
Local Infix "+" := D.add : rees_scope.
Local Infix "-" := D.sub : rees_scope.
Local Infix "*" := D.mul : rees_scope.
Local Notation "- x" := (D.opp x) : rees_scope.
Local Open Scope rees_scope.
Local Abbreviation one := D.one.

(** Paired off-diagonal terms cancel in every characteristic. *)
Lemma alternating_sum n (f : nat -> nat -> D.t) :
  (forall a, a < n -> f a a = D.zero) ->
  (forall a b, a < n -> b < n -> f a b = - f b a) ->
  P.sumk n (fun a => P.sumk n (f a)) = D.zero.
Proof.
  induction n as [|n IH]; intros Hd Hs; [reflexivity|].
  cbn [P.sumk]. rewrite P.sumk_add, IH by (intros; auto with arith).
  rewrite (Hd n) by lia.
  assert (H : P.sumk n (fun a => f a n) = - P.sumk n (f n)).
  { rewrite <- P.sumk_opp. apply P.sumk_ext. intros. apply Hs; lia. }
  rewrite H. ring.
Qed.

Lemma congruence_alternating xv C F : alternating_data C = true ->
  (forall a, M.TD C F xv a a = D.zero) /\
  (forall a b, M.TD C F xv a b = - M.TD C F xv b a).
Proof.
  intros H. unfold alternating_data in H.
  assert (facts : forall j k, j < 15 -> k < 15 ->
      M.evSP xv (C j k) = - M.evSP xv (C k j) /\ M.evSP xv (C j j) = D.zero).
  { intros j k Hj Hk.
    pose proof (allpairs_sound _ H j k Hj Hk) as E.
    apply Bool.andb_true_iff in E as [Sk Di]. split.
    - rewrite (M.checkEq_sound _ _ Sk xv), M.evSP_scale, M.SPf.phiZ_mone. ring.
    - exact (M.checkEq_sound _ _ Di xv). }
  unfold M.TD. split.
  - intros a. apply alternating_sum.
    + intros j Hj. rewrite (proj2 (facts j j Hj Hj)). ring.
    + intros j k Hj Hk. rewrite (proj1 (facts j k Hj Hk)). ring.
  - intros a b. rewrite P.sumk_swap, <- P.sumk_opp.
    apply P.sumk_ext. intros j Hj. rewrite <- P.sumk_opp. apply P.sumk_ext.
    intros k Hk. rewrite (proj1 (facts k j Hk Hj)). ring.
Qed.

Theorem minus_alternating xv :
  (forall a, M.TD Cm Fm xv a a = D.zero) /\
  (forall a b, M.TD Cm Fm xv a b = - M.TD Cm Fm xv b a).
Proof. exact (congruence_alternating xv Cm Fm minus_alternating_data). Qed.

Theorem plus_alternating xv :
  (forall a, M.TD Cp Fp xv a a = D.zero) /\
  (forall a b, M.TD Cp Fp xv a b = - M.TD Cp Fp xv b a).
Proof. exact (congruence_alternating xv Cp Fp plus_alternating_data). Qed.

Lemma pivot_reduced xv C F B E :
  (forall a b, a < 15 -> b < 15 -> wfb (C a b) = true /\ wfb (F a b) = true) ->
  Tcheck C F B E = true -> xv 1 * xv 1 = - one ->
  P.pf (M.TD C F xv) (seq 0 6) = P.pf (fun a b => M.evSP xv (B a b)) (seq 0 6).
Proof.
  intros Hwf Hred Hi. apply P.pf_ext. intros a b Ha Hb.
  apply in_seq in Ha. apply in_seq in Hb.
  assert (Hwa := allpairsN_sound 6 _ Hred a b (proj2 Ha) (proj2 Hb)).
  unfold Tfun in Hwa. apply Bool.andb_true_iff in Hwa as [Hw _].
  rewrite <- (M.ev_TP_red xv C F B E Hwf Hred Hi a b (proj2 Ha) (proj2 Hb)).
  apply M.ev_toP, Hw.
Qed.

Definition signed_factor xv (c : Z) (last : D.t) :=
  M.SPf.phiZ c * xv 1 * (xv 3 - one) * (xv 3 + one) * last.

Theorem minus_leading_pfaffian xv : xv 1 * xv 1 = - one ->
  P.pf (M.TD Cm Fm xv) (seq 0 6) = signed_factor xv (-32)%Z (xv 3 - xv 1).
Proof.
  intros Hi. rewrite (pivot_reduced xv Cm Fm Bm Em M.wf_m Tm_ok Hi).
  vm_compute. ring [Hi].
Qed.

Theorem plus_leading_pfaffian xv : xv 1 * xv 1 = - one ->
  P.pf (M.TD Cp Fp xv) (seq 0 6) = signed_factor xv 32%Z (xv 3 + xv 1).
Proof.
  intros Hi. rewrite (pivot_reduced xv Cp Fp Bp Ep M.wf_p Tp_ok Hi).
  vm_compute. ring [Hi].
Qed.

(** Instance of Matrix.det_eq_pfaffian_sq_fin_six in
    lean/GororobaMath/LinearAlgebra/PfaffianBlock.lean at the leading six
    rows and columns of TD Cm Fm xv and TD Cp Fp xv respectively, over
    Q(i)[s1,...,s9] and its specializations. M.detBD uses first-row
    Laplace expansion and P.pf uses first-row Pfaffian expansion. *)
Theorem minus_pivot_determinant xv : xv 1 * xv 1 = - one ->
  let p := P.pf (M.TD Cm Fm xv) (seq 0 6) in M.detBD Cm Fm xv = p * p.
Proof.
  intros Hi. cbv zeta. rewrite (M.detB_Nm xv Hi), (minus_leading_pfaffian xv Hi).
  vm_compute. ring [Hi].
Qed.

Theorem plus_pivot_determinant xv : xv 1 * xv 1 = - one ->
  let p := P.pf (M.TD Cp Fp xv) (seq 0 6) in M.detBD Cp Fp xv = p * p.
Proof.
  intros Hi. cbv zeta. rewrite (M.detB_Np xv Hi), (plus_leading_pfaffian xv Hi).
  vm_compute. ring [Hi].
Qed.

End E8Rees.

Module GaussianRees := E8Rees GaussianIntegers.
Print Assumptions GaussianRees.minus_alternating.
Print Assumptions GaussianRees.plus_alternating.
Print Assumptions GaussianRees.minus_leading_pfaffian.
Print Assumptions GaussianRees.plus_leading_pfaffian.
Print Assumptions GaussianRees.minus_pivot_determinant.
Print Assumptions GaussianRees.plus_pivot_determinant.
