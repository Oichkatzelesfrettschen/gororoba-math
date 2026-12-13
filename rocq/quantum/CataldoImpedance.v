(** Scalar certificates for the even radial equation.
    The analytic input bounds enter as hypotheses. *)

From Stdlib Require Import Reals.Rbase Reals.Rfunctions Reals.RIneq Lra.

Open Scope R_scope.

Definition newton_majorant (m r : R) :=
  21 / 1000 * m - r + 730 / (139 / 100) * r ^ 2 / 2.

Theorem newton_disk :
  forall m : R, 0 < m <= 223 / 100000 ->
    13 * m ^ 2 / (139 / 100) < 21 / 1000 * m /\
    157 / 100 - 13 * (127 / 100 * m) ^ 2 / (27 / 100 * m) >
      139 / 100 /\
    2 * 13 * (127 / 100 * m) ^ 2 / ((245 / 1000 * m) ^ 2) < 730 /\
    newton_majorant m (m / 40) < 0.
Proof.
  intros m [positive upper].
  assert (square : m ^ 2 <= 223 / 100000 * m) by nra.
  unfold newton_majorant.
  repeat split.
  - nra.
  - apply Rminus_gt. field_simplify; nra.
  - apply Rmult_lt_reg_r with ((245 / 1000 * m) ^ 2).
    + nra.
    + field_simplify; nra.
  - nra.
Qed.

(** The transverse error and the parallel loss share a Picard tail. *)
Theorem subtracted_connection :
  forall tail amplitude scaled_error : R,
    0 <= tail < 1 / 1000000 ->
    1 - 52501 * tail <= amplitude ->
    0 <= scaled_error ->
    scaled_error * amplitude <= 25000000 * tail ->
    94 / 100 < amplitude /\
    scaled_error <= 25000000 * tail / (1 - 52501 * tail).
Proof.
  intros tail amplitude scaled_error bounds margin positive transverse.
  split; [lra|].
  apply Rmult_le_reg_r with (1 - 52501 * tail); [lra|].
  field_simplify; nra.
Qed.

(** For the regular column R and J = xR' - R/2, take
    energy = Re(J conjugate(R)) and inverse = Re(1/f). *)
Theorem exterior_disk :
  forall energy inverse norm_J_squared distance radius : R,
    0 < energy -> 0 <= inverse -> 0 <= norm_J_squared ->
    0 <= distance ->
    distance * (energy + inverse * norm_J_squared) <= 9 * radius / 4 ->
    distance <= 9 * radius / (4 * energy).
Proof.
  intros energy inverse norm_J_squared distance radius pos inv norm dist det.
  apply Rmult_le_reg_r with (4 * energy); [lra|].
  field_simplify; try lra.
  assert (0 <= inverse * norm_J_squared) by nra.
  nra.
Qed.

(** The polynomial test avoids a square root at the vertical edge. *)
Theorem vertical_edge :
  forall u v a : R, 0 <= u -> 0 < a ->
    (u < a <-> (2 * u * v) ^ 2 < 4 * a ^ 2 * (a ^ 2 - (u ^ 2 - v ^ 2))).
Proof.
  intros u v a nonnegative positive.
  assert (factor : 0 < 4 * (a ^ 2 + v ^ 2)) by nra.
  replace (4 * a ^ 2 * (a ^ 2 - (u ^ 2 - v ^ 2))) with
    ((2 * u * v) ^ 2 + (a ^ 2 - u ^ 2) * (4 * (a ^ 2 + v ^ 2))) by ring.
  split.
  - intro inside.
    assert (0 < a ^ 2 - u ^ 2) by nra.
    nra.
  - intro test.
    assert (0 < a ^ 2 - u ^ 2) by nra.
    nra.
Qed.

Print Assumptions newton_disk.
Print Assumptions subtracted_connection.
Print Assumptions exterior_disk.
Print Assumptions vertical_edge.
