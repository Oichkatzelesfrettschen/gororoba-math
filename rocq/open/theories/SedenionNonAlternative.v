(** * SedenionNonAlternative: the sedenions are not left alternative.

    Successor of SedenionAlternativityFails.v, whose bytes stay as retained
    records cite them.  That file declares two sign constants, both +1, for
    e_1 * e_10 and e_1 * e_11 and concludes that left alternativity fails
    on the basis pair (e_1, e_10).  Its constants are not the signs of the
    sedenion product, and its existential statement does not mention the
    product.  This file states the corrected facts on the product itself.

    Convention: [sed_mul] of Sedenion.v, the Cayley-Dickson doubling
    (a,b)(c,d) = (ac - conj(d) b, d a + b conj(c)) over the reals, with
    basis units [sed_e i] for i < 16 and basis signs
    [sed_sign i j = cd_sign_fuel 5 16 i j], so that
    e_i * e_j = sed_sign i j * e_(i xor j)
    (CDFusedBilinear.sed_mul_fused_basis_xor on [sed_mul_fused], carried to
    [sed_mul] by CDFusedBilinear.sed_mul_fused_eq).

    Results:
    - [sed_sign_1_10], [sed_sign_1_11]: the two signs are -1 and +1, and
      their product is -1, the value left alternativity requires.
    - [sed_lo_left_alternative], [sed_hi_left_alternative]: for every
      octonion a and every sedenion y, x (x y) = (x x) y with x = (a, 0)
      and with x = (0, a).
    - [sed_basis_unit_left_alternative]: for every basis unit e_i and every
      sedenion y, e_i (e_i y) = (e_i e_i) y: every repeated basis unit
      satisfies the left alternative law.
    - [sed_left_alternator_witness]: for a = e_1 + e_10 and b = e_4,
      (a a) b - a (a b) = 2 e_15.
    - [sedenion_not_left_alternative]: some a, b have (a a) b <> a (a b). *)

From Stdlib Require Import ZArith Arith Reals Lra Lia.
From OpenGororoba Require Import
  Prelude CayleyDicksonAlgebra Sedenion OctonionNorm CDSignBridge
  CDFusedBilinear.
Open Scope R_scope.

(** ** The signs the predecessor declared. *)

Theorem sed_sign_1_10 : sed_sign 1 10 = (-1)%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem sed_sign_1_11 : sed_sign 1 11 = 1%Z.
Proof. vm_compute. reflexivity. Qed.

(** The product of the two signs is -1, so e_1 (e_1 e_10) = -e_10, which
    is (e_1 e_1) e_10. *)
Theorem sed_sign_1_10_1_11 : (sed_sign 1 10 * sed_sign 1 11)%Z = (-1)%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem sed_e1_e10 : sed_mul (sed_e 1) (sed_e 10) = sed_neg (sed_e 11).
Proof.
  vm_compute.
  apply (f_equal2 mkSed); apply (f_equal2 mkOct); apply (f_equal4 mkQuat);
    ring.
Qed.

Theorem sed_e1_e11 : sed_mul (sed_e 1) (sed_e 11) = sed_e 10.
Proof.
  vm_compute.
  apply (f_equal2 mkSed); apply (f_equal2 mkOct); apply (f_equal4 mkQuat);
    ring.
Qed.

(** ** Left alternativity holds when the repeated operand is a basis unit. *)

(** The proof follows the doubling (a, b)(c, d) = (a c - conj d b, d a + b conj c).
    A product with a sedenion (a, 0) or (0, b) is a pair of octonion
    products ([sed_mul_lo_pair], [sed_mul_hi_pair], quadratic identities),
    so left alternativity of those sedenions reduces to four cubic
    identities of the octonions: the two alternative laws and the two
    forms of conj b b = |b|^2. Every basis unit is (e_i, 0) or (0, e_i). *)
Local Ltac oct_coordinates :=
  cbv -[Rplus Rmult Ropp Rminus IZR];
  apply (f_equal2 mkOct); apply (f_equal4 mkQuat); ring.
Local Ltac sed_coordinates :=
  cbv -[Rplus Rmult Ropp Rminus IZR];
  apply (f_equal2 mkSed); apply (f_equal2 mkOct); apply (f_equal4 mkQuat);
  ring.

Lemma sed_mul_lo_pair : forall a c d : CDOct,
  sed_mul (mkSed a oct_zero) (mkSed c d) = mkSed (oct_mul a c) (oct_mul d a).
Proof.
  intros [[a0 a1 a2 a3] [a4 a5 a6 a7]] [[c0 c1 c2 c3] [c4 c5 c6 c7]]
    [[d0 d1 d2 d3] [d4 d5 d6 d7]].
  sed_coordinates.
Qed.

Lemma sed_mul_hi_pair : forall b c d : CDOct,
  sed_mul (mkSed oct_zero b) (mkSed c d) =
    mkSed (oct_neg (oct_mul (oct_conj d) b)) (oct_mul b (oct_conj c)).
Proof.
  intros [[b0 b1 b2 b3] [b4 b5 b6 b7]] [[c0 c1 c2 c3] [c4 c5 c6 c7]]
    [[d0 d1 d2 d3] [d4 d5 d6 d7]].
  sed_coordinates.
Qed.

Local Lemma oct_mul_zero_left : forall a : CDOct, oct_mul oct_zero a = oct_zero.
Proof. intros [[a0 a1 a2 a3] [a4 a5 a6 a7]]. oct_coordinates. Qed.

Local Lemma oct_mul_conj_zero : forall b : CDOct,
  oct_mul b (oct_conj oct_zero) = oct_zero.
Proof. intros [[b0 b1 b2 b3] [b4 b5 b6 b7]]. oct_coordinates. Qed.

Local Lemma oct_left_alternative : forall a c : CDOct,
  oct_mul a (oct_mul a c) = oct_mul (oct_mul a a) c.
Proof.
  intros [[a0 a1 a2 a3] [a4 a5 a6 a7]] [[c0 c1 c2 c3] [c4 c5 c6 c7]].
  oct_coordinates.
Qed.

Local Lemma oct_right_alternative : forall d a : CDOct,
  oct_mul (oct_mul d a) a = oct_mul d (oct_mul a a).
Proof.
  intros [[d0 d1 d2 d3] [d4 d5 d6 d7]] [[a0 a1 a2 a3] [a4 a5 a6 a7]].
  oct_coordinates.
Qed.

Local Lemma oct_conj_mul_conj_mul : forall b c : CDOct,
  oct_neg (oct_mul (oct_conj (oct_mul b (oct_conj c))) b) =
    oct_mul (oct_neg (oct_mul (oct_conj b) b)) c.
Proof.
  intros [[b0 b1 b2 b3] [b4 b5 b6 b7]] [[c0 c1 c2 c3] [c4 c5 c6 c7]].
  oct_coordinates.
Qed.

Local Lemma oct_mul_conj_neg_conj_mul : forall b d : CDOct,
  oct_mul b (oct_conj (oct_neg (oct_mul (oct_conj d) b))) =
    oct_mul d (oct_neg (oct_mul (oct_conj b) b)).
Proof.
  intros [[b0 b1 b2 b3] [b4 b5 b6 b7]] [[d0 d1 d2 d3] [d4 d5 d6 d7]].
  oct_coordinates.
Qed.

Lemma sed_lo_left_alternative : forall (a : CDOct) (y : CDSed),
  sed_mul (mkSed a oct_zero) (sed_mul (mkSed a oct_zero) y) =
    sed_mul (sed_mul (mkSed a oct_zero) (mkSed a oct_zero)) y.
Proof.
  intros a [c d].
  rewrite (sed_mul_lo_pair a c d), (sed_mul_lo_pair a a oct_zero),
    oct_mul_zero_left.
  rewrite !sed_mul_lo_pair.
  now rewrite oct_left_alternative, oct_right_alternative.
Qed.

Lemma sed_hi_left_alternative : forall (b : CDOct) (y : CDSed),
  sed_mul (mkSed oct_zero b) (sed_mul (mkSed oct_zero b) y) =
    sed_mul (sed_mul (mkSed oct_zero b) (mkSed oct_zero b)) y.
Proof.
  intros b [c d].
  rewrite (sed_mul_hi_pair b c d), (sed_mul_hi_pair b oct_zero b),
    oct_mul_conj_zero.
  rewrite sed_mul_hi_pair, sed_mul_lo_pair.
  now rewrite oct_conj_mul_conj_mul, oct_mul_conj_neg_conj_mul.
Qed.

Theorem sed_basis_unit_left_alternative : forall (i : nat) (y : CDSed),
  (i < 16)%nat ->
  sed_mul (sed_e i) (sed_mul (sed_e i) y) =
    sed_mul (sed_mul (sed_e i) (sed_e i)) y.
Proof.
  intros i y Hi.
  do 8 (destruct i as [|i]; [exact (sed_lo_left_alternative _ y)|]).
  do 8 (destruct i as [|i]; [exact (sed_hi_left_alternative _ y)|]).
  lia.
Qed.

(** ** A witness with a two-term first operand. *)

Definition sed_alt_a : CDSed := sed_add (sed_e 1) (sed_e 10).
Definition sed_alt_b : CDSed := sed_e 4.

Local Lemma sed_alt_a_square : sed_mul sed_alt_a sed_alt_a = sed_scale (-2) (sed_e 0).
Proof. sed_coordinates. Qed.

Local Lemma sed_alt_a_b : sed_mul sed_alt_a sed_alt_b = sed_sub (sed_e 5) (sed_e 14).
Proof. sed_coordinates. Qed.

Theorem sed_left_alternator_witness :
  sed_sub (sed_mul (sed_mul sed_alt_a sed_alt_a) sed_alt_b)
          (sed_mul sed_alt_a (sed_mul sed_alt_a sed_alt_b)) =
    sed_scale 2 (sed_e 15).
Proof.
  rewrite sed_alt_a_square, sed_alt_a_b.
  sed_coordinates.
Qed.

Theorem sed_left_alternator_witness_neq :
  sed_mul (sed_mul sed_alt_a sed_alt_a) sed_alt_b <>
    sed_mul sed_alt_a (sed_mul sed_alt_a sed_alt_b).
Proof.
  intro H.
  pose proof sed_left_alternator_witness as Hw.
  rewrite H in Hw.
  assert (Hd := f_equal (fun s => qd (oct_hi (sed_hi s))) Hw).
  vm_compute in Hd.
  lra.
Qed.

(** Instance bridge: the Lean theorem
    lean/GororobaMath/CayleyDickson/Alternative.lean,
    [CayleyDickson.Tower.exists_left_alternative_ne], at R = the reals and
    k = 4 (so m = 0 and [lift 4 0] is the identity), states that some x, y
    in [Tower R 4] have x * x * y <> x * (x * y); its hypothesis 2 <> 0
    holds over the reals.  Its witness x = e 1 + e 10, y = e 4 is
    [sed_alt_a], [sed_alt_b] here, and its associator_witness_left gives
    associator x x y = (2 : Z) . e 15 with associator a b c =
    a * b * c - a * (b * c), the order and value of
    [sed_left_alternator_witness]. *)
Theorem sedenion_not_left_alternative :
  exists a b : CDSed,
    sed_mul (sed_mul a a) b <> sed_mul a (sed_mul a b).
Proof.
  exists sed_alt_a, sed_alt_b.
  exact sed_left_alternator_witness_neq.
Qed.
