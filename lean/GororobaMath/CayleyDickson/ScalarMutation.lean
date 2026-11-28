/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.BasisIsometry
public import GororobaMath.CayleyDickson.Kaplansky
public import Mathlib.Tactic.Module

/-!
# Scalar mutation of the tower: real annihilators fixed, compressions scaled

Convention: `Tower R k` is the tower of `GororobaMath.CayleyDickson.Tower` with the product
`(p, q) (c, d) = (p c - star d q, d p + q star c)` over a commutative ring whose star is the
identity; `Tower.dot k` is the trace form and `Tower.re k` the coordinate of `1`
(`GororobaMath.CayleyDickson.AnnihilatorSymmetry`), and `x` is pure when `re k x = 0`.

The scalar mutation of the product with parameter `t` is
`x *_t y = (x y + y x) / 2 + t (x y - y x) / 2`. `Tower.mutMul t x y` is twice it,
`(1 + t) • (x * y) + (1 - t) • (y * x)`, which needs no division; over a ring in which `2` is
invertible the two have the same zeros. For pure `x` the symmetric part is
`x z + z x = (2 re (x z)) • 1 + (2 re z) • x` (`Tower.mul_add_mul_of_re_eq_zero'`), so
`mutMul t x z = (2 t) • (x z) + (1 - t) • ((2 re (x z)) • 1 + (2 re z) • x)`. Three consequences
follow.

* For pure `x` the mutated kernel is the original kernel with its real coordinate scaled by
  `t`, over every field in which `2` is invertible; `Tower.scaleRe s` multiplies the
  coordinate of `1` by `s`.
* Over an ordered field the kernel vectors of a nonzero element are pure (Lemma 9.4 of Biss,
  Dugger and Isaksen, arXiv:math/0511691), so for `t ≠ 0` the mutation has exactly the zero
  products of the tower.
* On pure vectors the mutated left multiplication by a pure element is `t` times the original
  up to a multiple of `1`, so every compression to a space of pure vectors, a kernel among
  them, scales by `t`.

Conjugation reverses the parameter, mutated left multiplication by a pure element stays skew,
and its Hilbert-Schmidt norm is `4 (2 + (2 ^ k - 2) t ^ 2) dot u u`, the invariant that separates
the mutations with distinct `t ^ 2`.

## Main results

* `Tower.mutMul_eq_zero_iff`: over an ordered field, for `t ≠ 0`, `mutMul t x y = 0 ↔ x * y = 0`.
* `Tower.mutMul_eq_zero_iff_mul_scaleRe_inv`: for pure `x` over a field with `2 ≠ 0` and
  `t ≠ 0`, `mutMul t x z = 0 ↔ x * scaleRe t⁻¹ z = 0`.
* `Tower.dot_mutMul_of_re_eq_zero`: `dot v (mutMul t w z) = 2 t dot v (w z)` for pure `v`,
  `w`, `z`.
* `Tower.star_mutMul`: `star (mutMul t x y) = mutMul (-t) (star x) (star y)`.
* `Tower.dot_mutMul_left_of_re_eq_zero`: for pure `u`,
  `dot (mutMul t u y) z = -dot y (mutMul t u z)`.
* `Tower.sum_dot_mutMul_e_self`: for pure `u`,
  `∑ p, dot (mutMul t u (e p)) (mutMul t u (e p)) = 4 (2 + (2 ^ k - 2) t ^ 2) dot u u`.
* `Tower.sq_eq_sq_of_mutMul_equiv`: over a field of characteristic zero, at `k ≥ 2`, a linear
  automorphism fixing `1` that carries the mutation with parameter `s` to the one with
  parameter `t` forces `s ^ 2 = t ^ 2`; with `Tower.star_mutMul` the mutations are classified
  up to isomorphism by `t ^ 2`.

The record `docs/evidence/a5-scalar-mutation/` of gororoba-quantum checks the same statements at
level 5 on exact instances (`scripts/a5_scalar_mutation.py`).
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

section Ring

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- Twice the scalar mutation `x *_t y = (x y + y x) / 2 + t (x y - y x) / 2` of the product. -/
def mutMul (t : R) (x y : Tower R k) : Tower R k := (1 + t) • (x * y) + (1 - t) • (y * x)

/-- Multiplication of the coordinate of `1` by `s`. -/
def scaleRe (s : R) (y : Tower R k) : Tower R k := y + ((s - 1) * re k y) • (1 : Tower R k)

omit [TrivialStar R] in
theorem mutMul_one (x y : Tower R k) : mutMul 1 x y = (2 : R) • (x * y) := by
  rw [mutMul, sub_self, zero_smul, add_zero, one_add_one_eq_two]

omit [TrivialStar R] in
theorem re_zero' : re k (0 : Tower R k) = 0 := by
  rw [← dot_one_right, dot_zero_left]

/-- The symmetric part of the product with a pure element, the form of
`Tower.mul_add_mul_of_re_eq_zero` of `GororobaMath.CayleyDickson.PureDoublingTransport` with
`re (x * z)` in place of `-dot x z`. -/
theorem mul_add_mul_of_re_eq_zero' {x : Tower R k} (hx : re k x = 0) (z : Tower R k) :
    x * z + z * x = (2 * re k (x * z)) • (1 : Tower R k) + (2 * re k z) • x := by
  have h1 := star_eq_smul_one_sub (x * z)
  rw [star_mul, star_eq_neg_of_re_eq_zero hx, star_eq_smul_one_sub z, mul_neg, sub_mul,
    smul_mul_assoc', one_mul] at h1
  have hz : z * x = (2 * re k (x * z)) • (1 : Tower R k) - x * z + (2 * re k z) • x := by
    rw [← h1]; abel
  rw [hz]; abel

theorem mutMul_of_re_eq_zero {x : Tower R k} (hx : re k x = 0) (t : R) (z : Tower R k) :
    mutMul t x z = (2 * t) • (x * z) + ((1 - t) * (2 * re k (x * z))) • (1 : Tower R k) +
      ((1 - t) * (2 * re k z)) • x := by
  have hz : z * x = (2 * re k (x * z)) • (1 : Tower R k) + (2 * re k z) • x - x * z := by
    rw [← mul_add_mul_of_re_eq_zero' hx z]; abel
  rw [mutMul, hz]
  module

omit [TrivialStar R] in
theorem re_scaleRe (s : R) (y : Tower R k) : re k (scaleRe s y) = s * re k y := by
  rw [scaleRe, re_add, re_smul, re_one]; ring

/-- The mutated product of a pure element with a rescaled vector. -/
theorem mutMul_scaleRe_of_re_eq_zero {x : Tower R k} (hx : re k x = 0) (t : R) (y : Tower R k) :
    mutMul t x (scaleRe t y) =
      (2 * t) • (x * y) + ((1 - t) * (2 * re k (x * y))) • (1 : Tower R k) := by
  have hxy : x * scaleRe t y = x * y + ((t - 1) * re k y) • x := by
    rw [scaleRe, mul_add, mul_smul_comm', mul_one]
  have hre : re k (x * scaleRe t y) = re k (x * y) := by
    rw [hxy, re_add, re_smul, hx, mul_zero, add_zero]
  rw [mutMul_of_re_eq_zero hx, hre, re_scaleRe, hxy]
  module

/-- On pure vectors the mutated left multiplication by a pure element is `2 t` times the
original. -/
theorem dot_mutMul_of_re_eq_zero {v w z : Tower R k} (hv : re k v = 0) (hw : re k w = 0)
    (hz : re k z = 0) (t : R) : dot k v (mutMul t w z) = 2 * t * dot k v (w * z) := by
  rw [mutMul_of_re_eq_zero hw, hz, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right,
    dot_smul_right, dot_one_right, hv]
  ring

/-- Conjugation maps the mutation with parameter `t` onto the mutation with parameter `-t`. -/
theorem star_mutMul (t : R) (x y : Tower R k) :
    star (mutMul t x y) = mutMul (-t) (star x) (star y) := by
  rw [mutMul, mutMul, star_add, star_smul', star_smul', star_mul, star_mul]
  module

/-- Mutated left multiplication by a pure element is skew for the trace form. -/
theorem dot_mutMul_left_of_re_eq_zero {u : Tower R k} (hu : re k u = 0) (t : R) (y z : Tower R k) :
    dot k (mutMul t u y) z = -dot k y (mutMul t u z) := by
  have hre : ∀ w : Tower R k, re k (u * w) = -dot k u w := fun w => by
    rw [← dot_one_right, (dot_mul_adjoint k u w 1).2, one_mul, star_eq_smul_one_sub, dot_sub_right,
      dot_smul_right, dot_one_right, hu, mul_zero, zero_sub]
  have hs := dot_mul_left_of_star_eq_neg (star_eq_neg_of_re_eq_zero hu) y z
  rw [mutMul_of_re_eq_zero hu, mutMul_of_re_eq_zero hu, hre, hre]
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_one_left,
    dot_one_right, hs]
  rw [dot_comm k y u]
  ring

end Ring

section Field

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

omit [TrivialStar K] in
theorem scaleRe_inv_scaleRe {s : K} (hs : s ≠ 0) (y : Tower K k) :
    scaleRe s⁻¹ (scaleRe s y) = y := by
  rw [scaleRe, re_scaleRe, scaleRe, add_assoc, ← add_smul]
  have : (s - 1) * re k y + (s⁻¹ - 1) * (s * re k y) = 0 := by field_simp; ring
  rw [this, zero_smul, add_zero]

omit [TrivialStar K] in
theorem scaleRe_scaleRe_inv {s : K} (hs : s ≠ 0) (y : Tower K k) :
    scaleRe s (scaleRe s⁻¹ y) = y := by
  have := scaleRe_inv_scaleRe (inv_ne_zero hs) y
  rwa [inv_inv] at this

/-- For pure `x`, `x * y = 0` exactly when the mutated product with the rescaled vector
vanishes. -/
theorem mul_eq_zero_iff_mutMul_scaleRe (h2 : (2 : K) ≠ 0) {t : K} (ht : t ≠ 0) {x : Tower K k}
    (hx : re k x = 0) (y : Tower K k) : x * y = 0 ↔ mutMul t x (scaleRe t y) = 0 := by
  rw [mutMul_scaleRe_of_re_eq_zero hx]
  constructor
  · intro h
    rw [h, re_zero', mul_zero, mul_zero, zero_smul, smul_zero, add_zero]
  · intro h
    have hre := congrArg (re k) h
    rw [re_add, re_smul, re_smul, re_one, re_zero'] at hre
    have hr : re k (x * y) = 0 := by
      have h' : 2 * re k (x * y) = 0 := by linear_combination hre
      exact (mul_eq_zero.1 h').resolve_left h2
    rw [hr, mul_zero, mul_zero, zero_smul, add_zero] at h
    exact (smul_eq_zero.1 h).resolve_left (mul_ne_zero h2 ht)

/-- The kernel of the mutated left multiplication by a pure element is the kernel of the
original with its real coordinate multiplied by `t`. -/
theorem mutMul_eq_zero_iff_mul_scaleRe_inv (h2 : (2 : K) ≠ 0) {t : K} (ht : t ≠ 0) {x : Tower K k}
    (hx : re k x = 0) (z : Tower K k) : mutMul t x z = 0 ↔ x * scaleRe t⁻¹ z = 0 := by
  rw [mul_eq_zero_iff_mutMul_scaleRe h2 ht hx, scaleRe_scaleRe_inv ht]

end Field

section HilbertSchmidt

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

omit [TrivialStar K] in
theorem re_e (p : BitVec k) : re k (e K k p) = if p = 0#k then 1 else 0 := by
  rw [← dot_one_right, ← e_zero k, dot_e_e]

omit [TrivialStar K] in
theorem repr_eq_dot_e (u : Tower K k) (p : BitVec k) :
    (basis K k).repr u p = dot k u (e K k p) := by
  rw [dot_eq_sum_repr, Finset.sum_eq_single p]
  · rw [repr_e, ite_eq_left rfl, mul_one]
  · intro q _ hq
    rw [repr_e, ite_eq_right (Ne.symm hq), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The squared norm of the image of one basis unit under mutated left multiplication by a pure
element. -/
theorem dot_mutMul_e_self {u : Tower K k} (hu : re k u = 0) (t : K) (p : BitVec k) :
    dot k (mutMul t u (e K k p)) (mutMul t u (e K k p)) =
      4 * t ^ 2 * dot k u u + 4 * (1 - t ^ 2) * dot k u (e K k p) ^ 2 +
        (if p = 0#k then 4 * (1 - t ^ 2) * dot k u u else 0) := by
  by_cases hp : p = 0#k
  · subst hp
    have h1 : mutMul t u (e K k 0#k) = (2 : K) • u := by
      rw [e_zero, mutMul, mul_one, one_mul]
      module
    rw [h1, ite_eq_left rfl, dot_smul_left, dot_smul_right, e_zero, dot_one_right, hu]
    ring
  · have hre : re k (e K k p) = 0 := by rw [re_e, ite_eq_right hp]
    have hc : re k (u * e K k p) = -dot k u (e K k p) := by
      rw [← dot_one_right, (dot_mul_adjoint k u (e K k p) 1).2, one_mul,
        star_eq_neg_of_re_eq_zero hre, dot_neg_right]
    rw [mutMul_of_re_eq_zero hu, hre, mul_zero, mul_zero, zero_smul, add_zero, ite_eq_right hp, hc]
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_one_right,
      dot_one_left, re_add, re_smul, re_one, dot_mul_e_self, hc]
    ring

/-- The Hilbert-Schmidt norm of mutated left multiplication by a pure element:
`4 (2 + (2 ^ k - 2) t ^ 2) dot u u`, the trace of its Gram operator. -/
theorem sum_dot_mutMul_e_self {u : Tower K k} (hu : re k u = 0) (t : K) :
    ∑ p, dot k (mutMul t u (e K k p)) (mutMul t u (e K k p)) =
      4 * (2 + (2 ^ k - 2) * t ^ 2) * dot k u u := by
  simp_rw [dot_mutMul_e_self hu t]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq' Finset.univ (0#k), ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum]
  have hcard : Fintype.card (BitVec k) = 2 ^ k := by
    rw [← Module.finrank_eq_card_basis (basis K k), finrank_eq]
  have hsum : ∑ p, dot k u (e K k p) ^ 2 = dot k u u := by
    rw [dot_eq_sum_repr u u]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [repr_eq_dot_e, sq]
  rw [hsum, hcard, nsmul_eq_mul]
  push_cast
  ring

/-- Mutated left multiplication as a linear map. -/
def mutLeft (t : K) (x : Tower K k) : Tower K k →ₗ[K] Tower K k where
  toFun := mutMul t x
  map_add' y z := by
    simp only [mutMul, mul_add, add_mul, smul_add]
    abel
  map_smul' r y := by
    simp only [mutMul, mul_smul_comm', smul_mul_assoc', RingHom.id_apply]
    module

omit [TrivialStar K] in
theorem trace_eq_sum_dot (f : Tower K k →ₗ[K] Tower K k) :
    LinearMap.trace K _ f = ∑ p, dot k (f (e K k p)) (e K k p) := by
  rw [LinearMap.trace_eq_matrix_trace K (basis K k), Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_apply, repr_eq_dot_e, dot_comm]

omit [TrivialStar K] in
theorem mutMul_add_left (t : K) (x x' y : Tower K k) :
    mutMul t (x + x') y = mutMul t x y + mutMul t x' y := by
  simp only [mutMul, mul_add, add_mul, smul_add]
  abel

theorem mutMul_smul_one_left (t c : K) (y : Tower K k) :
    mutMul t (c • (1 : Tower K k)) y = (2 * c) • y := by
  rw [mutMul, smul_mul_assoc', one_mul, mul_smul_comm', mul_one]
  module

theorem mutMul_self (t : K) (x : Tower K k) :
    mutMul t x x = (2 : K) • ((2 * re k x) • x - dot k x x • (1 : Tower K k)) := by
  have hsq : x * x = (2 * re k x) • x - dot k x x • (1 : Tower K k) := by
    have h := (mul_star_eq_dot k x).1
    rw [star_eq_smul_one_sub, mul_sub, mul_smul_comm', mul_one] at h
    rw [← h]
    abel
  rw [mutMul, ← add_smul, hsq]
  congr 1
  ring

/-- The trace of mutated left multiplication is `2 ^ (k + 1)` times the real part. -/
theorem trace_mutLeft [CharZero K] (t : K) (x : Tower K k) :
    LinearMap.trace K _ (mutLeft t x) = 2 ^ (k + 1) * re k x := by
  set u := x - re k x • (1 : Tower K k) with hu_def
  have hu : re k u = 0 := by rw [hu_def, re_sub, re_smul, re_one, mul_one, sub_self]
  have hx : x = re k x • (1 : Tower K k) + u := by rw [hu_def]; abel
  have hzero : ∀ p, dot k (mutMul t u (e K k p)) (e K k p) = 0 := fun p => by
    have h := dot_mutMul_left_of_re_eq_zero hu t (e K k p) (e K k p)
    rw [dot_comm k (e K k p)] at h
    have h2 : (2 : K) * dot k (mutMul t u (e K k p)) (e K k p) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [trace_eq_sum_dot]
  have hterm : ∀ p, dot k (mutLeft t x (e K k p)) (e K k p) = 2 * re k x := fun p => by
    change dot k (mutMul t x (e K k p)) (e K k p) = _
    conv_lhs => rw [hx]
    rw [mutMul_add_left, mutMul_smul_one_left, dot_add_left, dot_smul_left, hzero, dot_e_e,
      ite_eq_left rfl]
    ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (BitVec k) = 2 ^ k := by
    rw [← Module.finrank_eq_card_basis (basis K k), finrank_eq]
  rw [hcard]
  push_cast
  ring

/-- The trace of the square of mutated left multiplication by a pure element. -/
theorem trace_mutLeft_comp_self {u : Tower K k} (hu : re k u = 0) (t : K) :
    LinearMap.trace K _ (mutLeft t u ∘ₗ mutLeft t u) =
      -(4 * (2 + (2 ^ k - 2) * t ^ 2) * dot k u u) := by
  rw [trace_eq_sum_dot, ← sum_dot_mutMul_e_self hu t, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact dot_mutMul_left_of_re_eq_zero hu t _ _

/-- Mutations with `s ^ 2 ≠ t ^ 2` are not isomorphic: a linear automorphism that fixes `1` and
carries the mutation with parameter `s` to the one with parameter `t` forces `s ^ 2 = t ^ 2`, at
every level `k ≥ 2` over every field of characteristic zero. It preserves the real part (the trace
of mutated left multiplication), hence the trace form (the square relation), and conjugates
mutated left multiplications, whose squares have trace `-4 (2 + (2 ^ k - 2) t ^ 2) dot u u`. -/
theorem sq_eq_sq_of_mutMul_equiv [CharZero K] (hk : 2 ≤ k) {s t : K}
    (φ : Tower K k ≃ₗ[K] Tower K k) (h1 : φ 1 = 1)
    (hφ : ∀ x y, φ (mutMul s x y) = mutMul t (φ x) (φ y)) : s ^ 2 = t ^ 2 := by
  have hconj : ∀ x, mutLeft t (φ x) = φ.conj (mutLeft s x) := fun x => by
    ext y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change mutMul t (φ x) y = φ (mutMul s x (φ.symm y))
    rw [hφ, LinearEquiv.apply_symm_apply]
  have h2k : (2 : K) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hre : ∀ x, re k (φ x) = re k x := fun x => by
    have h := trace_mutLeft t (φ x)
    rw [hconj, LinearMap.trace_conj', trace_mutLeft] at h
    exact (mul_left_cancel₀ h2k h).symm
  have hdot : ∀ x, dot k (φ x) (φ x) = dot k x x := fun x => by
    have h := hφ x x
    rw [mutMul_self, mutMul_self, map_smul, map_sub, map_smul, map_smul, h1, hre] at h
    have h' := congrArg (re k) h
    simp only [re_smul, re_sub, re_one, mul_one] at h'
    have h'' : (2 : K) * (dot k (φ x) (φ x) - dot k x x) = 0 := by linear_combination h'
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h'').resolve_left two_ne_zero))
  have hcard : 1 < Fintype.card (BitVec k) := by
    rw [← Module.finrank_eq_card_basis (basis K k), finrank_eq]
    exact Nat.one_lt_two_pow (by omega)
  obtain ⟨p, hp⟩ := Fintype.exists_ne_of_one_lt_card hcard (0#k)
  set u := e K k p
  have hu : re k u = 0 := by rw [re_e, ite_eq_right hp]
  have hu1 : dot k u u = 1 := by rw [dot_e_e, ite_eq_left rfl]
  have hφu : re k (φ u) = 0 := by rw [hre, hu]
  have hsq := trace_mutLeft_comp_self hφu t
  rw [hconj, ← LinearEquiv.conj_comp, LinearMap.trace_conj', trace_mutLeft_comp_self hu, hdot,
    hu1] at hsq
  have hc : (2 : K) ^ k - 2 ≠ 0 := by
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hcast : (2 : K) ^ k - 2 = ((2 ^ k - 2 : ℕ) : K) := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, Nat.cast_ne_zero]
    omega
  have h' : ((2 : K) ^ k - 2) * (s ^ 2 - t ^ 2) = 0 := by linear_combination -hsq / 4
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hc))

end HilbertSchmidt

section Ordered

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] [PartialOrder K] [IsOrderedAddMonoid K]
  {k : ℕ}

/-- For `t ≠ 0` the mutation has exactly the zero products of the tower, over an ordered
field. -/
theorem mutMul_eq_zero_iff (hsq : ∀ x : K, 0 ≤ x * x) (h2 : (2 : K) ≠ 0) {t : K} (ht : t ≠ 0)
    (x y : Tower K k) : mutMul t x y = 0 ↔ x * y = 0 := by
  constructor
  · intro h
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul]
    by_cases hy0 : y = 0
    · rw [hy0, mul_zero]
    have hdy : dot k (mutMul t x y) y = 2 * (dot k y y * re k x) := by
      rw [mutMul, dot_add_left, dot_smul_left, dot_smul_left, dot_mul_self_right,
        dot_mul_self_left]
      ring
    have hdx : dot k (mutMul t x y) x = 2 * (dot k x x * re k y) := by
      rw [mutMul, dot_add_left, dot_smul_left, dot_smul_left, dot_mul_self_left,
        dot_mul_self_right]
      ring
    rw [h, dot_zero_left] at hdy hdx
    have hrx : re k x = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hdy.symm).resolve_left h2)).resolve_left
      (dot_self_ne_zero hsq hy0)
    have hry : re k y = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hdx.symm).resolve_left h2)).resolve_left
      (dot_self_ne_zero hsq hx0)
    have key := mutMul_of_re_eq_zero hrx t y
    rw [hry, mul_zero, mul_zero, zero_smul, add_zero, h] at key
    have hre := congrArg (re k) key
    rw [re_add, re_smul, re_smul, re_one, re_zero'] at hre
    have hr : re k (x * y) = 0 := by
      have h' : 2 * re k (x * y) = 0 := by linear_combination -hre
      exact (mul_eq_zero.1 h').resolve_left h2
    rw [hr, mul_zero, mul_zero, zero_smul, add_zero] at key
    exact (smul_eq_zero.1 key.symm).resolve_left (mul_ne_zero h2 ht)
  · intro h
    rw [mutMul, h, mul_eq_zero_rev hsq h, smul_zero, smul_zero, add_zero]

end Ordered

/-- The real instance at level 5: the mutation of the pathions with `t ≠ 0` has their zero
products. -/
example {t : ℝ} (ht : t ≠ 0) (x y : Pathion ℝ) : mutMul t x y = 0 ↔ x * y = 0 :=
  mutMul_eq_zero_iff (fun a => mul_self_nonneg a) two_ne_zero ht x y

end Tower

end CayleyDickson
