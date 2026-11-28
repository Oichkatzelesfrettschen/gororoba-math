/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SquareZero
public import GororobaMath.CayleyDickson.TowerModule
public import GororobaMath.CayleyDickson.TraceForm
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Square-zero elements in characteristic two

Convention: `Tower F k` is the `k`-fold Cayley-Dickson double of a field `F` with the identity
as star, `Tower.basis F k` its standard basis indexed by `BitVec k`, and `Tower.dot` the trace
form, so `dot k x x` is the norm `N(x)`.

When `2 = 0` the quadratic relation `x * x = (2 re x) • x - N(x) • 1` reads `x * x = -N(x) • 1`,
and `N(x)`, the sum of the squared coordinates (`Tower.dot_eq_sum_repr`), is the square of the sum
of the coordinates, since squaring is additive in characteristic two (`sum_pow_char`). So
`x * x = 0` exactly when the coordinates of `x` sum to `0`: the square-zero elements form the
kernel of a nonzero linear form, a hyperplane of dimension `2^k - 1`.

## Main results

* `Tower.coordSum`: the sum of the coordinates, a linear form taking `1` to `1`.
* `Tower.mul_self_eq_zero_iff_coordSum_eq_zero`: in characteristic two, `x * x = 0` exactly when
  `coordSum k x = 0`.
* `Tower.card_mul_self_eq_zero_of_charTwo`: in characteristic two the square-zero elements number
  `|F|^(2^k - 1)`; over `F_q` with `q` even this is `q^(2^n - 1)` at level `n`, the
  characteristic-two counterpart of gororoba-quantum's findings row A5-662.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {F : Type u} [Field F] [StarRing F] [TrivialStar F]

/-- The sum of the coordinates of an element in the standard basis. -/
noncomputable def coordSum (k : ℕ) : Tower F k →ₗ[F] F :=
  ∑ i, (basis F k).coord i

omit [TrivialStar F] in
theorem coordSum_apply (k : ℕ) (x : Tower F k) :
    coordSum k x = ∑ i, (basis F k).repr x i := by
  simp [coordSum, LinearMap.sum_apply, Module.Basis.coord_apply]

omit [TrivialStar F] in
theorem coordSum_one (k : ℕ) : coordSum k (1 : Tower F k) = 1 := by
  have h1 : (1 : Tower F k) = basis F k 0#k := by simp [basis_apply]
  rw [coordSum_apply, h1, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

omit [TrivialStar F] in
theorem coordSum_surjective (k : ℕ) : Function.Surjective (coordSum (F := F) k) := fun c =>
  ⟨c • (1 : Tower F k), by rw [map_smul, coordSum_one, smul_eq_mul, mul_one]⟩

/-- In characteristic two, `x * x = 0` exactly when the coordinates of `x` sum to `0`:
`x * x = -N(x) • 1` and `N(x) = (coordSum k x)²`. -/
theorem mul_self_eq_zero_iff_coordSum_eq_zero [CharP F 2] {k : ℕ} (x : Tower F k) :
    x * x = 0 ↔ coordSum k x = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hsq : x * x = (-dot k x x) • (1 : Tower F k) := by
    rw [mul_self_eq_smul_sub x, h2, zero_mul, zero_smul, zero_sub, neg_smul]
  have h1 : (1 : Tower F k) ≠ 0 := fun h => by
    have h' := congrArg (re k) h
    rw [re_one, re_zero] at h'
    exact one_ne_zero h'
  have hdot : dot k x x = coordSum k x ^ 2 := by
    rw [dot_eq_sum_repr, coordSum_apply, sum_pow_char]
    simp only [sq]
  rw [hsq, smul_eq_zero, neg_eq_zero, or_iff_left h1, hdot, pow_eq_zero_iff two_ne_zero]

/-- In characteristic two the square-zero elements of `Tower F k` number `|F|^(2^k - 1)`: they
form the kernel of the surjective linear form `coordSum k` on a space of dimension `2^k`. Over
an infinite field both sides read `0` once `k ≥ 1`. -/
theorem card_mul_self_eq_zero_of_charTwo [CharP F 2] (k : ℕ) :
    Nat.card {x : Tower F k // x * x = 0} = Nat.card F ^ (2 ^ k - 1) := by
  have hker : Nat.card {x : Tower F k // x * x = 0} =
      Nat.card (LinearMap.ker (coordSum (F := F) k)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [LinearMap.mem_ker]
      exact mul_self_eq_zero_iff_coordSum_eq_zero x)
  have hrank : Module.finrank F (LinearMap.ker (coordSum (F := F) k)) = 2 ^ k - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (coordSum (F := F) k)
    rw [LinearMap.range_eq_top.mpr (coordSum_surjective k), finrank_top, Module.finrank_self,
      finrank_eq] at h
    omega
  rw [hker,
    Nat.card_congr (Module.finBasis F (LinearMap.ker (coordSum (F := F) k))).equivFun.toEquiv,
    Nat.card_fun, Nat.card_fin, hrank]

end Tower

end CayleyDickson
