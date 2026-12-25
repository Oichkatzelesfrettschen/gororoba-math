/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LeftMulMatrix
public import GororobaMath.CayleyDickson.NullOperandFactor

/-!
# The nullity of a null operand with nonzero real part

Convention: `Tower K (k + 1)` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower`
over a field `K` with `2 ≠ 0` whose star is the identity, `h = mk 0 1` is the doubling unit,
`y = mk p q` has imaginary halves and `c = α + β h` with `α ≠ 0`. Put `P = L_(c + y)` and
`Q = L_(c' - y)` with `c' = α - β h`. Then `Q = L_(star (c + y))`, whose matrix is the transpose of
the matrix of `P` (`Tower.toMatrix_mulLeft_star`), `P + Q = 2 α • id`, and
`P Q = Q P = (α² + β²) • id - L_y²` (`Tower.add_mul_sub_mul_eq`, `Tower.sub_mul_add_mul_eq`). Two
commuting maps with an
invertible sum split the kernel of their product into their two kernels, so

    2 · dim ker L_(c + y) = dim ker (L_y² - (α² + β²)).

When `α² + β² = -N(y)` this is the count of row A5-797 of gororoba-quantum for `α ≠ 0`. The case
`α = 0`, `c = β h`, is not proved here.

## Main results

* `Tower.finrank_ker_comp_eq_add`: the kernel of `P Q` is the direct sum of the kernels.
* `Tower.finrank_ker_mulLeft_star_eq`: the kernels of `L_(star a)` and `L_a` have the same
  dimension.
* `Tower.two_mul_finrank_ker_mulLeft_add`: the count.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

section Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Two commuting maps whose sum is an invertible multiple of the identity split the kernel of
their product into their two kernels. -/
theorem finrank_ker_comp_eq_add {P Q : V →ₗ[K] V} {r : K} (hr : r ≠ 0)
    (hsum : ∀ x, P x + Q x = r • x) (hcomm : ∀ x, P (Q x) = Q (P x)) :
    finrank K (LinearMap.ker (P ∘ₗ Q)) =
      finrank K (LinearMap.ker P) + finrank K (LinearMap.ker Q) := by
  have hsup : LinearMap.ker (P ∘ₗ Q) = LinearMap.ker P ⊔ LinearMap.ker Q := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply] at hx
      have hP : Q x ∈ LinearMap.ker P := hx
      have hQ : P x ∈ LinearMap.ker Q := by rw [LinearMap.mem_ker, ← hcomm x, hx]
      have hx' : x = r⁻¹ • Q x + r⁻¹ • P x := by
        rw [← smul_add, add_comm, hsum, smul_smul, inv_mul_cancel₀ hr, one_smul]
      rw [hx']
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
    · refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · rw [LinearMap.mem_ker] at hx ⊢
        rw [LinearMap.comp_apply, hcomm, hx, map_zero]
      · rw [LinearMap.mem_ker] at hx ⊢
        rw [LinearMap.comp_apply, hx, map_zero]
  have hinf : LinearMap.ker P ⊓ LinearMap.ker Q = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
    have h := hsum x
    rw [hx.1, hx.2, add_zero] at h
    exact (Submodule.mem_bot K).2 ((smul_eq_zero.1 h.symm).resolve_left hr)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker P) (LinearMap.ker Q)
  rw [hinf, finrank_bot, add_zero, ← hsup] at h
  exact h

end Linear

section Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

theorem finrank_ker_mulLeft_star_eq (a : Tower K k) :
    finrank K (LinearMap.ker (mulLeft K k (star a))) =
      finrank K (LinearMap.ker (mulLeft K k a)) := by
  have hrank : ∀ f : Tower K k →ₗ[K] Tower K k,
      finrank K (LinearMap.range f) = (LinearMap.toMatrix (basis K k) (basis K k) f).rank :=
    fun f => by
      rw [Matrix.rank_eq_finrank_range_toLin _ (basis K k) (basis K k), Matrix.toLin_toMatrix]
  have hr : finrank K (LinearMap.range (mulLeft K k (star a))) =
      finrank K (LinearMap.range (mulLeft K k a)) := by
    rw [hrank, hrank, toMatrix_mulLeft_star, Matrix.rank_transpose]
  have h1 := LinearMap.finrank_range_add_finrank_ker (mulLeft K k (star a))
  have h2 := LinearMap.finrank_range_add_finrank_ker (mulLeft K k a)
  omega

theorem sub_mul_add_mul_eq (p q : Tower K k) (hp : star p = -p) (hq : star q = -q) (α β : K)
    (x : Tower K (k + 1)) :
    (α • 1 - β • mk 0 1 - mk p q) * ((α • 1 + β • mk 0 1 + mk p q) * x) =
      (α * α + β * β) • x - mk p q * (mk p q * x) := by
  have hu : (mk 0 1 : Tower K (k + 1)) * (mk 0 1 * x) = -x :=
    CayleyDickson.unit_mul_unit_mul (A := Tower K k) x
  have hy : (mk 0 1 : Tower K (k + 1)) * (mk p q * x) = -(mk p q * (mk 0 1 * x)) :=
    eq_neg_of_add_eq_zero_left
      (CayleyDickson.unit_mul_mul_add_mul_unit_mul (A := Tower K k) p q hp hq x)
  simp only [add_mul, sub_mul, mul_add, smul_mul_assoc', mul_smul_comm', one_mul, hu, hy]
  module

theorem star_add_smul_unit_add_mk (p q : Tower K k) (hp : star p = -p) (α β : K) :
    star (α • (1 : Tower K (k + 1)) + β • mk 0 1 + mk p q) = α • 1 - β • mk 0 1 - mk p q := by
  have hu : star (mk (0 : Tower K k) 1) = -mk 0 1 := by rw [star_mk, star_zero, neg_mk, neg_zero]
  have hy : star (mk p q) = -mk p q := by rw [star_mk, hp, neg_mk]
  rw [star_add, star_add, star_smul', star_smul', star_one, hu, hy, smul_neg]
  abel

/-- The nullity of `c + y`, `c = α + β h` with `α ≠ 0`, is half the dimension of the kernel of
`L_y² - (α² + β²)`. -/
theorem two_mul_finrank_ker_mulLeft_add (h2 : (2 : K) ≠ 0) (p q : Tower K k) (hp : star p = -p)
    (hq : star q = -q) {α : K} (hα : α ≠ 0) (β : K) :
    2 * finrank K (LinearMap.ker (mulLeft K (k + 1) (α • 1 + β • mk 0 1 + mk p q))) =
      finrank K (LinearMap.ker (mulLeft K (k + 1) (mk p q) ∘ₗ mulLeft K (k + 1) (mk p q) -
        (α * α + β * β) • LinearMap.id)) := by
  have hstar := star_add_smul_unit_add_mk p q hp α β
  have hsum : ∀ x, mulLeft K (k + 1) (α • 1 + β • mk 0 1 + mk p q) x +
      mulLeft K (k + 1) (star (α • 1 + β • mk 0 1 + mk p q)) x = (2 * α) • x := by
    intro x
    have hc : (α • 1 + β • mk 0 1 + mk p q) + (α • 1 - β • mk 0 1 - mk p q) =
        (2 * α) • (1 : Tower K (k + 1)) := by
      rw [two_mul, add_smul]
      abel
    rw [mulLeft_apply, mulLeft_apply, hstar, ← add_mul, hc, smul_mul_assoc', one_mul]
  have hcomm : ∀ x, mulLeft K (k + 1) (α • 1 + β • mk 0 1 + mk p q)
      (mulLeft K (k + 1) (star (α • 1 + β • mk 0 1 + mk p q)) x) =
      mulLeft K (k + 1) (star (α • 1 + β • mk 0 1 + mk p q))
        (mulLeft K (k + 1) (α • 1 + β • mk 0 1 + mk p q) x) := by
    intro x
    rw [mulLeft_apply, mulLeft_apply, mulLeft_apply, mulLeft_apply, hstar,
      add_mul_sub_mul_eq p q hp hq α β x, sub_mul_add_mul_eq p q hp hq α β x]
  have hPQ : mulLeft K (k + 1) (α • 1 + β • mk 0 1 + mk p q) ∘ₗ
      mulLeft K (k + 1) (star (α • 1 + β • mk 0 1 + mk p q)) =
      -(mulLeft K (k + 1) (mk p q) ∘ₗ mulLeft K (k + 1) (mk p q) -
        (α * α + β * β) • LinearMap.id) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, mulLeft_apply, mulLeft_apply, hstar,
      add_mul_sub_mul_eq p q hp hq α β x, LinearMap.neg_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, mulLeft_apply, mulLeft_apply,
      neg_sub]
  have key := finrank_ker_comp_eq_add (mul_ne_zero h2 hα) hsum hcomm
  rw [hPQ, LinearMap.ker_neg, finrank_ker_mulLeft_star_eq] at key
  omega

end Tower

end Tower

end CayleyDickson
