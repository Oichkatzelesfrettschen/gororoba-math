/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.NullOperandCount

/-!
# The kernel of `L_x L_x*` has twice the dimension of the kernel of `L_x`

Convention: `Tower K k` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower` over a
field `K` with `2 ≠ 0` whose star is the identity; `L_x` is left multiplication by `x` and
`Y = ker (L_x L_x*)`. By `Tower.star_add_self`, `x* = (2 re x) - x`, so `x* k = (2 re x) k` for
every `k` in `ker L_x`. When `re x ≠ 0` this makes `L_x*` map `Y` onto `ker L_x`: the element
`(2 re x)⁻¹ k` of `Y` goes to `k`. The kernel of `L_x*` on `Y` is all of `ker L_x*`, which lies in
`Y` and has the dimension of `ker L_x` (`Tower.finrank_ker_mulLeft_star_eq`). So

    dim ker (L_x L_x*) = 2 dim ker L_x     (re x ≠ 0),

at every level. For a null sedenion with `re x ≠ 0` in the generic row of the table of row A5-794
of gororoba-quantum the upper bound `4` on the nullity is therefore `dim Y ≤ 8`. That bound is not
proved here, nor is any reduction for `re x = 0`, where the identity can fail: `x = e_1 + e_10` has
nullity `4` and `dim Y = 4`.

## Main results

* `Tower.range_domRestrict_star_eq`: `L_x*` maps `Y` onto `ker L_x` when `re x ≠ 0`.
* `Tower.finrank_ker_mulLeft_comp_star`: `dim Y = 2 dim ker L_x` when `re x ≠ 0`.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

theorem star_mul_eq_smul_sub_mul (x v : Tower K k) :
    star x * v = (2 * re k x) • v - x * v := by
  have h : star x = (2 * re k x) • (1 : Tower K k) - x := eq_sub_of_add_eq (star_add_self k x)
  rw [h, sub_mul, smul_mul_assoc', one_mul]

theorem range_domRestrict_star_eq (h2 : (2 : K) ≠ 0) {x : Tower K k} (hx : re k x ≠ 0) :
    LinearMap.range ((mulLeft K k (star x)).domRestrict
      (LinearMap.ker (mulLeft K k x ∘ₗ mulLeft K k (star x)))) =
      LinearMap.ker (mulLeft K k x) := by
  apply le_antisymm
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    simpa [LinearMap.mem_ker] using hy
  · intro v hv
    rw [LinearMap.mem_ker, mulLeft_apply] at hv
    have hc : 2 * re k x ≠ 0 := mul_ne_zero h2 hx
    have hstar : star x * ((2 * re k x)⁻¹ • v) = v := by
      rw [star_mul_eq_smul_sub_mul, mul_smul_comm', hv, smul_zero, sub_zero, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    refine ⟨⟨(2 * re k x)⁻¹ • v, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.comp_apply, mulLeft_apply, mulLeft_apply, hstar, hv]
    · rw [LinearMap.domRestrict_apply, mulLeft_apply, hstar]

theorem finrank_ker_mulLeft_comp_star (h2 : (2 : K) ≠ 0) {x : Tower K k} (hx : re k x ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K k x ∘ₗ mulLeft K k (star x))) =
      2 * finrank K (LinearMap.ker (mulLeft K k x)) := by
  set Y := LinearMap.ker (mulLeft K k x ∘ₗ mulLeft K k (star x)) with hY
  have hle : LinearMap.ker (mulLeft K k (star x)) ≤ Y := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [LinearMap.comp_apply, hv, map_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker ((mulLeft K k (star x)).domRestrict Y)
  rw [range_domRestrict_star_eq h2 hx, LinearMap.ker_domRestrict,
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle),
    finrank_ker_mulLeft_star_eq] at hrn
  omega

end Tower

end CayleyDickson
