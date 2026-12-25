/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.NullOperandCount

/-!
# The nullity of a null operand with zero real part

Convention: `Tower K (k + 1)` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower`
over a field `K` with `2 ≠ 0`, a square root `ι` of `-1` and the identity as its star, with
`mk a b * mk c d = mk (a c - d* b) (d a + b c*)` (`Tower.mk_mul_mk`),
`h = mk 0 1` is the doubling unit and `y = mk p q` has imaginary halves. For `β ≠ 0` put
`P = L_(β h + y) = β E + L` with `E = L_h` and `L = L_y`. Then `E² = -1` and `E L = -L E`, so
`P x = 0` gives `L (L x) = β² x` (`Tower.sq_eq_of_mem_ker`). The map `S = ι E` is an involution that
anticommutes with `L` and commutes with
`L²`, so it splits `W = ker (L² - β²)` into its parts `W₊` and `W₋` where `S = 1` and `S = -1`.
The map `x ↦ (x - S x) / 2` sends `ker P` injectively into `W₋`, and `v ↦ v + (β ι)⁻¹ L v` sends
`W₋` injectively into `ker P`; with `-ι` in place of `ι` the same holds for `W₊`. So

    2 · dim ker L_(β h + y) = dim ker (L_y² - β²),

the case `α = 0` of `Tower.two_mul_finrank_ker_mulLeft_add`, over every field that holds a square
root of `-1`. A field without one, such as `ℚ` or `ZMod 3`, is not covered here.

## Main results

* `Tower.finrank_ker_eq_finrank_inf`: `dim ker P = dim (W ⊓ ker (ι E + 1))` for abstract `E`, `L`.
* `Tower.finrank_eq_add_of_involution`: `dim W = dim W₊ + dim W₋`.
* `Tower.two_mul_finrank_ker_mulLeft_smul_unit_add`: the count.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

section Eigen

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem mem_ker_sq_sub {L : V →ₗ[K] V} {c : K} {x : V} :
    x ∈ LinearMap.ker (L ∘ₗ L - c • LinearMap.id) ↔ L (L x) = c • x := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

theorem mem_ker_smul_add_id {E : V →ₗ[K] V} {ι : K} {x : V} :
    x ∈ LinearMap.ker (ι • E + LinearMap.id) ↔ ι • E x + x = 0 := by
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]

variable {E L : V →ₗ[K] V} (hE : ∀ x, E (E x) = -x) (hEL : ∀ x, E (L x) = -L (E x))
include hE hEL

omit hE in
theorem ker_sq_comm (x : V) : E (L (L x)) = L (L (E x)) := by
  rw [hEL, hEL, map_neg, neg_neg]

theorem sq_eq_of_mem_ker {β : K} {x : V} (hx : β • E x + L x = 0) : L (L x) = (β * β) • x := by
  have hL : L x = -(β • E x) := eq_neg_of_add_eq_zero_right hx
  have hLE : L (E x) = -E (L x) := by rw [hEL x, neg_neg]
  rw [hL, map_neg, map_smul, hLE, hL, map_neg, map_smul, hE]
  module

theorem finrank_ker_eq_finrank_inf [FiniteDimensional K V] {ι β : K} (hι : ι * ι = -1)
    (h2 : (2 : K) ≠ 0) (hβ : β ≠ 0) :
    finrank K (LinearMap.ker (β • E + L)) =
      finrank K (↥(LinearMap.ker (L ∘ₗ L - (β * β) • LinearMap.id) ⊓
        LinearMap.ker (ι • E + LinearMap.id))) := by
  have hι0 : ι ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hι
    exact one_ne_zero (neg_eq_zero.1 hι.symm)
  have hP : ∀ x, x ∈ LinearMap.ker (β • E + L) ↔ β • E x + L x = 0 := fun x => by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply]
  set f : V →ₗ[K] V := (2 : K)⁻¹ • (LinearMap.id - ι • E) with hf
  set g : V →ₗ[K] V := LinearMap.id + (β * ι)⁻¹ • L with hg
  have hfx : ∀ x, f x = (2 : K)⁻¹ • (x - ι • E x) := fun x => rfl
  have hgx : ∀ x, g x = x + (β * ι)⁻¹ • L x := fun x => rfl
  have hfmaps : ∀ x ∈ LinearMap.ker (β • E + L), f x ∈
      LinearMap.ker (L ∘ₗ L - (β * β) • LinearMap.id) ⊓ LinearMap.ker (ι • E + LinearMap.id) := by
    intro x hx
    rw [hP] at hx
    have hW := sq_eq_of_mem_ker hE hEL hx
    refine Submodule.mem_inf.2 ⟨mem_ker_sq_sub.2 ?_, mem_ker_smul_add_id.2 ?_⟩
    · rw [hfx, map_smul, map_smul, map_sub, map_sub, map_smul, map_smul, hW, ← ker_sq_comm hEL,
        hW, map_smul]
      module
    · rw [hfx, map_smul, map_sub, map_smul, hE]
      linear_combination (norm := module) hι • ((2 : K)⁻¹ • x)
  have hgmaps : ∀ v ∈ LinearMap.ker (L ∘ₗ L - (β * β) • LinearMap.id) ⊓
      LinearMap.ker (ι • E + LinearMap.id), g v ∈ LinearMap.ker (β • E + L) := by
    intro v hv
    obtain ⟨hW, hS⟩ := Submodule.mem_inf.1 hv
    rw [mem_ker_sq_sub] at hW
    rw [mem_ker_smul_add_id] at hS
    have hEv : E v = ι • v := by
      have h := congrArg (ι • ·) hS
      simp only [smul_add, smul_smul, hι, neg_one_smul, smul_zero] at h
      linear_combination (norm := module) (-1 : K) • h
    have hιinv : ι⁻¹ = -ι := inv_eq_of_mul_eq_one_right (by rw [mul_neg, hι, neg_neg])
    have hc1 : β * (β * ι)⁻¹ * ι = 1 := by field_simp
    have hc2 : β * ι + (β * ι)⁻¹ * (β * β) = 0 := by
      rw [mul_inv, hιinv]
      field_simp
      ring
    rw [hP, hgx, map_add, map_add, map_smul, map_smul, hEL v, hEv, map_smul, hW]
    linear_combination (norm := module) hc2 • v - hc1 • L v
  have hFinj : Function.Injective (f.restrict hfmaps) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h0
    have hx0 : f x = 0 := congrArg Subtype.val h0
    rw [hP] at hx
    rw [hfx, smul_eq_zero] at hx0
    have h1 : x = ι • E x := sub_eq_zero.1 (hx0.resolve_left (inv_ne_zero h2))
    have eEx : E x = -(ι • x) := by
      have h := congrArg E h1
      rw [map_smul, hE] at h
      rw [h, smul_neg]
    have hL : L x = -(β • E x) := eq_neg_of_add_eq_zero_right hx
    have eLx : L x = (β * ι) • x := by
      rw [hL, eEx]
      module
    have eELx : E (L x) = β • x := by
      rw [eLx, map_smul, eEx]
      linear_combination (norm := module) hι • ((-β) • x)
    have eLEx : L (E x) = β • x := by
      rw [eEx, map_neg, map_smul, eLx]
      linear_combination (norm := module) hι • ((-β) • x)
    have h5 := hEL x
    rw [eELx, eLEx] at h5
    have h6 : (2 * β) • x = 0 := by linear_combination (norm := module) h5
    exact Subtype.ext ((smul_eq_zero.1 h6).resolve_left (mul_ne_zero h2 hβ))
  have hGinj : Function.Injective (g.restrict hgmaps) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h0
    have hg0 : v + (β * ι)⁻¹ • L v = 0 := congrArg Subtype.val h0
    obtain ⟨-, hS⟩ := Submodule.mem_inf.1 hv
    rw [mem_ker_smul_add_id] at hS
    have e1 : E v = ι • v := by
      have h := congrArg (ι • ·) hS
      simp only [smul_add, smul_smul, hι, neg_one_smul, smul_zero] at h
      linear_combination (norm := module) (-1 : K) • h
    have e2 : E (L v) = -(ι • L v) := by rw [hEL v, e1, map_smul]
    have h6 : ι • v + (β * ι)⁻¹ • -(ι • L v) = 0 := by
      have h := congrArg E hg0
      rwa [map_add, map_smul, e1, e2, map_zero] at h
    have h7 : (2 * ((β * ι)⁻¹ * ι)) • L v = 0 := by
      linear_combination (norm := module) ι • hg0 - h6
    have hc : 2 * ((β * ι)⁻¹ * ι) ≠ 0 :=
      mul_ne_zero h2 (mul_ne_zero (inv_ne_zero (mul_ne_zero hβ hι0)) hι0)
    have hLv : L v = 0 := (smul_eq_zero.1 h7).resolve_left hc
    rw [hLv, smul_zero, add_zero] at hg0
    exact Subtype.ext hg0
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hFinj)
    (LinearMap.finrank_le_finrank_of_injective hGinj)

theorem finrank_eq_add_of_involution [FiniteDimensional K V] {ι β : K} (hι : ι * ι = -1)
    (h2 : (2 : K) ≠ 0) :
    finrank K (LinearMap.ker (L ∘ₗ L - (β * β) • LinearMap.id)) =
      finrank K (↥(LinearMap.ker (L ∘ₗ L - (β * β) • LinearMap.id) ⊓
        LinearMap.ker ((-ι) • E + LinearMap.id))) +
      finrank K (↥(LinearMap.ker (L ∘ₗ L - (β * β) • LinearMap.id) ⊓
        LinearMap.ker (ι • E + LinearMap.id))) := by
  set W := LinearMap.ker (L ∘ₗ L - (β * β) • LinearMap.id) with hWdef
  have hWS : ∀ x ∈ W, E x ∈ W := by
    intro x hx
    rw [hWdef, mem_ker_sq_sub] at hx ⊢
    rw [← ker_sq_comm hEL, hx, map_smul]
  have hsup : (W ⊓ LinearMap.ker ((-ι) • E + LinearMap.id)) ⊔
      (W ⊓ LinearMap.ker (ι • E + LinearMap.id)) = W := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro x hx
    have hx' : x = (2 : K)⁻¹ • (x + ι • E x) + (2 : K)⁻¹ • (x - ι • E x) := by
      rw [← smul_add, show x + ι • E x + (x - ι • E x) = (2 : K) • x by module, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [hx']
    refine Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨?_, ?_⟩) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
    · exact W.smul_mem _ (W.add_mem hx (W.smul_mem _ (hWS x hx)))
    · rw [mem_ker_smul_add_id, map_smul, map_add, map_smul, hE]
      linear_combination (norm := module) hι • ((2 : K)⁻¹ • x)
    · exact W.smul_mem _ (W.sub_mem hx (W.smul_mem _ (hWS x hx)))
    · rw [mem_ker_smul_add_id, map_smul, map_sub, map_smul, hE]
      linear_combination (norm := module) hι • ((2 : K)⁻¹ • x)
  have hinf : (W ⊓ LinearMap.ker ((-ι) • E + LinearMap.id)) ⊓
      (W ⊓ LinearMap.ker (ι • E + LinearMap.id)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨⟨-, hp⟩, ⟨-, hm⟩⟩ := hx
    have hp' : x ∈ LinearMap.ker ((-ι) • E + LinearMap.id) := hp
    have hm' : x ∈ LinearMap.ker (ι • E + LinearMap.id) := hm
    rw [mem_ker_smul_add_id] at hp' hm'
    have h : (2 : K) • x = 0 := by linear_combination (norm := module) hp' + hm'
    exact (Submodule.mem_bot K).2 ((smul_eq_zero.1 h).resolve_left h2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.ker ((-ι) • E + LinearMap.id))
    (W ⊓ LinearMap.ker (ι • E + LinearMap.id))
  rw [hinf, finrank_bot, add_zero, hsup] at h
  exact h

theorem two_mul_finrank_ker_of_anticomm [FiniteDimensional K V] {ι β : K} (hι : ι * ι = -1)
    (h2 : (2 : K) ≠ 0) (hβ : β ≠ 0) :
    2 * finrank K (LinearMap.ker (β • E + L)) =
      finrank K (LinearMap.ker (L ∘ₗ L - (β * β) • LinearMap.id)) := by
  have hm := finrank_ker_eq_finrank_inf hE hEL hι h2 hβ
  have hp := finrank_ker_eq_finrank_inf hE hEL (ι := -ι) (by rw [neg_mul_neg, hι]) h2 hβ
  have hs := finrank_eq_add_of_involution hE hEL (β := β) hι h2
  omega

end Eigen

section Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- The nullity of `β h + y`, `β ≠ 0`, is half the dimension of the kernel of `L_y² - β²`. -/
theorem two_mul_finrank_ker_mulLeft_smul_unit_add {ι : K} (hι : ι * ι = -1) (h2 : (2 : K) ≠ 0)
    (p q : Tower K k) (hp : star p = -p) (hq : star q = -q) {β : K} (hβ : β ≠ 0) :
    2 * finrank K (LinearMap.ker (mulLeft K (k + 1) (β • mk 0 1 + mk p q))) =
      finrank K (LinearMap.ker (mulLeft K (k + 1) (mk p q) ∘ₗ mulLeft K (k + 1) (mk p q) -
        (β * β) • LinearMap.id)) := by
  have hE : ∀ x, mulLeft K (k + 1) (mk 0 1) (mulLeft K (k + 1) (mk 0 1) x) = -x := fun x =>
    CayleyDickson.unit_mul_unit_mul (A := Tower K k) x
  have hEL : ∀ x, mulLeft K (k + 1) (mk 0 1) (mulLeft K (k + 1) (mk p q) x) =
      -mulLeft K (k + 1) (mk p q) (mulLeft K (k + 1) (mk 0 1) x) := fun x =>
    eq_neg_of_add_eq_zero_left
      (CayleyDickson.unit_mul_mul_add_mul_unit_mul (A := Tower K k) p q hp hq x)
  have hP : mulLeft K (k + 1) (β • mk 0 1 + mk p q) =
      β • mulLeft K (k + 1) (mk 0 1) + mulLeft K (k + 1) (mk p q) := by
    refine LinearMap.ext fun x => ?_
    rw [mulLeft_apply, LinearMap.add_apply, LinearMap.smul_apply, mulLeft_apply, mulLeft_apply,
      add_mul, smul_mul_assoc']
  rw [hP]
  exact two_mul_finrank_ker_of_anticomm hE hEL hι h2 hβ

end Tower

end Tower

end CayleyDickson
