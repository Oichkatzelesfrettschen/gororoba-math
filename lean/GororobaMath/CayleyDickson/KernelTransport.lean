/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.QuaternionKernel

/-!
# Transport of derivation kernels along multiplicative linear equivalences

Conjugating a derivation `D` of `Tower K k` by a multiplicative `K`-linear equivalence `g`
produces a derivation `g ∘ D ∘ g.symm` without assuming that `g` preserves `star`.
Applying this transport to `exists_tower_kernel` shows that the `g`-image of
`quaternionInsertion K n` is the kernel of a derivation for every `n`.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {K : Type*} [Field K] [StarRing K]

/-- Transport a `K`-linear endomorphism `D` of `Tower K k` by conjugation along a
`K`-linear equivalence `g`, forming `g ∘ D ∘ g.symm`. -/
def transportDerivation {k : ℕ} (g : Tower K k ≃ₗ[K] Tower K k)
    (D : Tower K k →ₗ[K] Tower K k) : Tower K k →ₗ[K] Tower K k :=
  g.toLinearMap.comp (D.comp g.symm.toLinearMap)

/-- Evaluation formula for `transportDerivation`. -/
theorem transportDerivation_apply {k : ℕ} (g : Tower K k ≃ₗ[K] Tower K k)
    (D : Tower K k →ₗ[K] Tower K k) (x : Tower K k) :
    transportDerivation g D x = g (D (g.symm x)) := rfl

/-- The inverse of a multiplicative `K`-linear equivalence of `Tower K k` preserves
the nonassociative product. -/
private theorem symm_mul {k : ℕ} (g : Tower K k ≃ₗ[K] Tower K k)
    (hg : ∀ x y, g (x * y) = g x * g y) (x y : Tower K k) :
    g.symm (x * y) = g.symm x * g.symm y := by
  apply g.injective
  rw [g.apply_symm_apply, hg, g.apply_symm_apply, g.apply_symm_apply]

/-- Transporting a derivation by a multiplicative `K`-linear equivalence yields a derivation. -/
theorem transportDerivation_leibniz [TrivialStar K] {k : ℕ} (g : Tower K k ≃ₗ[K] Tower K k)
    (hg : ∀ x y, g (x * y) = g x * g y) {D : Tower K k →ₗ[K] Tower K k}
    (hD : D ∈ leibnizSubmodule K k) :
    transportDerivation g D ∈ leibnizSubmodule K k := by
  rw [mem_leibnizSubmodule] at hD ⊢
  intro x y
  rw [transportDerivation_apply, transportDerivation_apply, transportDerivation_apply]
  rw [symm_mul g hg x y, hD (g.symm x) (g.symm y), _root_.map_add, hg, hg,
    g.apply_symm_apply, g.apply_symm_apply]

/-- The transported map vanishes at `g x` if and only if `D` vanishes at `x`. -/
theorem transportDerivation_apply_eq_zero_iff {k : ℕ} (g : Tower K k ≃ₗ[K] Tower K k)
    (D : Tower K k →ₗ[K] Tower K k) (x : Tower K k) :
    transportDerivation g D (g x) = 0 ↔ D x = 0 := by
  rw [transportDerivation_apply, g.symm_apply_apply]
  constructor
  · intro h
    apply g.injective
    rw [h, _root_.map_zero]
  · intro h
    rw [h, _root_.map_zero]

/-- For every `n` and every multiplicative `K`-linear equivalence `g` of `Tower K (2 + n + 1)`,
the `g`-image of `quaternionInsertion K n` is exactly the kernel of a derivation. -/
theorem exists_transported_tower_kernel (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    (n : ℕ) (g : Tower K (2 + n + 1) ≃ₗ[K] Tower K (2 + n + 1))
    (hg : ∀ x y, g (x * y) = g x * g y) :
    ∃ D ∈ leibnizSubmodule K (2 + n + 1),
      ∀ z, D z = 0 ↔ ∃ x, g (quaternionInsertion K n x) = z := by
  obtain ⟨D, hD, _, f, hf, _, _, _, _, hker⟩ := exists_tower_kernel K n
  refine ⟨transportDerivation g D, transportDerivation_leibniz g hg hD, fun z => ?_⟩
  constructor
  · intro hz
    have h1 : transportDerivation g D (g (g.symm z)) = 0 := by
      rw [g.apply_symm_apply]
      exact hz
    have h2 : D (g.symm z) = 0 :=
      (transportDerivation_apply_eq_zero_iff g D (g.symm z)).mp h1
    obtain ⟨x, hx⟩ := (hker (g.symm z)).mp h2
    refine ⟨x, ?_⟩
    rw [← hf x, hx, g.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    rw [transportDerivation_apply_eq_zero_iff]
    exact (hker (quaternionInsertion K n x)).mpr ⟨x, hf x⟩

end CayleyDickson.Tower
