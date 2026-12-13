/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Derivation

/-!
# Cancellation in integral derivation certificates

The integral tables give a scaled expansion with the same scalar on
both sides. A regular scalar cancels on each coordinate, including
over rings where it has no inverse.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {R : Type*} [CommRing R] [StarRing R] {k n : ℕ}

/-- A finite linear Leibniz family with unique coefficients and full span. -/
def DerivationBasis (T : Fin n → Tower R k →ₗ[R] Tower R k) : Prop :=
  (∀ t x y, T t (x * y) = T t x * y + x * T t y) ∧
  (∀ a : Fin n → R, (∀ x, ∑ t, a t • T t x = 0) → ∀ t, a t = 0) ∧
  (∀ F : Tower R k →ₗ[R] Tower R k, (∀ x y, F (x * y) = F x * y + x * F y) →
    ∃ c : Fin n → R, ∀ x, F x = ∑ t, c t • T t x)

/-- The coefficient vector must already factor through the scalar.
Membership of a scaled map in the span alone would permit a proper sublattice. -/
theorem derivationBasis_of_regular (T : Fin n → Tower R k →ₗ[R] Tower R k)
    (hT : ∀ t x y, T t (x * y) = T t x * y + x * T t y)
    (hind : ∀ a : Fin n → R, (∀ x, ∑ t, a t • T t x = 0) → ∀ t, a t = 0)
    (d : R) (hreg : ∀ y : R, d * y = 0 → y = 0)
    (hsplit : ∀ F : Tower R k →ₗ[R] Tower R k, (∀ x y, F (x * y) = F x * y + x * F y) →
      ∃ c : Fin n → R, ∀ x, d • F x = ∑ t, (d * c t) • T t x) :
    DerivationBasis T := by
  refine ⟨hT, hind, ?_⟩
  intro F hF
  obtain ⟨c, hc⟩ := hsplit F hF
  refine ⟨c, fun x => ?_⟩
  have hz : d • (F x - ∑ t, c t • T t x) = 0 := by
    rw [smul_sub, hc, Finset.smul_sum]
    simp only [smul_smul, sub_self]
  apply sub_eq_zero.mp
  apply (basis R k).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  apply hreg
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] using
    congrArg (fun v => (basis R k).repr v i) hz

end CayleyDickson.Tower
