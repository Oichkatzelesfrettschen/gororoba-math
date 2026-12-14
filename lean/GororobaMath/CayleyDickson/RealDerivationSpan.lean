/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DerivationLifts
public import GororobaMath.CayleyDickson.DerivationRestriction

/-!
# Real derivation bases from level four onward

The equivalence carries any basis at level four to its componentwise
extensions. In `rocq/quantum/CdTowerRealSpan.v`, `RealSpan.basis_fourteen`
uses the integral table family at level four. Its level n + 4 reads as
4 + n, and its natural indices below 14 read as Fin 14. The two proofs
identify the span without equating the choices of basis.
-/

@[expose] public section

namespace CayleyDickson.Tower

noncomputable def extendFromFour : (n : ℕ) →
    leibnizSubmodule ℝ 4 ≃ₗ[ℝ] leibnizSubmodule ℝ (4 + n)
  | 0 => LinearEquiv.refl ℝ _
  | n + 1 => (extendFromFour n).trans (LinearEquiv.ofBijective
      (extendDerivation ℝ (4 + n)) (extendDerivation_bijective (by omega)))

theorem extendFromFour_apply (n : ℕ) (D : leibnizSubmodule ℝ 4) :
    (extendFromFour n D).val = liftEnd ℝ 4 n D.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change doubleEnd ℝ (4 + n) (extendFromFour n D).val = doubleEnd ℝ (4 + n) _
    rw [ih]

/-- The images of the same fourteen maps form a basis at every higher level. -/
theorem basis_fourteen :
    ∃ B : Module.Basis (Fin 14) ℝ (leibnizSubmodule ℝ 4), ∀ n : ℕ,
      ∃ C : Module.Basis (Fin 14) ℝ (leibnizSubmodule ℝ (4 + n)),
        ∀ t, (C t).val = liftEnd ℝ 4 n (B t).val := by
  let B := Module.finBasisOfFinrankEq ℝ (leibnizSubmodule ℝ 4)
    (finrank_real_derivations (by decide : 3 ≤ 4))
  exact ⟨B, fun n => ⟨B.map (extendFromFour n), fun t => extendFromFour_apply n (B t)⟩⟩

theorem spanning_from_four (B : Module.Basis (Fin 14) ℝ (leibnizSubmodule ℝ 4)) (n : ℕ)
    (F : leibnizSubmodule ℝ (4 + n)) :
    ∃ a : Fin 14 → ℝ, ∀ x, F.val x = ∑ t, a t • liftEnd ℝ 4 n (B t).val x := by
  let C := B.map (extendFromFour n)
  refine ⟨C.repr F, fun x => ?_⟩
  have h := congrArg (fun D : leibnizSubmodule ℝ (4 + n) => D.val x) (C.sum_repr F)
  simpa only [C, Submodule.coe_sum, SetLike.val_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Module.Basis.map_apply, extendFromFour_apply] using h.symm

end CayleyDickson.Tower
