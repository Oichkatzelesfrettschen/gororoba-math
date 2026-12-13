/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Derivation

/-!
# Independent endomorphisms stay independent through doubling

The projection on the first half recovers an endomorphism from its
componentwise action on pairs. The argument uses only the module structure.
The Rocq instance in CdTowerDerivationLifts.v uses the 14 integral
derivations at level four and verifies the product rule separately.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {R : Type*} [CommRing R] [StarRing R] {k : ℕ}

def doubleEnd (R : Type*) [CommRing R] [StarRing R] (k : ℕ) :
    Module.End R (Tower R k) →ₗ[R] Module.End R (Tower R (k + 1)) where
  toFun D := {
    toFun := mapAdd D.toAddMonoidHom
    map_add' := map_add _
    map_smul' := CayleyDickson.map_smul D
  }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem doubleEnd_injective : Function.Injective (doubleEnd R k) := by
  intro D E h
  ext x
  exact congrArg (fun d : Module.End R (Tower R (k + 1)) =>
    (show CayleyDickson (Tower R k) from d (mk x 0)).re) h

def liftEnd (R : Type*) [CommRing R] [StarRing R] (k : ℕ) :
    (n : ℕ) → Module.End R (Tower R k) →ₗ[R] Module.End R (Tower R (k + n))
  | 0 => LinearMap.id
  | n + 1 => (doubleEnd R (k + n)).comp (liftEnd R k n)

theorem liftEnd_injective (n : ℕ) : Function.Injective (liftEnd R k n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact doubleEnd_injective.comp ih

theorem independent_liftEnd {ι : Type*} {F : ι → Module.End R (Tower R k)}
    (h : LinearIndependent R F) (n : ℕ) :
    LinearIndependent R (liftEnd R k n ∘ F) :=
  h.map' _ (LinearMap.ker_eq_bot.mpr (liftEnd_injective n))

theorem independent_sedenion_lifts {F : Fin 14 → Module.End R (Tower R 4)}
    (h : LinearIndependent R F) (n : ℕ) :
    LinearIndependent R (liftEnd R 4 n ∘ F) :=
  independent_liftEnd h n

end CayleyDickson.Tower
