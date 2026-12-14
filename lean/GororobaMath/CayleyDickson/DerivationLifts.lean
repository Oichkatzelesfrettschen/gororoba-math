/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Derivation
public import GororobaMath.CayleyDickson.Alternative

/-!
# Independent endomorphisms stay independent through doubling

The projection on the first half recovers an endomorphism from its
componentwise action on pairs. The argument uses only the module structure.
The independent Rocq proof in CdTowerIntegralDerivations.v uses the 14 integral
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

theorem independent_sedenion_columns {F : Fin 14 → Module.End R (Tower R 4)}
    (h : LinearIndependent R F) (n : ℕ) (a : ℕ → R)
    (ha : ∀ x, ∑ t : Fin 14, a t • liftEnd R 4 n (F t) x = 0) :
    ∀ t, t < 14 → a t = 0 := by
  have hz : ∑ t : Fin 14, a t • (liftEnd R 4 n ∘ F) t = 0 := by
    ext x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply,
      LinearMap.zero_apply] using ha x
  intro t ht
  exact Fintype.linearIndependent_iff.mp (independent_sedenion_lifts h n)
    (fun i => a i) hz ⟨t, ht⟩

/-- Componentwise action requires no additive or multiplicative law. -/
def liftFunction (f : Tower R k → Tower R k) :
    (n : ℕ) → Tower R (k + n) → Tower R (k + n)
  | 0 => f
  | n + 1 => CayleyDickson.map (liftFunction f n)

theorem liftFunction_commutator (f g : Tower R k → Tower R k) (n : ℕ)
    (x : Tower R (k + n)) :
    liftFunction (fun z => f (g z) - g (f z)) n x =
      liftFunction f n (liftFunction g n x) - liftFunction g n (liftFunction f n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u, v⟩ := x
    exact congrArg₂ Tower.mk (ih u) (ih v)

theorem liftEnd_apply (F : Module.End R (Tower R k)) (n : ℕ) (x : Tower R (k + n)) :
    liftEnd R k n F x = liftFunction F n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u, v⟩ := x
    exact congrArg₂ Tower.mk (ih u) (ih v)

theorem liftEnd_lift (F : Module.End R (Tower R k)) (n : ℕ) (x : Tower R k) :
    liftEnd R k n F (lift k n x) = lift k n (F x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ Tower.mk ih (map_zero (liftEnd R k n F))

theorem liftEnd_laws (F : Module.End R (Tower R k))
    (hs : ∀ x, F (star x) = star (F x))
    (hp : ∀ x y, F (x * y) = F x * y + x * F y) (n : ℕ) :
    (∀ x, liftEnd R k n F (star x) = star (liftEnd R k n F x)) ∧
    ∀ x y, liftEnd R k n F (x * y) =
      liftEnd R k n F x * y + x * liftEnd R k n F y := by
  induction n with
  | zero => exact ⟨hs, hp⟩
  | succ n ih =>
    let G := liftEnd R k n F
    exact ⟨CayleyDickson.map_star G ih.1 (map_neg G),
      mapAdd_leibniz G.toAddMonoidHom ih.2 ih.1⟩

theorem lift_finset_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Tower R k) :
    (∑ i ∈ s, lift k n (f i)) = lift k n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, lift_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, lift_add, ih]

end CayleyDickson.Tower
