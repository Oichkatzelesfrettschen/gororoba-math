/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CompositionAlgebra.Sedenion
public import GororobaMath.CayleyDickson.ParameterTower

/-!
# Bridge from `ConicAlgebra.Cay` doubles to `CayleyDickson.ParamTower` and `Tower`

Both `ConicAlgebra.Cay C μ` (`CompositionAlgebra/Conic/CayleyDickson.lean`) and
`CayleyDickson.ParamTower γ (k + 1)` (`CayleyDickson/ParameterTower.lean`) multiply pairs by the
identical Cayley-Dickson rule

  `(u₁, v₁) * (u₂, v₂) = (u₁ u₂ + μ • (conj v₂ * v₁), v₂ u₁ + v₁ * conj u₂)`

with conjugation `(u, v) ↦ (conj u, -v)` and norm `n(u) - μ n(v)`. Lifting a star- and
norm-preserving linear ring equivalence step by step identifies the classical real tower
`ConicAlgebra.Cay₂`, `Cay₄`, `Cay₈`, and `RealSedenion` directly with `CayleyDickson.ParamTower`
and, at `γ = -1`, with `CayleyDickson.Tower ℝ 4`.

## Main results

* `ConicAlgebra.CayParamBridge`: inductive packaging of a `k`-linear ring equivalence
  `B ≃+* ParamTower γ n` transporting `C.conj` to `star` and `C.norm` to `ParamTower.normSq`.
* `ConicAlgebra.CayParamBridge.step`: doubling lifts a bridge at level `n` to level `n + 1` for
  parameter `μ = γ n`.
* `ConicAlgebra.realSedenionRingEquivTower`: ring equivalence
  `ConicAlgebra.RealSedenion ≃+* CayleyDickson.Tower ℝ 4`, preserving `ℝ`-scalar multiplication,
  conjugation (`realSedenion.conj` to `star`), and the norm (`realSedenion.norm` to
  `ParamTower.normSq` via `realSedenionParamBridge`).
-/

@[expose] public section

namespace ConicAlgebra

open CayleyDickson

universe u

/-- A `k`-linear ring isomorphism between a conic algebra `(B, C)` and `ParamTower γ n`
transporting `C.conj` to `star` and `C.norm` to `ParamTower.normSq`. -/
structure CayParamBridge {k : Type u} [CommRing k] [StarRing k] [TrivialStar k]
    {B : Type u} [NonAssocRing B] [Module k B] [SMulCommClass k B B] [IsScalarTower k B B]
    (C : ConicAlgebra k B) (γ : ℕ → k) (n : ℕ) where
  toRingEquiv : B ≃+* ParamTower γ n
  map_smul' : ∀ (r : k) (x : B), toRingEquiv (r • x) = r • toRingEquiv x
  map_conj' : ∀ x : B, toRingEquiv (C.conj x) = star (toRingEquiv x)
  map_norm' : ∀ x : B, ParamTower.normSq (toRingEquiv x) = C.norm x

namespace CayParamBridge

variable {k : Type u} [CommRing k] [StarRing k] [TrivialStar k]

/-- Level `0`: the base conic algebra `baseRing k` equals `ParamTower γ 0`. -/
def base (γ : ℕ → k) : CayParamBridge (baseRing k) γ 0 where
  toRingEquiv :=
    { toFun := fun x => (x : ParamTower γ 0)
      invFun := fun x => (x : k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  map_smul' _ _ := rfl
  map_conj' x := by
    change (baseRing k).conj x = star x
    rw [baseRing_conj_apply, star_trivial]
  map_norm' x := by
    change x * x = (baseRing k).norm x
    rw [baseRing_norm_apply]

/-- First half projection of `ParamTower γ (n + 1)` keeping the `ParamTower γ n` type. -/
def ptFst {k : Type u} {γ : ℕ → k} {n : ℕ} (y : ParamTower γ (n + 1)) : ParamTower γ n :=
  match y with
  | ⟨a, _⟩ => a

/-- Second half projection of `ParamTower γ (n + 1)` keeping the `ParamTower γ n` type. -/
def ptSnd {k : Type u} {γ : ℕ → k} {n : ℕ} (y : ParamTower γ (n + 1)) : ParamTower γ n :=
  match y with
  | ⟨_, b⟩ => b

/-- Doubling step: a bridge at level `n` lifts to `Cay C (γ n) ≃+* ParamTower γ (n + 1)`. -/
def step {B : Type u} [NonAssocRing B] [Module k B] [SMulCommClass k B B] [IsScalarTower k B B]
    {C : ConicAlgebra k B} {γ : ℕ → k} {n : ℕ}
    (h : CayParamBridge C γ n) :
    CayParamBridge (C.cay (γ n)) γ (n + 1) where
  toRingEquiv :=
    { toFun := fun x => ParamTower.mk (h.toRingEquiv x.1) (h.toRingEquiv x.2)
      invFun := fun y => Cay.mk (h.toRingEquiv.symm (ptFst y)) (h.toRingEquiv.symm (ptSnd y))
      left_inv := fun x => Cay.ext (h.toRingEquiv.symm_apply_apply x.1)
        (h.toRingEquiv.symm_apply_apply x.2)
      right_inv := fun y => by
        obtain ⟨a, b, rfl⟩ := ParamTower.exists_mk y
        change ParamTower.mk (h.toRingEquiv (h.toRingEquiv.symm a))
          (h.toRingEquiv (h.toRingEquiv.symm b)) = ParamTower.mk a b
        rw [h.toRingEquiv.apply_symm_apply, h.toRingEquiv.apply_symm_apply]
      map_mul' := fun x y => by
        change ParamTower.mk
            (h.toRingEquiv (x.1 * y.1 + γ n • (C.conj y.2 * x.2)))
            (h.toRingEquiv (y.2 * x.1 + x.2 * C.conj y.1)) =
          ParamTower.mk (h.toRingEquiv x.1) (h.toRingEquiv x.2) *
            ParamTower.mk (h.toRingEquiv y.1) (h.toRingEquiv y.2)
        rw [ParamTower.mk_mul_mk, map_add, map_add, h.map_smul', map_mul, map_mul, map_mul,
          map_mul, h.map_conj', h.map_conj']
      map_add' := fun x y => by
        change ParamTower.mk (h.toRingEquiv (x.1 + y.1)) (h.toRingEquiv (x.2 + y.2)) =
          ParamTower.mk (h.toRingEquiv x.1) (h.toRingEquiv x.2) +
            ParamTower.mk (h.toRingEquiv y.1) (h.toRingEquiv y.2)
        rw [ParamTower.add_mk, map_add, map_add] }
  map_smul' r x := by
    change ParamTower.mk (h.toRingEquiv (r • x.1)) (h.toRingEquiv (r • x.2)) =
      r • ParamTower.mk (h.toRingEquiv x.1) (h.toRingEquiv x.2)
    rw [ParamTower.smul_mk, h.map_smul', h.map_smul']
  map_conj' x := by
    change ParamTower.mk (h.toRingEquiv ((C.cay (γ n)).conj x).1)
        (h.toRingEquiv ((C.cay (γ n)).conj x).2) =
      star (ParamTower.mk (h.toRingEquiv x.1) (h.toRingEquiv x.2))
    rw [cay_conj_apply, ParamTower.star_mk]
    change ParamTower.mk (h.toRingEquiv (C.conj x.1)) (h.toRingEquiv (-x.2)) = _
    rw [h.map_conj', map_neg]
  map_norm' x := by
    change ParamTower.normSq (ParamTower.mk (h.toRingEquiv x.1) (h.toRingEquiv x.2)) =
      (C.cay (γ n)).norm x
    rw [ParamTower.normSq_mk, cay_norm_apply, h.map_norm', h.map_norm']

end CayParamBridge

/-- Constant doubling parameter `-1` for the classical real Cayley-Dickson tower. -/
def negOneGamma : ℕ → ℝ := fun _ => -1

theorem negOneGamma_eq (i : ℕ) (_ : i < 4) : negOneGamma i = -1 := rfl

/-- Bridge for the real octonions `ConicAlgebra.RealOctonion ≃+* ParamTower (-1) 3`. -/
noncomputable def realOctonionParamBridge :
    CayParamBridge realOctonion negOneGamma 3 :=
  ((CayParamBridge.base (k := ℝ) negOneGamma).step).step.step

/-- Bridge for the real sedenions `ConicAlgebra.RealSedenion ≃+* ParamTower (-1) 4`. -/
noncomputable def realSedenionParamBridge :
    CayParamBridge realSedenion negOneGamma 4 :=
  realOctonionParamBridge.step

/-- Ring equivalence identifying `ConicAlgebra.RealSedenion` with `CayleyDickson.Tower ℝ 4`. -/
noncomputable def realSedenionRingEquivTower : RealSedenion ≃+* Tower ℝ 4 :=
  realSedenionParamBridge.toRingEquiv.trans
    (ParamTower.equivTower (R := ℝ) (γ := negOneGamma) (k := 4) negOneGamma_eq).toRingEquiv

/-- `realSedenionRingEquivTower` is `ℝ`-linear. -/
theorem realSedenionRingEquivTower_smul (r : ℝ) (x : RealSedenion) :
    realSedenionRingEquivTower (r • x) = r • realSedenionRingEquivTower x := by
  change ParamTower.equivTower (R := ℝ) (γ := negOneGamma) (k := 4) negOneGamma_eq
      (realSedenionParamBridge.toRingEquiv (r • x)) =
    r • ParamTower.equivTower (R := ℝ) (γ := negOneGamma) (k := 4) negOneGamma_eq
      (realSedenionParamBridge.toRingEquiv x)
  rw [realSedenionParamBridge.map_smul', ParamTower.equivTower_smul]

/-- `realSedenionRingEquivTower` carries `realSedenion.conj` to `Tower`'s `star`. -/
theorem realSedenionRingEquivTower_conj (x : RealSedenion) :
    realSedenionRingEquivTower (realSedenion.conj x) = star (realSedenionRingEquivTower x) := by
  change ParamTower.equivTower (R := ℝ) (γ := negOneGamma) (k := 4) negOneGamma_eq
      (realSedenionParamBridge.toRingEquiv (realSedenion.conj x)) =
    star (ParamTower.equivTower (R := ℝ) (γ := negOneGamma) (k := 4) negOneGamma_eq
      (realSedenionParamBridge.toRingEquiv x))
  rw [realSedenionParamBridge.map_conj', map_star]

/-- `realSedenionRingEquivTower` is a norm isometry onto `ParamTower.normSq` (the Euclidean
squared norm on `Tower ℝ 4`). -/
theorem realSedenionRingEquivTower_norm (x : RealSedenion) :
    ParamTower.normSq (γ := negOneGamma) (k := 4) (realSedenionParamBridge.toRingEquiv x) =
      realSedenion.norm x :=
  realSedenionParamBridge.map_norm' x

end ConicAlgebra
