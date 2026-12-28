/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ParameterTower
public import GororobaMath.CayleyDickson.NormMultiplicativeSubspace
public import GororobaMath.CayleyDickson.SedenionJordanWitness
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Allison structurable tensor products, sedenion obstructions, and H_2 spin-factor Jordan algebras

Convention: `ParamTower γ k` is the `k`-fold Cayley-Dickson double over a commutative ring `R`
whose star is the identity (`GororobaMath.CayleyDickson.ParameterTower`), and `Tower R k` is the
standard `γ = -1` tower (`GororobaMath.CayleyDickson.Tower`). On any nonassociative star ring `A`,
Allison's ternary operator and 5-variable structurable defect are

  `structurableV x y z = (x * star y) * z + (z * star y) * x - (z * star x) * y`
  `structurableDefect x y z w u = [V_{x,y}, V_{z,w}] u - (V_{V_{x,y} z, w} u - V_{z, V_{y,x} w} u)`.

These mirror `structurable_v_operator` (`crates/gororoba_structurable/src/lib.rs`) and
`TensorAlgebra::v_coefficient` / `TensorAlgebra::structurable_defect`
(`crates/gororoba_structurable/src/magic_square.rs`) of `gororoba-open`.

## Main results

* `ParamTower.structurableDefect_tensor_eq_zero`, `Tower.structurableDefect_tensor_eq_zero`: for
  every commutative ring `R` (without requiring `Invertible (2 : R)`), all `i ≤ 3`, `j ≤ 3`, and
  arbitrary doubling parameters `γ₁, γ₂ : ℕ → R`, the tensor product
  `ParamTower γ₁ i ⊗[R] ParamTower γ₂ j` satisfies Allison's structurable identity identically.
  The second theorem is the case `γ = -1`, stated on `ParamTower`.
  The proof uses the 5-variable bitwise-majority weight factorization (`weight_maj3_pairs_eq`) to
  strip the doubling parameters into a common scalar factor and factors the 36-term octonion sign
  sum through a rank-17 unimodular `M_36`-isotropic sublattice (`basisB_isotropic`,
  `factor36_eq_sum_pivots`).
* `Tower.structurableDefect_four_witness`, `Tower.exists_structurableDefect_four_ne_zero`: on
  `Tower R 4`, `(e 0, e 1, e 0, e 2, e 12)` (the first failing basis tuple `[0, 1, 0, 2, 12]` of
  `gororoba_structurable`) has `structurableDefect = (8 : R) • e 15`, nonzero when `(8 : R) ≠ 0`.
* `Tower.canonicalNormMulSubspace_not_closed_structurableV`,
  `Tower.canonicalNormMulSubspace_structurableDefect_ne_zero`,
  `Tower.canonicalNormMulSubspace_not_closed_structurableV_all`,
  `Tower.canonicalNormMulSubspace_structurableDefect_ne_zero_all`: on the canonical `(n + 5)`-dim
  norm-multiplicative subspace `W_n ⊂ Tower ℝ n` (`n ≥ 4`, attaining the
  `NormMultiplicativeSubspace` bound), ambient `structurableV` neither closes
  (`V_{e 0, e 1} e 8 = e 9 ∉ W_4`, lifted via left inclusions `x ↦ mk x 0` to every `W_n`,
  `n ≥ 4`) nor satisfies the Allison identity even when all five arguments lie in `W_n`
  (`(e 0, e 1, e 2, e 4, e 8) ∈ W_4^5` gives defect `-4 • e 15 ≠ 0`, lifted to every `W_n`,
  `n ≥ 4`).
* `ParamTower.herm2Matrix_jordan`, `Tower.herm2Matrix_jordan`: by contrast, the `2 × 2`
  matrices `!![α • 1, x; star x, β • 1]` with scalar diagonal over `ParamTower γ n` and `Tower R n`
  satisfy the Jordan identity under `SedenionJordan.symMul` (`X * Y + Y * X`) at every level
  `n ≥ 0` over every commutative ring `R`, and those with `x` in a submodule `V ⊆ ParamTower γ n`
  are closed under it. Their `2 ^ n + 2` parameters are those of a spin factor. In characteristic 2
  the product `symMul X X` is `0` and the identity is trivial.
-/

@[expose] public section

open scoped TensorProduct
open Module

namespace CayleyDickson

universe u

section StructurableDefs

/-- Allison's ternary operator `V_{x,y} z = (x y*) z + (z y*) x - (z x*) y`, mirroring
`gororoba_structurable::structurable_v_operator` and `TensorAlgebra::v_coefficient`. -/
def structurableV {A : Type*} [NonAssocRing A] [StarRing A] (x y z : A) : A :=
  (x * star y) * z + (z * star y) * x - (z * star x) * y

/-- Defect of Allison's structurable identity
`[V_{x,y}, V_{z,w}] u - (V_{V_{x,y} z, w} u - V_{z, V_{y,x} w} u)`, mirroring
`gororoba_structurable::magic_square::TensorAlgebra::structurable_defect`. -/
def structurableDefect {A : Type*} [NonAssocRing A] [StarRing A] (x y z w u : A) : A :=
  structurableV x y (structurableV z w u) - structurableV z w (structurableV x y u) -
    (structurableV (structurableV x y z) w u - structurableV z (structurableV y x w) u)

section Linearity

variable {R : Type u} [CommRing R] {A : Type u} [NonAssocRing A] [StarRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

private theorem star_smul_of_trivial {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]
    {A : Type u} [NonAssocRing A] [StarRing A] [Module R A] [StarModule R A] (r : R) (x : A) :
    star (r • x) = r • star x := by
  rw [star_smul, star_trivial]

theorem structurableV_add_1 (x₁ x₂ y z : A) :
    structurableV (x₁ + x₂) y z = structurableV x₁ y z + structurableV x₂ y z := by
  simp only [structurableV, add_mul, mul_add, star_add]
  abel

theorem structurableV_add_2 (x y₁ y₂ z : A) :
    structurableV x (y₁ + y₂) z = structurableV x y₁ z + structurableV x y₂ z := by
  simp only [structurableV, add_mul, mul_add, star_add]
  abel

theorem structurableV_add_3 (x y z₁ z₂ : A) :
    structurableV x y (z₁ + z₂) = structurableV x y z₁ + structurableV x y z₂ := by
  simp only [structurableV, add_mul, mul_add]
  abel

theorem structurableV_zero_1 (y z : A) : structurableV (0 : A) y z = 0 := by
  simp only [structurableV, zero_mul, mul_zero, star_zero, add_zero, sub_self]

theorem structurableV_zero_2 (x z : A) : structurableV x (0 : A) z = 0 := by
  simp only [structurableV, zero_mul, mul_zero, star_zero, add_zero, sub_self]

theorem structurableV_zero_3 (x y : A) : structurableV x y (0 : A) = 0 := by
  simp only [structurableV, zero_mul, mul_zero, add_zero, sub_self]

theorem structurableV_smul_1 [StarRing R] [TrivialStar R] [StarModule R A] (r : R) (x y z : A) :
    structurableV (r • x) y z = r • structurableV x y z := by
  simp only [structurableV, smul_mul_assoc, mul_smul_comm, star_smul_of_trivial, smul_add, smul_sub]

theorem structurableV_smul_2 [StarRing R] [TrivialStar R] [StarModule R A] (r : R) (x y z : A) :
    structurableV x (r • y) z = r • structurableV x y z := by
  simp only [structurableV, smul_mul_assoc, mul_smul_comm, star_smul_of_trivial, smul_add, smul_sub]

theorem structurableV_smul_3 (r : R) (x y z : A) :
    structurableV x y (r • z) = r • structurableV x y z := by
  simp only [structurableV, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]

theorem structurableDefect_add_1 (x₁ x₂ y z w u : A) :
    structurableDefect (x₁ + x₂) y z w u =
      structurableDefect x₁ y z w u + structurableDefect x₂ y z w u := by
  simp only [structurableDefect, structurableV_add_1, structurableV_add_2, structurableV_add_3]
  abel

theorem structurableDefect_add_2 (x y₁ y₂ z w u : A) :
    structurableDefect x (y₁ + y₂) z w u =
      structurableDefect x y₁ z w u + structurableDefect x y₂ z w u := by
  simp only [structurableDefect, structurableV_add_1, structurableV_add_2, structurableV_add_3]
  abel

theorem structurableDefect_add_3 (x y z₁ z₂ w u : A) :
    structurableDefect x y (z₁ + z₂) w u =
      structurableDefect x y z₁ w u + structurableDefect x y z₂ w u := by
  simp only [structurableDefect, structurableV_add_1, structurableV_add_3]
  abel

theorem structurableDefect_add_4 (x y z w₁ w₂ u : A) :
    structurableDefect x y z (w₁ + w₂) u =
      structurableDefect x y z w₁ u + structurableDefect x y z w₂ u := by
  simp only [structurableDefect, structurableV_add_2, structurableV_add_3]
  abel

theorem structurableDefect_add_5 (x y z w u₁ u₂ : A) :
    structurableDefect x y z w (u₁ + u₂) =
      structurableDefect x y z w u₁ + structurableDefect x y z w u₂ := by
  simp only [structurableDefect, structurableV_add_3]
  abel

theorem structurableDefect_zero_1 (y z w u : A) : structurableDefect (0 : A) y z w u = 0 := by
  simp only [structurableDefect, structurableV_zero_1, structurableV_zero_2, structurableV_zero_3,
    sub_self]

theorem structurableDefect_zero_2 (x z w u : A) : structurableDefect x (0 : A) z w u = 0 := by
  simp only [structurableDefect, structurableV_zero_1, structurableV_zero_2, structurableV_zero_3,
    sub_self]

theorem structurableDefect_zero_3 (x y w u : A) : structurableDefect x y (0 : A) w u = 0 := by
  simp only [structurableDefect, structurableV_zero_1, structurableV_zero_3, sub_self]

theorem structurableDefect_zero_4 (x y z u : A) : structurableDefect x y z (0 : A) u = 0 := by
  simp only [structurableDefect, structurableV_zero_2, structurableV_zero_3, sub_self]

theorem structurableDefect_zero_5 (x y z w : A) : structurableDefect x y z w (0 : A) = 0 := by
  simp only [structurableDefect, structurableV_zero_3, sub_self]

theorem structurableDefect_smul_1 [StarRing R] [TrivialStar R] [StarModule R A]
    (r : R) (x y z w u : A) :
    structurableDefect (r • x) y z w u = r • structurableDefect x y z w u := by
  simp only [structurableDefect, structurableV_smul_1, structurableV_smul_2, structurableV_smul_3,
    smul_sub]

theorem structurableDefect_smul_2 [StarRing R] [TrivialStar R] [StarModule R A]
    (r : R) (x y z w u : A) :
    structurableDefect x (r • y) z w u = r • structurableDefect x y z w u := by
  simp only [structurableDefect, structurableV_smul_1, structurableV_smul_2, structurableV_smul_3,
    smul_sub]

theorem structurableDefect_smul_3 [StarRing R] [TrivialStar R] [StarModule R A]
    (r : R) (x y z w u : A) :
    structurableDefect x y (r • z) w u = r • structurableDefect x y z w u := by
  simp only [structurableDefect, structurableV_smul_1, structurableV_smul_3, smul_sub]

theorem structurableDefect_smul_4 [StarRing R] [TrivialStar R] [StarModule R A]
    (r : R) (x y z w u : A) :
    structurableDefect x y z (r • w) u = r • structurableDefect x y z w u := by
  simp only [structurableDefect, structurableV_smul_2, structurableV_smul_3, smul_sub]

theorem structurableDefect_smul_5 [StarRing R] [TrivialStar R] [StarModule R A]
    (r : R) (x y z w u : A) :
    structurableDefect x y z w (r • u) = r • structurableDefect x y z w u := by
  simp only [structurableDefect, structurableV_smul_3, smul_sub]

end Linearity

end StructurableDefs

/-! ### Nonassociative star-ring structure on `A ⊗[R] B` -/

namespace NonAssocTensor

/-- Multiplication of a nonassociative `R`-algebra as a bilinear map `A →ₗ[R] A →ₗ[R] A`. -/
def mulBil (R : Type u) [CommRing R] (A : Type u) [NonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] : A →ₗ[R] A →ₗ[R] A where
  toFun a :=
    { toFun := fun b => a * b
      map_add' := mul_add a
      map_smul' := fun r b => mul_smul_comm r a b }
  map_add' a₁ a₂ := LinearMap.ext fun b => add_mul a₁ a₂ b
  map_smul' r a := LinearMap.ext fun b => smul_mul_assoc r a b

/-- The star involution of `A` as an `R`-linear map (valid when `R` has trivial star). -/
def starLin (R : Type u) [CommRing R] [StarRing R] [TrivialStar R]
    (A : Type u) [NonAssocRing A] [StarRing A] [Module R A] [StarModule R A] : A →ₗ[R] A where
  toFun := star
  map_add' := star_add
  map_smul' r x := by rw [star_smul, star_trivial, RingHom.id_apply]

section MulMap

variable {R : Type u} [CommRing R]
variable {A B : Type u} [NonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
variable [NonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- Bilinear multiplication on `A ⊗[R] B`: `(a₁ ⊗ₜ b₁) * (a₂ ⊗ₜ b₂) = (a₁ * a₂) ⊗ₜ (b₁ * b₂)`. -/
noncomputable def mulMap : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.lift
    { toFun := fun a₁ =>
        { toFun := fun b₁ =>
            TensorProduct.map (mulBil R A a₁) (mulBil R B b₁)
          map_add' := fun b₁ b₂ => by
            apply TensorProduct.ext'
            intro a₂ b₂'
            simp only [TensorProduct.map_tmul, LinearMap.add_apply, mulBil, LinearMap.coe_mk,
              AddHom.coe_mk, add_mul, TensorProduct.tmul_add]
          map_smul' := fun r b₁ => by
            apply TensorProduct.ext'
            intro a₂ b₂'
            simp only [TensorProduct.map_tmul, LinearMap.smul_apply, mulBil, LinearMap.coe_mk,
              AddHom.coe_mk, smul_mul_assoc, TensorProduct.tmul_smul, RingHom.id_apply] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b₁ => by
        apply TensorProduct.ext'
        intro a₂' b₂'
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.map_tmul,
          mulBil, add_mul, TensorProduct.add_tmul]
      map_smul' := fun r a₁ => LinearMap.ext fun b₁ => by
        apply TensorProduct.ext'
        intro a₂' b₂'
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, TensorProduct.map_tmul,
          mulBil, smul_mul_assoc, TensorProduct.smul_tmul', RingHom.id_apply] }

theorem mulMap_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    mulMap (R := R) (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) = (a₁ * a₂) ⊗ₜ[R] (b₁ * b₂) := rfl

end MulMap

section StarMap

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]
variable {A B : Type u} [NonAssocRing A] [StarRing A] [Module R A] [StarModule R A]
variable [NonAssocRing B] [StarRing B] [Module R B] [StarModule R B]

/-- Tensor product of star involutions `star (a ⊗ₜ b) = star a ⊗ₜ star b`. -/
noncomputable def starMap : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.map (starLin R A) (starLin R B)

theorem starMap_tmul (a : A) (b : B) :
    starMap (R := R) (a ⊗ₜ[R] b) = star a ⊗ₜ[R] star b := rfl

end StarMap

/-- Wrapper carrying the nonassociative star-ring tensor product `A ⊗[R] B` without colliding with
Mathlib's associative `Algebra.TensorProduct` instances. -/
structure TensorAlg (R : Type u) [CommRing R] (A B : Type u)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] where
  val : A ⊗[R] B

namespace TensorAlg

section Basic

variable {R : Type u} [CommRing R]
variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Pure tensor `a ⊗ b` inside `TensorAlg R A B`. -/
def tmul (a : A) (b : B) : TensorAlg R A B := ⟨a ⊗ₜ[R] b⟩

@[ext] theorem ext {x y : TensorAlg R A B} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instAddCommGroup : AddCommGroup (TensorAlg R A B) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance instModule : Module R (TensorAlg R A B) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := ext (one_smul R _)
  mul_smul r s _ := ext (mul_smul r s _)
  smul_zero r := ext (smul_zero r)
  smul_add r _ _ := ext (smul_add r _ _)
  add_smul r s _ := ext (add_smul r s _)
  zero_smul _ := ext (zero_smul R _)

theorem smul_tmul (r : R) (a : A) (b : B) :
    r • tmul (R := R) a b = tmul (r • a) b := ext (TensorProduct.smul_tmul' r a b).symm

theorem tmul_smul (r : R) (a : A) (b : B) :
    tmul (R := R) a (r • b) = r • tmul a b := ext (TensorProduct.tmul_smul r a b)

theorem add_tmul (a₁ a₂ : A) (b : B) :
    tmul (R := R) (a₁ + a₂) b = tmul a₁ b + tmul a₂ b := ext (TensorProduct.add_tmul a₁ a₂ b)

theorem tmul_add (a : A) (b₁ b₂ : B) :
    tmul (R := R) a (b₁ + b₂) = tmul a b₁ + tmul a b₂ := ext (TensorProduct.tmul_add a b₁ b₂)

theorem zero_tmul (b : B) : tmul (R := R) (0 : A) b = 0 :=
  ext (by change (0 : A) ⊗ₜ[R] b = 0; rw [TensorProduct.zero_tmul])

theorem tmul_zero (a : A) : tmul (R := R) a (0 : B) = 0 :=
  ext (by change a ⊗ₜ[R] (0 : B) = 0; rw [TensorProduct.tmul_zero])

/-- Induction principle on `TensorAlg R A B` mirroring `TensorProduct.inductionOn`. -/
theorem inductionOn {motive : TensorAlg R A B → Prop} (x : TensorAlg R A B)
    (tmul : ∀ a b, motive (tmul a b))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive x := by
  obtain ⟨v⟩ := x
  induction v using TensorProduct.inductionOn with
  | tmul a b => exact tmul a b
  | add u v hu hv => exact add ⟨u⟩ ⟨v⟩ hu hv

end Basic

section RingInst

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]
variable {A B : Type u} [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] [StarModule R A]
variable [NonAssocRing B] [StarRing B] [Module R B] [SMulCommClass R B B]
  [IsScalarTower R B B] [StarModule R B]

noncomputable instance instNonAssocRing : NonAssocRing (TensorAlg R A B) where
  mul x y := ⟨mulMap x.val y.val⟩
  one := tmul 1 1
  left_distrib x y z := ext (map_add (mulMap x.val) y.val z.val)
  right_distrib x y z := ext (by
    change mulMap (x.val + y.val) z.val = mulMap x.val z.val + mulMap y.val z.val
    rw [map_add, LinearMap.add_apply])
  zero_mul x := ext (by change mulMap 0 x.val = 0; rw [map_zero, LinearMap.zero_apply])
  mul_zero x := ext (map_zero (mulMap x.val))
  one_mul x := ext (by
    change mulMap (1 ⊗ₜ[R] 1) x.val = x.val
    induction x.val using TensorProduct.inductionOn with
    | tmul a b => rw [mulMap_tmul, one_mul, one_mul]
    | add u v hu hv => rw [map_add, hu, hv])
  mul_one x := ext (by
    change mulMap x.val (1 ⊗ₜ[R] 1) = x.val
    induction x.val using TensorProduct.inductionOn with
    | tmul a b => rw [mulMap_tmul, mul_one, mul_one]
    | add u v hu hv => rw [map_add, LinearMap.add_apply, hu, hv])

noncomputable instance instStarRing : StarRing (TensorAlg R A B) where
  star x := ⟨starMap x.val⟩
  star_involutive x := ext (by
    change starMap (starMap x.val) = x.val
    induction x.val using TensorProduct.inductionOn with
    | tmul a b => rw [starMap_tmul, starMap_tmul, star_star, star_star]
    | add u v hu hv => rw [map_add, map_add, hu, hv])
  star_mul x y := ext (by
    change starMap (mulMap x.val y.val) = mulMap (starMap y.val) (starMap x.val)
    induction x.val using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, hu₁, hu₂]
    | tmul a₁ b₁ =>
      induction y.val using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, hv₁, hv₂]
      | tmul a₂ b₂ =>
        rw [mulMap_tmul, starMap_tmul, starMap_tmul, starMap_tmul, mulMap_tmul, star_mul, star_mul])
  star_add x y := ext (map_add starMap x.val y.val)

instance instSMulCommClass : SMulCommClass R (TensorAlg R A B) (TensorAlg R A B) :=
  ⟨fun r x y => ext (map_smul (mulMap x.val) r y.val).symm⟩

instance instIsScalarTower : IsScalarTower R (TensorAlg R A B) (TensorAlg R A B) :=
  ⟨fun r x y => ext (by
    change mulMap (r • x.val) y.val = r • mulMap x.val y.val
    rw [map_smul, LinearMap.smul_apply])⟩

instance instStarModule : StarModule R (TensorAlg R A B) :=
  ⟨fun r x => ext (by
    change starMap (r • x.val) = star r • starMap x.val
    rw [star_trivial, map_smul])⟩

omit [StarRing R] [TrivialStar R] [StarRing A] [StarModule R A] [StarRing B] [StarModule R B] in
theorem tmul_mul_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    tmul (R := R) a₁ b₁ * tmul a₂ b₂ = tmul (a₁ * a₂) (b₁ * b₂) := rfl

theorem star_tmul (a : A) (b : B) :
    star (tmul (R := R) a b) = tmul (star a) (star b) := rfl

end RingInst

end TensorAlg

end NonAssocTensor

open NonAssocTensor TensorAlg

/-! ### Bitwise-majority weight factorization and rank-17 `M_36`-isotropic tensor structurability -/

section CompositionTensor

/-- Bitwise majority of three `k`-bit vectors. -/
def maj3 {k : ℕ} (p q r : BitVec k) : BitVec k :=
  (p &&& q) ||| (p &&& r) ||| (q &&& r)

private def maj3b (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

private theorem maj3_msb {k : ℕ} (p q r : BitVec (k + 1)) :
    (maj3 p q r).msb = maj3b p.msb q.msb r.msb := by
  simp only [maj3, maj3b, BitVec.msb_or, BitVec.msb_and]

private theorem maj3_setWidth {k : ℕ} (p q r : BitVec (k + 1)) :
    (maj3 p q r).setWidth k = maj3 (p.setWidth k) (q.setWidth k) (r.setWidth k) := by
  simp only [maj3, BitVec.setWidth_or, BitVec.setWidth_and]

private theorem weight_step {R : Type u} [CommRing R] (γ : ℕ → R) {k : ℕ} (p : BitVec (k + 1)) :
    ParamTower.weight γ (k + 1) p =
      (if p.msb then -γ k else 1) * ParamTower.weight γ k (p.setWidth k) := by
  cases hm : p.msb
  · rw [ParamTower.weight_of_not_msb hm, ite_eq_right Bool.false_ne_true, one_mul]
  · rw [ParamTower.weight_of_msb hm, ite_eq_left rfl]

private theorem weight_mul_bit_step {R : Type u} [CommRing R] (g : R) (a b c : Bool) :
    (if a && b then -g else 1) * (if (a ^^ b) && c then -g else 1) =
      (if maj3b a b c then -g else 1) := by
  cases a <;> cases b <;> cases c <;> simp [maj3b]

/-- The parameter weight of `(e p * e q) * e r` depends only on `maj3 p q r`, symmetrically in
`p, q, r`. -/
theorem ParamTower.weight_mul_weight_xor {R : Type u} [CommRing R] (γ : ℕ → R) :
    ∀ {k : ℕ} (p q r : BitVec k),
      ParamTower.weight γ k (p &&& q) * ParamTower.weight γ k ((p ^^^ q) &&& r) =
        ParamTower.weight γ k (maj3 p q r)
  | 0, p, q, r => by
    simp only [ParamTower.weight, mul_one]
  | k + 1, p, q, r => by
    have ih := ParamTower.weight_mul_weight_xor γ (p.setWidth k) (q.setWidth k) (r.setWidth k)
    have hbit := weight_mul_bit_step (γ k) p.msb q.msb r.msb
    rw [weight_step, weight_step, weight_step]
    simp only [BitVec.msb_and, BitVec.msb_xor, maj3_msb, BitVec.setWidth_and, BitVec.setWidth_xor,
      maj3_setWidth]
    calc _ = ((if p.msb && q.msb then -γ k else 1) *
            (if (p.msb ^^ q.msb) && r.msb then -γ k else 1)) *
            (ParamTower.weight γ k (p.setWidth k &&& q.setWidth k) *
            ParamTower.weight γ k ((p.setWidth k ^^^ q.setWidth k) &&& r.setWidth k)) := by ring
      _ = _ := by rw [hbit, ih]

theorem maj3_comm_13 {k : ℕ} (p q r : BitVec k) : maj3 r q p = maj3 p q r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [maj3, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases p.getLsbD i <;> cases q.getLsbD i <;> cases r.getLsbD i <;> rfl

theorem maj3_rot {k : ℕ} (p q r : BitVec k) : maj3 r p q = maj3 p q r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [maj3, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases p.getLsbD i <;> cases q.getLsbD i <;> cases r.getLsbD i <;> rfl

/-- Symmetric 5-variable parameter weight factor shared by all four blocks of
`structurableDefect`. -/
def weight5 {R : Type u} [CommRing R] (γ : ℕ → R) {k : ℕ} (x y z w u : BitVec k) : R :=
  ParamTower.weight γ k (maj3 x y (z ^^^ w ^^^ u)) * ParamTower.weight γ k (maj3 z w u)

private theorem weight5_bit_step {R : Type u} [CommRing R] (g : R) (a b c d e : Bool) :
    (if maj3b a b (c ^^ d ^^ e) then -g else 1) * (if maj3b c d e then -g else 1) =
      (if maj3b c d (a ^^ b ^^ e) then -g else 1) * (if maj3b a b e then -g else 1) ∧
    (if maj3b a b (c ^^ d ^^ e) then -g else 1) * (if maj3b c d e then -g else 1) =
      (if maj3b a b c then -g else 1) * (if maj3b (a ^^ b ^^ c) d e then -g else 1) ∧
    (if maj3b a b (c ^^ d ^^ e) then -g else 1) * (if maj3b c d e then -g else 1) =
      (if maj3b b a d then -g else 1) * (if maj3b c (b ^^ a ^^ d) e then -g else 1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [maj3b]

/-- All four 2-step compositions of `maj3` weights in `structurableDefect` equal `weight5`. -/
theorem weight_maj3_pairs_eq {R : Type u} [CommRing R] (γ : ℕ → R) :
    ∀ {k : ℕ} (x y z w u : BitVec k),
      ParamTower.weight γ k (maj3 z w (x ^^^ y ^^^ u)) * ParamTower.weight γ k (maj3 x y u) =
        weight5 γ x y z w u ∧
      ParamTower.weight γ k (maj3 x y z) * ParamTower.weight γ k (maj3 (x ^^^ y ^^^ z) w u) =
        weight5 γ x y z w u ∧
      ParamTower.weight γ k (maj3 y x w) * ParamTower.weight γ k (maj3 z (y ^^^ x ^^^ w) u) =
        weight5 γ x y z w u
  | 0, x, y, z, w, u => by
    simp only [weight5, ParamTower.weight, mul_one, and_self]
  | k + 1, x, y, z, w, u => by
    have ih := weight_maj3_pairs_eq γ (x.setWidth k) (y.setWidth k) (z.setWidth k)
      (w.setWidth k) (u.setWidth k)
    have hbit := weight5_bit_step (γ k) x.msb y.msb z.msb w.msb u.msb
    simp only [weight5] at ih ⊢
    rw [weight_step γ (maj3 z w (x ^^^ y ^^^ u)), weight_step γ (maj3 x y u),
      weight_step γ (maj3 x y (z ^^^ w ^^^ u)), weight_step γ (maj3 z w u),
      weight_step γ (maj3 x y z), weight_step γ (maj3 (x ^^^ y ^^^ z) w u),
      weight_step γ (maj3 y x w), weight_step γ (maj3 z (y ^^^ x ^^^ w) u)]
    simp only [maj3_msb, maj3_setWidth, BitVec.msb_xor, BitVec.setWidth_xor]
    refine ⟨?_, ?_, ?_⟩
    · calc _ = ((if maj3b z.msb w.msb (x.msb ^^ y.msb ^^ u.msb) then -γ k else 1) *
            (if maj3b x.msb y.msb u.msb then -γ k else 1)) *
            (ParamTower.weight γ k (maj3 (z.setWidth k) (w.setWidth k)
              (x.setWidth k ^^^ y.setWidth k ^^^ u.setWidth k)) *
            ParamTower.weight γ k (maj3 (x.setWidth k) (y.setWidth k) (u.setWidth k))) := by ring
        _ = _ := by rw [← hbit.1, ih.1]; ring
    · calc _ = ((if maj3b x.msb y.msb z.msb then -γ k else 1) *
            (if maj3b (x.msb ^^ y.msb ^^ z.msb) w.msb u.msb then -γ k else 1)) *
            (ParamTower.weight γ k (maj3 (x.setWidth k) (y.setWidth k) (z.setWidth k)) *
            ParamTower.weight γ k (maj3 (x.setWidth k ^^^ y.setWidth k ^^^ z.setWidth k)
              (w.setWidth k) (u.setWidth k))) := by ring
        _ = _ := by rw [← hbit.2.1, ih.2.1]; ring
    · calc _ = ((if maj3b y.msb x.msb w.msb then -γ k else 1) *
            (if maj3b z.msb (y.msb ^^ x.msb ^^ w.msb) u.msb then -γ k else 1)) *
            (ParamTower.weight γ k (maj3 (y.setWidth k) (x.setWidth k) (w.setWidth k)) *
            ParamTower.weight γ k (maj3 (z.setWidth k)
              (y.setWidth k ^^^ x.setWidth k ^^^ w.setWidth k) (u.setWidth k))) := by ring
        _ = _ := by rw [← hbit.2.2, ih.2.2]; ring

/-- Conjugation sign of basis unit `e q`: `+1` at `0#k` and `-1` otherwise. -/
def starSign (k : ℕ) (q : BitVec k) : ℤ :=
  if q = 0#k then 1 else -1

/-- The three basis signs of the three terms of `structurableV (e p) (e q) (e r)`. -/
def tripleSign (k : ℕ) (p q r : BitVec k) : Fin 3 → ℤ
  | ⟨0, _⟩ => starSign k q * Tower.sign k p q * Tower.sign k (p ^^^ q) r
  | ⟨1, _⟩ => starSign k q * Tower.sign k r q * Tower.sign k (r ^^^ q) p
  | ⟨2, _⟩ => starSign k p * Tower.sign k r p * Tower.sign k (r ^^^ p) q

/-- The signature `J_3 = diag(1, 1, -1)` matching `a + b - c` in `structurableV`. -/
def j3Sign : Fin 3 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- Single-factor integer `V`-coefficient `v(p, q, r)` matching `TensorAlgebra::v_coefficient`. -/
def vCoeff (k : ℕ) (p q r : BitVec k) : ℤ :=
  tripleSign k p q r 0 + tripleSign k p q r 1 - tripleSign k p q r 2

/-- Tensor-product integer `V`-coefficient matching `TensorAlgebra::new(i, j).v_coefficient`. -/
def vTensorCoeff (i j : ℕ) (p₁ q₁ r₁ : BitVec i) (p₂ q₂ r₂ : BitVec j) : ℤ :=
  ∑ a : Fin 3, j3Sign a * tripleSign i p₁ q₁ r₁ a * tripleSign j p₂ q₂ r₂ a

/-- The 36 single-factor product signs of the four blocks of `structurableDefect`. -/
def factor36 (k : ℕ) (x y z w u : BitVec k) (idx : Fin 36) : ℤ :=
  let blk := idx.val / 9
  let a : Fin 3 := ⟨(idx.val % 9) / 3, by omega⟩
  let b : Fin 3 := ⟨idx.val % 3, by omega⟩
  match blk with
  | 0 => tripleSign k x y (z ^^^ w ^^^ u) a * tripleSign k z w u b
  | 1 => tripleSign k z w (x ^^^ y ^^^ u) a * tripleSign k x y u b
  | 2 => tripleSign k x y z a * tripleSign k (x ^^^ y ^^^ z) w u b
  | _ => tripleSign k y x w a * tripleSign k z (y ^^^ x ^^^ w) u b

/-- Diagonal metric `M_36 = diag(1, -1, -1, 1) ⊗ J_3 ⊗ J_3` of the tensor Allison defect. -/
def m36Sign (idx : Fin 36) : ℤ :=
  let blk := idx.val / 9
  let a : Fin 3 := ⟨(idx.val % 9) / 3, by omega⟩
  let b : Fin 3 := ⟨idx.val % 3, by omega⟩
  let bsign : ℤ := match blk with | 0 => 1 | 1 => -1 | 2 => -1 | _ => 1
  bsign * j3Sign a * j3Sign b

/-- Integer coefficient of `structurableDefect` on pure basis tensors of `A_i ⊗ A_j`. -/
def intTensorDefect (i j : ℕ) (x₁ y₁ z₁ w₁ u₁ : BitVec i) (x₂ y₂ z₂ w₂ u₂ : BitVec j) : ℤ :=
  vTensorCoeff i j x₁ y₁ (z₁ ^^^ w₁ ^^^ u₁) x₂ y₂ (z₂ ^^^ w₂ ^^^ u₂) *
      vTensorCoeff i j z₁ w₁ u₁ z₂ w₂ u₂ -
    vTensorCoeff i j z₁ w₁ (x₁ ^^^ y₁ ^^^ u₁) z₂ w₂ (x₂ ^^^ y₂ ^^^ u₂) *
      vTensorCoeff i j x₁ y₁ u₁ x₂ y₂ u₂ -
    (vTensorCoeff i j x₁ y₁ z₁ x₂ y₂ z₂ *
        vTensorCoeff i j (x₁ ^^^ y₁ ^^^ z₁) w₁ u₁ (x₂ ^^^ y₂ ^^^ z₂) w₂ u₂ -
      vTensorCoeff i j y₁ x₁ w₁ y₂ x₂ w₂ *
        vTensorCoeff i j z₁ (y₁ ^^^ x₁ ^^^ w₁) u₁ z₂ (y₂ ^^^ x₂ ^^^ w₂) u₂)

private def fin433EquivFin36 : Fin 4 × Fin 3 × Fin 3 ≃ Fin 36 where
  toFun p := ⟨p.1.val * 9 + p.2.1.val * 3 + p.2.2.val, by omega⟩
  invFun idx := (⟨idx.val / 9, by omega⟩, ⟨(idx.val % 9) / 3, by omega⟩, ⟨idx.val % 3, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨b, hb⟩, ⟨a, ha⟩, ⟨c, hc⟩⟩
    ext <;> dsimp only <;> omega
  right_inv idx := by
    ext
    dsimp only
    omega

private theorem fin433_val_div (blk : Fin 4) (a b : Fin 3) :
    (fin433EquivFin36 (blk, a, b)).val / 9 = blk.val := by
  change (blk.val * 9 + a.val * 3 + b.val) / 9 = blk.val
  omega

private theorem fin433_val_mod_div (blk : Fin 4) (a b : Fin 3) :
    ((fin433EquivFin36 (blk, a, b)).val % 9) / 3 = a.val := by
  change ((blk.val * 9 + a.val * 3 + b.val) % 9) / 3 = a.val
  omega

private theorem fin433_val_mod (blk : Fin 4) (a b : Fin 3) :
    (fin433EquivFin36 (blk, a, b)).val % 3 = b.val := by
  change (blk.val * 9 + a.val * 3 + b.val) % 3 = b.val
  omega

private theorem factor36_fin433 (k : ℕ) (x y z w u : BitVec k) (blk : Fin 4) (a b : Fin 3) :
    factor36 k x y z w u (fin433EquivFin36 (blk, a, b)) =
      match blk.val with
      | 0 => tripleSign k x y (z ^^^ w ^^^ u) a * tripleSign k z w u b
      | 1 => tripleSign k z w (x ^^^ y ^^^ u) a * tripleSign k x y u b
      | 2 => tripleSign k x y z a * tripleSign k (x ^^^ y ^^^ z) w u b
      | _ => tripleSign k y x w a * tripleSign k z (y ^^^ x ^^^ w) u b := by
  have ha : (⟨((fin433EquivFin36 (blk, a, b)).val % 9) / 3, by omega⟩ : Fin 3) = a :=
    Fin.ext (fin433_val_mod_div blk a b)
  have hb : (⟨(fin433EquivFin36 (blk, a, b)).val % 3, by omega⟩ : Fin 3) = b :=
    Fin.ext (fin433_val_mod blk a b)
  simp only [factor36, fin433_val_div, ha, hb]

private theorem m36Sign_fin433 (blk : Fin 4) (a b : Fin 3) :
    m36Sign (fin433EquivFin36 (blk, a, b)) =
      (match blk.val with | 0 => (1 : ℤ) | 1 => -1 | 2 => -1 | _ => 1) *
        j3Sign a * j3Sign b := by
  have ha : (⟨((fin433EquivFin36 (blk, a, b)).val % 9) / 3, by omega⟩ : Fin 3) = a :=
    Fin.ext (fin433_val_mod_div blk a b)
  have hb : (⟨(fin433EquivFin36 (blk, a, b)).val % 3, by omega⟩ : Fin 3) = b :=
    Fin.ext (fin433_val_mod blk a b)
  simp only [m36Sign, fin433_val_div, ha, hb]

/-- The 36-term bilinear expansion of `intTensorDefect` through `m36Sign` and `factor36`. -/
theorem intTensorDefect_eq_sum_factor36 (i j : ℕ)
    (x₁ y₁ z₁ w₁ u₁ : BitVec i) (x₂ y₂ z₂ w₂ u₂ : BitVec j) :
    intTensorDefect i j x₁ y₁ z₁ w₁ u₁ x₂ y₂ z₂ w₂ u₂ =
      ∑ idx : Fin 36, m36Sign idx *
        factor36 i x₁ y₁ z₁ w₁ u₁ idx * factor36 j x₂ y₂ z₂ w₂ u₂ idx := by
  rw [← Fintype.sum_equiv fin433EquivFin36
    (fun p => m36Sign (fin433EquivFin36 p) *
      factor36 i x₁ y₁ z₁ w₁ u₁ (fin433EquivFin36 p) *
      factor36 j x₂ y₂ z₂ w₂ u₂ (fin433EquivFin36 p))
    (fun idx => m36Sign idx * factor36 i x₁ y₁ z₁ w₁ u₁ idx * factor36 j x₂ y₂ z₂ w₂ u₂ idx)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [Fintype.sum_prod_type, m36Sign_fin433, factor36_fin433, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, h3, intTensorDefect,
    vTensorCoeff, j3Sign]
  ring

/-- The 17 unimodular RREF pivot column indices of the octonion 36-sign space. -/
def pivots17Nat : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 12
  | 12 => 13 | 13 => 19 | 14 => 21 | 15 => 22 | _ => 23

/-- The 17 unimodular RREF pivot columns of the octonion 36-sign space. -/
def pivots17 (s : Fin 17) : Fin 36 :=
  Fin.ofNat 36 (pivots17Nat s.val)

/-- Unimodular `17 × 36` integer RREF basis matrix `B` indexed on `ℕ`. -/
def basisBNat (s r : ℕ) : ℤ :=
  match r with
  | 0 => match s with | 0 => 1 | _ => 0
  | 1 => match s with | 1 => 1 | _ => 0
  | 2 => match s with | 2 => 1 | _ => 0
  | 3 => match s with | 3 => 1 | _ => 0
  | 4 => match s with | 4 => 1 | _ => 0
  | 5 => match s with | 5 => 1 | _ => 0
  | 6 => match s with | 6 => 1 | _ => 0
  | 7 => match s with | 7 => 1 | _ => 0
  | 8 => match s with | 8 => 1 | _ => 0
  | 9 => match s with | 9 => 1 | _ => 0
  | 10 => match s with | 10 => 1 | _ => 0
  | 11 => match s with | 3 => 1 | 6 => 1 | 10 => -1 | _ => 0
  | 12 => match s with | 11 => 1 | _ => 0
  | 13 => match s with | 12 => 1 | _ => 0
  | 14 => match s with | 4 => 1 | 7 => 1 | 12 => -1 | _ => 0
  | 15 => match s with | 1 => 1 | 2 => 1 | 11 => -1 | _ => 0
  | 16 => match s with | 4 => 1 | 5 => 1 | 12 => -1 | _ => 0
  | 17 => match s with | 4 => -1 | 8 => 1 | 12 => 1 | _ => 0
  | 18 => match s with | 0 => 1 | 1 => 1 | 11 => -1 | _ => 0
  | 19 => match s with | 13 => 1 | _ => 0
  | 20 => match s with
    | 0 => 1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => 1 | 5 => 1 | 6 => -1 | 7 => 1
    | 8 => 1 | 9 => 1 | 13 => -1 | _ => 0
  | 21 => match s with | 14 => 1 | _ => 0
  | 22 => match s with | 15 => 1 | _ => 0
  | 23 => match s with | 16 => 1 | _ => 0
  | 24 => match s with | 3 => 1 | 6 => 1 | 14 => -1 | _ => 0
  | 25 => match s with | 4 => 1 | 7 => 1 | 15 => -1 | _ => 0
  | 26 => match s with | 5 => 1 | 8 => 1 | 16 => -1 | _ => 0
  | 27 => match s with | 1 => -1 | 9 => 1 | 11 => 1 | _ => 0
  | 28 => match s with | 1 => 1 | 11 => -1 | 13 => 1 | _ => 0
  | 29 => match s with
    | 0 => 1 | 1 => -2 | 2 => -1 | 3 => -1 | 4 => 1 | 5 => 1 | 6 => -1 | 7 => 1
    | 8 => 1 | 9 => 1 | 11 => 1 | 13 => -1 | _ => 0
  | 30 => match s with | 1 => 1 | 3 => -1 | 10 => 1 | 11 => -1 | 14 => 1 | _ => 0
  | 31 => match s with | 1 => -1 | 4 => -1 | 11 => 1 | 12 => 1 | 15 => 1 | _ => 0
  | 32 => match s with | 1 => 1 | 4 => 1 | 11 => -1 | 12 => -1 | 16 => 1 | _ => 0
  | 33 => match s with | 1 => -1 | 3 => 2 | 6 => 1 | 10 => -1 | 11 => 1 | 14 => -1 | _ => 0
  | 34 => match s with
    | 1 => 1 | 4 => 2 | 7 => 1 | 11 => -1 | 12 => -1 | 15 => -1 | _ => 0
  | _ => match s with
    | 1 => -1 | 4 => -1 | 5 => 1 | 8 => 1 | 11 => 1 | 12 => 1 | 16 => -1 | _ => 0

/-- Unimodular `17 × 36` integer RREF basis matrix `B` of the octonion 36-sign sublattice. -/
def basisB (s : Fin 17) (r : Fin 36) : ℤ :=
  basisBNat s.val r.val

/-- The 17-dimensional row space of `basisB` is totally isotropic for `m36Sign`: `B M_36 Bᵀ = 0`
(`17 × 17 = 289` inner products; measured kernel check `0.82 s` in Lean 4.38.0-rc2). -/
theorem basisB_isotropic :
    ∀ s t : Fin 17, (∑ r : Fin 36, m36Sign r * basisB s r * basisB t r) = 0 := by
  decide +kernel

/-- Flat 8-constructor octonion index enum for fast kernel reduction with zero `Nat`/`BitVec`
overhead inside the 32,768-tuple verification. -/
private inductive Oct | o0 | o1 | o2 | o3 | o4 | o5 | o6 | o7
  deriving DecidableEq

private def Oct.ofBitVec (p : BitVec 3) : Oct :=
  match p.toNat with
  | 0 => .o0 | 1 => .o1 | 2 => .o2 | 3 => .o3
  | 4 => .o4 | 5 => .o5 | 6 => .o6 | _ => .o7

private def octXor : Oct → Oct → Oct
  | .o0, q => q
  | p, .o0 => p
  | .o1, .o1 => .o0 | .o1, .o2 => .o3 | .o1, .o3 => .o2 | .o1, .o4 => .o5
  | .o1, .o5 => .o4 | .o1, .o6 => .o7 | .o1, .o7 => .o6
  | .o2, .o1 => .o3 | .o2, .o2 => .o0 | .o2, .o3 => .o1 | .o2, .o4 => .o6
  | .o2, .o5 => .o7 | .o2, .o6 => .o4 | .o2, .o7 => .o5
  | .o3, .o1 => .o2 | .o3, .o2 => .o1 | .o3, .o3 => .o0 | .o3, .o4 => .o7
  | .o3, .o5 => .o6 | .o3, .o6 => .o5 | .o3, .o7 => .o4
  | .o4, .o1 => .o5 | .o4, .o2 => .o6 | .o4, .o3 => .o7 | .o4, .o4 => .o0
  | .o4, .o5 => .o1 | .o4, .o6 => .o2 | .o4, .o7 => .o3
  | .o5, .o1 => .o4 | .o5, .o2 => .o7 | .o5, .o3 => .o6 | .o5, .o4 => .o1
  | .o5, .o5 => .o0 | .o5, .o6 => .o3 | .o5, .o7 => .o2
  | .o6, .o1 => .o7 | .o6, .o2 => .o4 | .o6, .o3 => .o5 | .o6, .o4 => .o2
  | .o6, .o5 => .o3 | .o6, .o6 => .o0 | .o6, .o7 => .o1
  | .o7, .o1 => .o6 | .o7, .o2 => .o5 | .o7, .o3 => .o4 | .o7, .o4 => .o3
  | .o7, .o5 => .o2 | .o7, .o6 => .o1 | .o7, .o7 => .o0

private def octNeg : Oct → Oct → Bool
  | .o1, .o1 | .o1, .o3 | .o1, .o5 | .o1, .o6 => true
  | .o2, .o1 | .o2, .o2 | .o2, .o6 | .o2, .o7 => true
  | .o3, .o2 | .o3, .o3 | .o3, .o5 | .o3, .o7 => true
  | .o4, .o1 | .o4, .o2 | .o4, .o3 | .o4, .o4 => true
  | .o5, .o2 | .o5, .o4 | .o5, .o5 | .o5, .o6 => true
  | .o6, .o3 | .o6, .o4 | .o6, .o6 | .o6, .o7 => true
  | .o7, .o1 | .o7, .o4 | .o7, .o5 | .o7, .o7 => true
  | _, _ => false

private def octStarNeg : Oct → Bool
  | .o0 => false
  | _ => true

private def b2z : Bool → ℤ
  | true => -1
  | false => 1

private theorem b2z_xor (a b : Bool) : b2z (a ^^ b) = b2z a * b2z b := by
  cases a <;> cases b <;> rfl

private theorem octXor_ofBitVec :
    ∀ p q : BitVec 3, octXor (Oct.ofBitVec p) (Oct.ofBitVec q) = Oct.ofBitVec (p ^^^ q) := by
  decide

private theorem b2z_octNeg_ofBitVec :
    ∀ p q : BitVec 3, b2z (octNeg (Oct.ofBitVec p) (Oct.ofBitVec q)) = Tower.sign 3 p q := by
  decide

private theorem b2z_octStarNeg_ofBitVec :
    ∀ p : BitVec 3, b2z (octStarNeg (Oct.ofBitVec p)) = starSign 3 p := by
  decide

private def octT0 (p q r : Oct) : Bool :=
  octStarNeg q ^^ octNeg p q ^^ octNeg (octXor p q) r

private def octT1 (p q r : Oct) : Bool :=
  octStarNeg q ^^ octNeg r q ^^ octNeg (octXor r q) p

private def octT2 (p q r : Oct) : Bool :=
  octStarNeg p ^^ octNeg r p ^^ octNeg (octXor r p) q

private theorem b2z_octT0 (p q r : BitVec 3) :
    b2z (octT0 (Oct.ofBitVec p) (Oct.ofBitVec q) (Oct.ofBitVec r)) = tripleSign 3 p q r 0 := by
  simp only [octT0, b2z_xor, octXor_ofBitVec, b2z_octNeg_ofBitVec, b2z_octStarNeg_ofBitVec,
    tripleSign]

private theorem b2z_octT1 (p q r : BitVec 3) :
    b2z (octT1 (Oct.ofBitVec p) (Oct.ofBitVec q) (Oct.ofBitVec r)) = tripleSign 3 p q r 1 := by
  simp only [octT1, b2z_xor, octXor_ofBitVec, b2z_octNeg_ofBitVec, b2z_octStarNeg_ofBitVec,
    tripleSign]

private theorem b2z_octT2 (p q r : BitVec 3) :
    b2z (octT2 (Oct.ofBitVec p) (Oct.ofBitVec q) (Oct.ofBitVec r)) = tripleSign 3 p q r 2 := by
  simp only [octT2, b2z_xor, octXor_ofBitVec, b2z_octNeg_ofBitVec, b2z_octStarNeg_ofBitVec,
    tripleSign]

/-- Single-pass Boolean check of all 19 non-pivot relations on one `Oct` 5-tuple, computing each
of the 8 triple signs once. -/
private def check19Oct (x y z w u : Oct) : Bool :=
  let zwu := octXor (octXor z w) u
  let xyu := octXor (octXor x y) u
  let xyz := octXor (octXor x y) z
  let yxw := octXor (octXor y x) w
  let a00 := octT0 x y zwu; let a01 := octT1 x y zwu; let a02 := octT2 x y zwu
  let b00 := octT0 z w u; let b01 := octT1 z w u; let b02 := octT2 z w u
  let a10 := octT0 z w xyu; let a11 := octT1 z w xyu; let a12 := octT2 z w xyu
  let b10 := octT0 x y u; let b11 := octT1 x y u; let b12 := octT2 x y u
  let a20 := octT0 x y z; let a21 := octT1 x y z; let a22 := octT2 x y z
  let b20 := octT0 xyz w u; let b21 := octT1 xyz w u; let b22 := octT2 xyz w u
  let a30 := octT0 y x w; let a31 := octT1 y x w; let a32 := octT2 y x w
  let b30 := octT0 z yxw u; let b31 := octT1 z yxw u; let b32 := octT2 z yxw u
  let f0 := b2z (a00 ^^ b00); let f1 := b2z (a00 ^^ b01); let f2 := b2z (a00 ^^ b02)
  let f3 := b2z (a01 ^^ b00); let f4 := b2z (a01 ^^ b01); let f5 := b2z (a01 ^^ b02)
  let f6 := b2z (a02 ^^ b00); let f7 := b2z (a02 ^^ b01); let f8 := b2z (a02 ^^ b02)
  let f9 := b2z (a10 ^^ b10); let f10 := b2z (a10 ^^ b11); let f11 := b2z (a10 ^^ b12)
  let f12 := b2z (a11 ^^ b10); let f13 := b2z (a11 ^^ b11); let f14 := b2z (a11 ^^ b12)
  let f15 := b2z (a12 ^^ b10); let f16 := b2z (a12 ^^ b11); let f17 := b2z (a12 ^^ b12)
  let f18 := b2z (a20 ^^ b20); let f19 := b2z (a20 ^^ b21); let f20 := b2z (a20 ^^ b22)
  let f21 := b2z (a21 ^^ b20); let f22 := b2z (a21 ^^ b21); let f23 := b2z (a21 ^^ b22)
  let f24 := b2z (a22 ^^ b20); let f25 := b2z (a22 ^^ b21); let f26 := b2z (a22 ^^ b22)
  let f27 := b2z (a30 ^^ b30); let f28 := b2z (a30 ^^ b31); let f29 := b2z (a30 ^^ b32)
  let f30 := b2z (a31 ^^ b30); let f31 := b2z (a31 ^^ b31); let f32 := b2z (a31 ^^ b32)
  let f33 := b2z (a32 ^^ b30); let f34 := b2z (a32 ^^ b31); let f35 := b2z (a32 ^^ b32)
  (f11 == f3 + f6 - f10) &&
  (f14 == f4 + f7 - f13) &&
  (f15 == f1 + f2 - f12) &&
  (f16 == f4 + f5 - f13) &&
  (f17 == -f4 + f8 + f13) &&
  (f18 == f0 + f1 - f12) &&
  (f20 == f0 - f1 - f2 - f3 + f4 + f5 - f6 + f7 + f8 + f9 - f19) &&
  (f24 == f3 + f6 - f21) &&
  (f25 == f4 + f7 - f22) &&
  (f26 == f5 + f8 - f23) &&
  (f27 == -f1 + f9 + f12) &&
  (f28 == f1 - f12 + f19) &&
  (f29 == f0 - 2 * f1 - f2 - f3 + f4 + f5 - f6 + f7 + f8 + f9 + f12 - f19) &&
  (f30 == f1 - f3 + f10 - f12 + f21) &&
  (f31 == -f1 - f4 + f12 + f13 + f22) &&
  (f32 == f1 + f4 - f12 - f13 + f23) &&
  (f33 == -f1 + 2 * f3 + f6 - f10 + f12 - f21) &&
  (f34 == f1 + 2 * f4 + f7 - f12 - f13 - f22) &&
  (f35 == -f1 - f4 + f5 + f8 + f12 + f13 - f23)

private def octAll (P : Oct → Bool) : Bool :=
  P .o0 && P .o1 && P .o2 && P .o3 && P .o4 && P .o5 && P .o6 && P .o7

private theorem octAll_spec {P : Oct → Bool} (h : octAll P = true) (q : Oct) : P q = true := by
  simp only [octAll, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  cases q <;> assumption

private def check19Slice (x : Oct) : Bool :=
  octAll fun y => octAll fun z => octAll fun w => octAll fun u => check19Oct x y z w u

/-- `Oct` slice `x = o0`: `4,096` 5-tuples (`32,768` across `check19_o0`..`check19_o7`;
measured combined kernel replay `154 s`, `~19 s` per slice, in Lean 4.38.0-rc2). -/
private theorem check19_o0 : check19Slice .o0 = true := by decide +kernel
/-- `Oct` slice `x = o1` (`4,096` 5-tuples; `~19 s` kernel check in Lean 4.38.0-rc2). -/
private theorem check19_o1 : check19Slice .o1 = true := by decide +kernel
/-- `Oct` slice `x = o2` (`4,096` 5-tuples; `~19 s` kernel check in Lean 4.38.0-rc2). -/
private theorem check19_o2 : check19Slice .o2 = true := by decide +kernel
/-- `Oct` slice `x = o3` (`4,096` 5-tuples; `~19 s` kernel check in Lean 4.38.0-rc2). -/
private theorem check19_o3 : check19Slice .o3 = true := by decide +kernel
/-- `Oct` slice `x = o4` (`4,096` 5-tuples; `~19 s` kernel check in Lean 4.38.0-rc2). -/
private theorem check19_o4 : check19Slice .o4 = true := by decide +kernel
/-- `Oct` slice `x = o5` (`4,096` 5-tuples; `~19 s` kernel check in Lean 4.38.0-rc2). -/
private theorem check19_o5 : check19Slice .o5 = true := by decide +kernel
/-- `Oct` slice `x = o6` (`4,096` 5-tuples; `~19 s` kernel check in Lean 4.38.0-rc2). -/
private theorem check19_o6 : check19Slice .o6 = true := by decide +kernel
/-- `Oct` slice `x = o7` (`4,096` 5-tuples; `~19 s` kernel check in Lean 4.38.0-rc2). -/
private theorem check19_o7 : check19Slice .o7 = true := by decide +kernel

private theorem check19Oct_all (x y z w u : Oct) : check19Oct x y z w u = true := by
  have hx : check19Slice x = true := by
    cases x
    · exact check19_o0
    · exact check19_o1
    · exact check19_o2
    · exact check19_o3
    · exact check19_o4
    · exact check19_o5
    · exact check19_o6
    · exact check19_o7
  exact octAll_spec (octAll_spec (octAll_spec (octAll_spec hx y) z) w) u

private theorem sum_fin17_nat (F : ℕ → ℤ) :
    (∑ s : Fin 17, F s.val) =
      F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 +
      F 9 + F 10 + F 11 + F 12 + F 13 + F 14 + F 15 + F 16 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

private theorem vec36_q0 (g : ℕ → ℤ) {r : ℕ} (hr : r < 9) :
    g r = ∑ s : Fin 17, g (pivots17Nat s.val) * basisBNat s.val r := by
  rw [sum_fin17_nat (fun s => g (pivots17Nat s) * basisBNat s r)]
  simp only [pivots17Nat]
  interval_cases r <;> simp only [basisBNat] <;> omega

private theorem vec36_q1 (g : ℕ → ℤ)
    (h11 : g 11 = g 3 + g 6 - g 10)
    (h14 : g 14 = g 4 + g 7 - g 13)
    (h15 : g 15 = g 1 + g 2 - g 12)
    (h16 : g 16 = g 4 + g 5 - g 13)
    (h17 : g 17 = -g 4 + g 8 + g 13)
    {r : ℕ} (hlo : 9 ≤ r) (hhi : r < 18) :
    g r = ∑ s : Fin 17, g (pivots17Nat s.val) * basisBNat s.val r := by
  rw [sum_fin17_nat (fun s => g (pivots17Nat s) * basisBNat s r)]
  simp only [pivots17Nat]
  interval_cases r <;> simp only [basisBNat] <;> omega

private theorem vec36_q2 (g : ℕ → ℤ)
    (h18 : g 18 = g 0 + g 1 - g 12)
    (h20 : g 20 = g 0 - g 1 - g 2 - g 3 + g 4 + g 5 - g 6 + g 7 + g 8 + g 9 - g 19)
    (h24 : g 24 = g 3 + g 6 - g 21)
    (h25 : g 25 = g 4 + g 7 - g 22)
    (h26 : g 26 = g 5 + g 8 - g 23)
    {r : ℕ} (hlo : 18 ≤ r) (hhi : r < 27) :
    g r = ∑ s : Fin 17, g (pivots17Nat s.val) * basisBNat s.val r := by
  rw [sum_fin17_nat (fun s => g (pivots17Nat s) * basisBNat s r)]
  simp only [pivots17Nat]
  interval_cases r <;> simp only [basisBNat] <;> omega

private theorem vec36_q3 (g : ℕ → ℤ)
    (h27 : g 27 = -g 1 + g 9 + g 12)
    (h28 : g 28 = g 1 - g 12 + g 19)
    (h29 : g 29 = g 0 - 2 * g 1 - g 2 - g 3 + g 4 + g 5 - g 6 + g 7 + g 8 + g 9 + g 12 - g 19)
    (h30 : g 30 = g 1 - g 3 + g 10 - g 12 + g 21)
    (h31 : g 31 = -g 1 - g 4 + g 12 + g 13 + g 22)
    (h32 : g 32 = g 1 + g 4 - g 12 - g 13 + g 23)
    (h33 : g 33 = -g 1 + 2 * g 3 + g 6 - g 10 + g 12 - g 21)
    (h34 : g 34 = g 1 + 2 * g 4 + g 7 - g 12 - g 13 - g 22)
    (h35 : g 35 = -g 1 - g 4 + g 5 + g 8 + g 12 + g 13 - g 23)
    {r : ℕ} (hlo : 27 ≤ r) (hhi : r < 36) :
    g r = ∑ s : Fin 17, g (pivots17Nat s.val) * basisBNat s.val r := by
  rw [sum_fin17_nat (fun s => g (pivots17Nat s) * basisBNat s r)]
  simp only [pivots17Nat]
  interval_cases r <;> simp only [basisBNat] <;> omega

private theorem vec36_nat_eq_sum_pivots (g : ℕ → ℤ)
    (h11 : g 11 = g 3 + g 6 - g 10)
    (h14 : g 14 = g 4 + g 7 - g 13)
    (h15 : g 15 = g 1 + g 2 - g 12)
    (h16 : g 16 = g 4 + g 5 - g 13)
    (h17 : g 17 = -g 4 + g 8 + g 13)
    (h18 : g 18 = g 0 + g 1 - g 12)
    (h20 : g 20 = g 0 - g 1 - g 2 - g 3 + g 4 + g 5 - g 6 + g 7 + g 8 + g 9 - g 19)
    (h24 : g 24 = g 3 + g 6 - g 21)
    (h25 : g 25 = g 4 + g 7 - g 22)
    (h26 : g 26 = g 5 + g 8 - g 23)
    (h27 : g 27 = -g 1 + g 9 + g 12)
    (h28 : g 28 = g 1 - g 12 + g 19)
    (h29 : g 29 = g 0 - 2 * g 1 - g 2 - g 3 + g 4 + g 5 - g 6 + g 7 + g 8 + g 9 + g 12 - g 19)
    (h30 : g 30 = g 1 - g 3 + g 10 - g 12 + g 21)
    (h31 : g 31 = -g 1 - g 4 + g 12 + g 13 + g 22)
    (h32 : g 32 = g 1 + g 4 - g 12 - g 13 + g 23)
    (h33 : g 33 = -g 1 + 2 * g 3 + g 6 - g 10 + g 12 - g 21)
    (h34 : g 34 = g 1 + 2 * g 4 + g 7 - g 12 - g 13 - g 22)
    (h35 : g 35 = -g 1 - g 4 + g 5 + g 8 + g 12 + g 13 - g 23)
    {r : ℕ} (hr : r < 36) :
    g r = ∑ s : Fin 17, g (pivots17Nat s.val) * basisBNat s.val r := by
  by_cases h1 : r < 9
  · exact vec36_q0 g h1
  · by_cases h2 : r < 18
    · exact vec36_q1 g h11 h14 h15 h16 h17 (by omega) h2
    · by_cases h3 : r < 27
      · exact vec36_q2 g h18 h20 h24 h25 h26 (by omega) h3
      · exact vec36_q3 g h27 h28 h29 h30 h31 h32 h33 h34 h35 (by omega) hr

private theorem fin36_ofNat_val (r : Fin 36) : Fin.ofNat 36 r.val = r :=
  Fin.ext (Nat.mod_eq_of_lt r.isLt)

/-- Every octonion 36-sign vector lies in the 17-dimensional row space of `basisB`. -/
theorem factor36_eq_sum_pivots (x y z w u : BitVec 3) (r : Fin 36) :
    factor36 3 x y z w u r = ∑ s : Fin 17, factor36 3 x y z w u (pivots17 s) * basisB s r := by
  have hc := check19Oct_all (Oct.ofBitVec x) (Oct.ofBitVec y) (Oct.ofBitVec z)
    (Oct.ofBitVec w) (Oct.ofBitVec u)
  simp only [check19Oct, Bool.and_eq_true, beq_iff_eq, b2z_xor, octXor_ofBitVec,
    b2z_octT0, b2z_octT1, b2z_octT2] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h11, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h20⟩, h24⟩, h25⟩, h26⟩,
    h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩, h35⟩
  conv_lhs => rw [← fin36_ofNat_val r]
  exact vec36_nat_eq_sum_pivots (fun n => factor36 3 x y z w u (Fin.ofNat 36 n))
    h11 h14 h15 h16 h17 h18 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 r.isLt

/-- Embedding `BitVec i` into `BitVec 3` for `i ≤ 3` preserves `Tower.sign`, `starSign`, and XOR. -/
private theorem sign_setWidth_three {i : ℕ} (hi : i ≤ 3) :
    ∀ p q : BitVec i, Tower.sign 3 (p.setWidth 3) (q.setWidth 3) = Tower.sign i p q := by
  interval_cases i <;> decide

private theorem starSign_setWidth_three {i : ℕ} (hi : i ≤ 3) :
    ∀ p : BitVec i, starSign 3 (p.setWidth 3) = starSign i p := by
  interval_cases i <;> decide

private theorem setWidth_xor_three {i : ℕ} (hi : i ≤ 3) :
    ∀ p q : BitVec i, (p ^^^ q).setWidth 3 = p.setWidth 3 ^^^ q.setWidth 3 := by
  interval_cases i <;> decide

private theorem factor36_embed3 {i : ℕ} (hi : i ≤ 3) (x y z w u : BitVec i) (idx : Fin 36) :
    factor36 i x y z w u idx =
      factor36 3 (x.setWidth 3) (y.setWidth 3) (z.setWidth 3)
        (w.setWidth 3) (u.setWidth 3) idx := by
  have ht : ∀ p q r : BitVec i, ∀ a : Fin 3,
      tripleSign i p q r a = tripleSign 3 (p.setWidth 3) (q.setWidth 3) (r.setWidth 3) a := by
    intro p q r a
    fin_cases a <;>
      simp only [tripleSign, ← setWidth_xor_three hi, sign_setWidth_three hi,
        starSign_setWidth_three hi]
  simp only [factor36, ← setWidth_xor_three hi]
  cases idx.val / 9 <;> simp only [ht]

/-- The integer tensor Allison defect vanishes on every pair of composition levels `i, j ≤ 3`. -/
theorem intTensorDefect_eq_zero {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3)
    (x₁ y₁ z₁ w₁ u₁ : BitVec i) (x₂ y₂ z₂ w₂ u₂ : BitVec j) :
    intTensorDefect i j x₁ y₁ z₁ w₁ u₁ x₂ y₂ z₂ w₂ u₂ = 0 := by
  rw [intTensorDefect_eq_sum_factor36]
  have h1 : ∀ r : Fin 36, factor36 i x₁ y₁ z₁ w₁ u₁ r =
      ∑ s : Fin 17, factor36 3 (x₁.setWidth 3) (y₁.setWidth 3) (z₁.setWidth 3)
        (w₁.setWidth 3) (u₁.setWidth 3) (pivots17 s) * basisB s r := fun r => by
    rw [factor36_embed3 hi, factor36_eq_sum_pivots]
  have h2 : ∀ r : Fin 36, factor36 j x₂ y₂ z₂ w₂ u₂ r =
      ∑ t : Fin 17, factor36 3 (x₂.setWidth 3) (y₂.setWidth 3) (z₂.setWidth 3)
        (w₂.setWidth 3) (u₂.setWidth 3) (pivots17 t) * basisB t r := fun r => by
    rw [factor36_embed3 hj, factor36_eq_sum_pivots]
  set c₁ : Fin 17 → ℤ := fun s =>
    factor36 3 (x₁.setWidth 3) (y₁.setWidth 3) (z₁.setWidth 3)
      (w₁.setWidth 3) (u₁.setWidth 3) (pivots17 s)
  set c₂ : Fin 17 → ℤ := fun t =>
    factor36 3 (x₂.setWidth 3) (y₂.setWidth 3) (z₂.setWidth 3)
      (w₂.setWidth 3) (u₂.setWidth 3) (pivots17 t)
  have hrew : (∑ r : Fin 36, m36Sign r * factor36 i x₁ y₁ z₁ w₁ u₁ r *
        factor36 j x₂ y₂ z₂ w₂ u₂ r) =
      ∑ s : Fin 17, ∑ t : Fin 17, c₁ s * c₂ t *
        (∑ r : Fin 36, m36Sign r * basisB s r * basisB t r) := by
    calc ∑ r : Fin 36, m36Sign r * factor36 i x₁ y₁ z₁ w₁ u₁ r * factor36 j x₂ y₂ z₂ w₂ u₂ r
        = ∑ r : Fin 36, ∑ s : Fin 17, ∑ t : Fin 17,
            c₁ s * c₂ t * (m36Sign r * basisB s r * basisB t r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [h1 r, h2 r, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = ∑ s : Fin 17, ∑ r : Fin 36, ∑ t : Fin 17,
            c₁ s * c₂ t * (m36Sign r * basisB s r * basisB t r) := Finset.sum_comm
      _ = ∑ s : Fin 17, ∑ t : Fin 17, ∑ r : Fin 36,
            c₁ s * c₂ t * (m36Sign r * basisB s r * basisB t r) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s : Fin 17, ∑ t : Fin 17, c₁ s * c₂ t *
            (∑ r : Fin 36, m36Sign r * basisB s r * basisB t r) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
  rw [hrew]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
  rw [basisB_isotropic s t, mul_zero]

/-! ### Lifting `intTensorDefect_eq_zero` to `ParamTower γ₁ i ⊗[R] ParamTower γ₂ j` -/

section TensorLift

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]

instance ParamTower.instStarModule (γ : ℕ → R) (k : ℕ) : StarModule R (ParamTower γ k) :=
  ⟨fun r x => by rw [star_trivial r]; exact ParamTower.star_smul' r x⟩

private theorem ParamTower.star_e_sign (γ : ℕ → R) (k : ℕ) (p : BitVec k) :
    star (ParamTower.e γ k p) = (starSign k p : R) • ParamTower.e γ k p := by
  rw [ParamTower.star_e, starSign]
  split_ifs <;> simp only [Int.cast_one, one_smul, Int.cast_neg, neg_smul]

private theorem ParamTower.e_mul_star_mul (γ : ℕ → R) {k : ℕ} (p q r : BitVec k) :
    (ParamTower.e γ k p * star (ParamTower.e γ k q)) * ParamTower.e γ k r =
      ((tripleSign k p q r 0 : R) * ParamTower.weight γ k (maj3 p q r)) •
        ParamTower.e γ k (p ^^^ q ^^^ r) := by
  rw [ParamTower.star_e_sign, mul_smul_comm, ParamTower.e_mul_e, smul_smul, smul_mul_assoc,
    ParamTower.e_mul_e, smul_smul]
  dsimp only [tripleSign]
  congr 1
  rw [Int.cast_mul, Int.cast_mul, ← ParamTower.weight_mul_weight_xor]
  ring

/-- Closed form of `structurableV` on pure basis tensors of
`ParamTower γ₁ i ⊗[R] ParamTower γ₂ j`. -/
theorem ParamTower.structurableV_tensor_e {i j : ℕ} (γ₁ γ₂ : ℕ → R)
    (p₁ q₁ r₁ : BitVec i) (p₂ q₂ r₂ : BitVec j) :
    structurableV
        (tmul (R := R) (ParamTower.e γ₁ i p₁) (ParamTower.e γ₂ j p₂))
        (tmul (R := R) (ParamTower.e γ₁ i q₁) (ParamTower.e γ₂ j q₂))
        (tmul (R := R) (ParamTower.e γ₁ i r₁) (ParamTower.e γ₂ j r₂)) =
      (ParamTower.weight γ₁ i (maj3 p₁ q₁ r₁) * ParamTower.weight γ₂ j (maj3 p₂ q₂ r₂) *
          (vTensorCoeff i j p₁ q₁ r₁ p₂ q₂ r₂ : R)) •
        tmul (R := R) (ParamTower.e γ₁ i (p₁ ^^^ q₁ ^^^ r₁))
          (ParamTower.e γ₂ j (p₂ ^^^ q₂ ^^^ r₂)) := by
  simp only [structurableV, TensorAlg.star_tmul, TensorAlg.tmul_mul_tmul,
    ParamTower.e_mul_star_mul]
  have h13_1 : r₁ ^^^ q₁ ^^^ p₁ = p₁ ^^^ q₁ ^^^ r₁ := by
    rw [BitVec.xor_comm r₁ q₁, BitVec.xor_assoc, BitVec.xor_comm r₁ p₁, ← BitVec.xor_assoc,
      BitVec.xor_comm q₁ p₁]
  have h13_2 : r₂ ^^^ q₂ ^^^ p₂ = p₂ ^^^ q₂ ^^^ r₂ := by
    rw [BitVec.xor_comm r₂ q₂, BitVec.xor_assoc, BitVec.xor_comm r₂ p₂, ← BitVec.xor_assoc,
      BitVec.xor_comm q₂ p₂]
  have hrot_1 : r₁ ^^^ p₁ ^^^ q₁ = p₁ ^^^ q₁ ^^^ r₁ := by
    rw [BitVec.xor_comm r₁ p₁, BitVec.xor_assoc, BitVec.xor_comm r₁ q₁, ← BitVec.xor_assoc]
  have hrot_2 : r₂ ^^^ p₂ ^^^ q₂ = p₂ ^^^ q₂ ^^^ r₂ := by
    rw [BitVec.xor_comm r₂ p₂, BitVec.xor_assoc, BitVec.xor_comm r₂ q₂, ← BitVec.xor_assoc]
  rw [h13_1, h13_2, hrot_1, hrot_2, maj3_comm_13 p₁ q₁ r₁, maj3_comm_13 p₂ q₂ r₂,
    maj3_rot p₁ q₁ r₁, maj3_rot p₂ q₂ r₂]
  have htm : ∀ (c₁ c₂ : R) (a : ParamTower γ₁ i) (b : ParamTower γ₂ j),
      tmul (R := R) (c₁ • a) (c₂ • b) = (c₁ * c₂) • tmul a b := fun c₁ c₂ a b => by
    rw [← TensorAlg.smul_tmul, TensorAlg.tmul_smul, smul_smul]
  rw [htm, htm, htm, ← add_smul, ← sub_smul]
  congr 1
  simp only [vTensorCoeff, Fin.sum_univ_three, j3Sign, tripleSign, Int.cast_add,
    Int.cast_mul, Int.cast_one, Int.cast_neg]
  ring

/-- Closed form of `structurableDefect` on pure basis tensors of
`ParamTower γ₁ i ⊗[R] ParamTower γ₂ j`. -/
theorem ParamTower.structurableDefect_tensor_e {i j : ℕ} (γ₁ γ₂ : ℕ → R)
    (x₁ y₁ z₁ w₁ u₁ : BitVec i) (x₂ y₂ z₂ w₂ u₂ : BitVec j) :
    structurableDefect
        (tmul (R := R) (ParamTower.e γ₁ i x₁) (ParamTower.e γ₂ j x₂))
        (tmul (R := R) (ParamTower.e γ₁ i y₁) (ParamTower.e γ₂ j y₂))
        (tmul (R := R) (ParamTower.e γ₁ i z₁) (ParamTower.e γ₂ j z₂))
        (tmul (R := R) (ParamTower.e γ₁ i w₁) (ParamTower.e γ₂ j w₂))
        (tmul (R := R) (ParamTower.e γ₁ i u₁) (ParamTower.e γ₂ j u₂)) =
      (weight5 γ₁ x₁ y₁ z₁ w₁ u₁ * weight5 γ₂ x₂ y₂ z₂ w₂ u₂ *
          (intTensorDefect i j x₁ y₁ z₁ w₁ u₁ x₂ y₂ z₂ w₂ u₂ : R)) •
        tmul (R := R) (ParamTower.e γ₁ i (x₁ ^^^ y₁ ^^^ z₁ ^^^ w₁ ^^^ u₁))
          (ParamTower.e γ₂ j (x₂ ^^^ y₂ ^^^ z₂ ^^^ w₂ ^^^ u₂)) := by
  simp only [structurableDefect, ParamTower.structurableV_tensor_e,
    structurableV_smul_1, structurableV_smul_2, structurableV_smul_3, smul_smul]
  have hx1a : x₁ ^^^ y₁ ^^^ (z₁ ^^^ w₁ ^^^ u₁) = x₁ ^^^ y₁ ^^^ z₁ ^^^ w₁ ^^^ u₁ := by
    simp only [BitVec.xor_assoc]
  have hx1b : z₁ ^^^ w₁ ^^^ (x₁ ^^^ y₁ ^^^ u₁) = x₁ ^^^ y₁ ^^^ z₁ ^^^ w₁ ^^^ u₁ := by
    ac_rfl
  have hx1c : z₁ ^^^ (y₁ ^^^ x₁ ^^^ w₁) ^^^ u₁ = x₁ ^^^ y₁ ^^^ z₁ ^^^ w₁ ^^^ u₁ := by
    ac_rfl
  have hx2a : x₂ ^^^ y₂ ^^^ (z₂ ^^^ w₂ ^^^ u₂) = x₂ ^^^ y₂ ^^^ z₂ ^^^ w₂ ^^^ u₂ := by
    simp only [BitVec.xor_assoc]
  have hx2b : z₂ ^^^ w₂ ^^^ (x₂ ^^^ y₂ ^^^ u₂) = x₂ ^^^ y₂ ^^^ z₂ ^^^ w₂ ^^^ u₂ := by
    ac_rfl
  have hx2c : z₂ ^^^ (y₂ ^^^ x₂ ^^^ w₂) ^^^ u₂ = x₂ ^^^ y₂ ^^^ z₂ ^^^ w₂ ^^^ u₂ := by
    ac_rfl
  rw [hx1a, hx1b, hx1c, hx2a, hx2b, hx2c, ← sub_smul, ← sub_smul, ← sub_smul]
  congr 1
  have hw1 := weight_maj3_pairs_eq γ₁ x₁ y₁ z₁ w₁ u₁
  have hw2 := weight_maj3_pairs_eq γ₂ x₂ y₂ z₂ w₂ u₂
  simp only [intTensorDefect, Int.cast_sub, Int.cast_mul]
  calc _ = (ParamTower.weight γ₁ i (maj3 x₁ y₁ (z₁ ^^^ w₁ ^^^ u₁)) *
              ParamTower.weight γ₁ i (maj3 z₁ w₁ u₁)) *
            (ParamTower.weight γ₂ j (maj3 x₂ y₂ (z₂ ^^^ w₂ ^^^ u₂)) *
              ParamTower.weight γ₂ j (maj3 z₂ w₂ u₂)) *
            ((vTensorCoeff i j x₁ y₁ (z₁ ^^^ w₁ ^^^ u₁) x₂ y₂ (z₂ ^^^ w₂ ^^^ u₂) : R) *
              (vTensorCoeff i j z₁ w₁ u₁ z₂ w₂ u₂ : R)) -
          (ParamTower.weight γ₁ i (maj3 z₁ w₁ (x₁ ^^^ y₁ ^^^ u₁)) *
              ParamTower.weight γ₁ i (maj3 x₁ y₁ u₁)) *
            (ParamTower.weight γ₂ j (maj3 z₂ w₂ (x₂ ^^^ y₂ ^^^ u₂)) *
              ParamTower.weight γ₂ j (maj3 x₂ y₂ u₂)) *
            ((vTensorCoeff i j z₁ w₁ (x₁ ^^^ y₁ ^^^ u₁) z₂ w₂ (x₂ ^^^ y₂ ^^^ u₂) : R) *
              (vTensorCoeff i j x₁ y₁ u₁ x₂ y₂ u₂ : R)) -
          ((ParamTower.weight γ₁ i (maj3 x₁ y₁ z₁) *
              ParamTower.weight γ₁ i (maj3 (x₁ ^^^ y₁ ^^^ z₁) w₁ u₁)) *
            (ParamTower.weight γ₂ j (maj3 x₂ y₂ z₂) *
              ParamTower.weight γ₂ j (maj3 (x₂ ^^^ y₂ ^^^ z₂) w₂ u₂)) *
            ((vTensorCoeff i j x₁ y₁ z₁ x₂ y₂ z₂ : R) *
              (vTensorCoeff i j (x₁ ^^^ y₁ ^^^ z₁) w₁ u₁ (x₂ ^^^ y₂ ^^^ z₂) w₂ u₂ : R)) -
          (ParamTower.weight γ₁ i (maj3 y₁ x₁ w₁) *
              ParamTower.weight γ₁ i (maj3 z₁ (y₁ ^^^ x₁ ^^^ w₁) u₁)) *
            (ParamTower.weight γ₂ j (maj3 y₂ x₂ w₂) *
              ParamTower.weight γ₂ j (maj3 z₂ (y₂ ^^^ x₂ ^^^ w₂) u₂)) *
            ((vTensorCoeff i j y₁ x₁ w₁ y₂ x₂ w₂ : R) *
              (vTensorCoeff i j z₁ (y₁ ^^^ x₁ ^^^ w₁) u₁ z₂ (y₂ ^^^ x₂ ^^^ w₂) u₂ : R))) := by ring
    _ = _ := by
          rw [hw1.1, hw1.2.1, hw1.2.2, hw2.1, hw2.2.1, hw2.2.2]
          change weight5 γ₁ x₁ y₁ z₁ w₁ u₁ * weight5 γ₂ x₂ y₂ z₂ w₂ u₂ * _ - _ - (_ - _) = _
          ring

/-- Helper lifting an `R`-linear property from pure basis tensors `e p₁ ⊗ e p₂` to every element of
`TensorAlg R (ParamTower γ₁ i) (ParamTower γ₂ j)`. -/
private theorem forall_tensorAlg_of_basis {i j : ℕ} {γ₁ γ₂ : ℕ → R}
    {P : TensorAlg R (ParamTower γ₁ i) (ParamTower γ₂ j) → Prop}
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hsmul : ∀ (r : R) u, P u → P (r • u))
    (hbasis : ∀ (p₁ : BitVec i) (p₂ : BitVec j),
      P (tmul (ParamTower.e γ₁ i p₁) (ParamTower.e γ₂ j p₂))) :
    ∀ x, P x := by
  intro x
  induction x using TensorAlg.inductionOn with
  | add u v hu hv => exact hadd u v hu hv
  | tmul a b =>
    rw [← (ParamTower.basis γ₁ i).sum_repr a, ← (ParamTower.basis γ₂ j).sum_repr b]
    have hsum1 : ∀ (s : Finset (BitVec i)) (f : BitVec i → ParamTower γ₁ i),
        (∀ p ∈ s,
          P (tmul (f p) (∑ q, (ParamTower.basis γ₂ j).repr b q • ParamTower.basis γ₂ j q))) →
        P (tmul (∑ p ∈ s, f p)
          (∑ q, (ParamTower.basis γ₂ j).repr b q • ParamTower.basis γ₂ j q)) := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => rw [Finset.sum_empty, TensorAlg.zero_tmul]; exact h0
      | cons a' s' ha' ih =>
        rw [Finset.sum_cons, TensorAlg.add_tmul]
        exact hadd _ _ (hf a' (Finset.mem_cons_self a' s'))
          (ih fun p hp => hf p (Finset.mem_cons_of_mem hp))
    refine hsum1 Finset.univ _ fun p _ => ?_
    have hsum2 : ∀ (t : Finset (BitVec j)) (g : BitVec j → ParamTower γ₂ j),
        (∀ q ∈ t, P (tmul ((ParamTower.basis γ₁ i).repr a p • ParamTower.basis γ₁ i p) (g q))) →
        P (tmul ((ParamTower.basis γ₁ i).repr a p • ParamTower.basis γ₁ i p) (∑ q ∈ t, g q)) := by
      intro t g hg
      induction t using Finset.cons_induction with
      | empty => rw [Finset.sum_empty, TensorAlg.tmul_zero]; exact h0
      | cons b' t' hb' ih =>
        rw [Finset.sum_cons, TensorAlg.tmul_add]
        exact hadd _ _ (hg b' (Finset.mem_cons_self b' t'))
          (ih fun q hq => hg q (Finset.mem_cons_of_mem hq))
    refine hsum2 Finset.univ _ fun q _ => ?_
    rw [ParamTower.basis_apply, ParamTower.basis_apply, ← TensorAlg.smul_tmul, TensorAlg.tmul_smul]
    exact hsmul _ _ (hsmul _ _ (hbasis p q))

/-- **Characteristic-free structurability of composition tensor products**: over every commutative
ring `R` with trivial star (no `Invertible (2 : R)` assumption), all `i ≤ 3`, `j ≤ 3`, and
arbitrary doubling parameters `γ₁, γ₂ : ℕ → R`, `ParamTower γ₁ i ⊗[R] ParamTower γ₂ j` satisfies
Allison's structurable identity `[V_{X,Y}, V_{Z,W}] U = V_{V_{X,Y} Z, W} U - V_{Z, V_{Y,X} W} U`. -/
theorem ParamTower.structurableDefect_tensor_eq_zero {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3)
    (γ₁ γ₂ : ℕ → R)
    (X Y Z W U : TensorAlg R (ParamTower γ₁ i) (ParamTower γ₂ j)) :
    structurableDefect X Y Z W U = 0 := by
  refine forall_tensorAlg_of_basis (P := fun X => structurableDefect X Y Z W U = 0)
    (structurableDefect_zero_1 Y Z W U)
    (fun a b ha hb => by rw [structurableDefect_add_1, ha, hb, add_zero])
    (fun r a ha => by rw [structurableDefect_smul_1, ha, smul_zero])
    (fun x₁ x₂ => ?_) X
  refine forall_tensorAlg_of_basis
    (P := fun Y => structurableDefect
      (tmul (ParamTower.e γ₁ i x₁) (ParamTower.e γ₂ j x₂)) Y Z W U = 0)
    (structurableDefect_zero_2 _ Z W U)
    (fun a b ha hb => by rw [structurableDefect_add_2, ha, hb, add_zero])
    (fun r a ha => by rw [structurableDefect_smul_2, ha, smul_zero])
    (fun y₁ y₂ => ?_) Y
  refine forall_tensorAlg_of_basis
    (P := fun Z => structurableDefect (tmul (ParamTower.e γ₁ i x₁) (ParamTower.e γ₂ j x₂))
      (tmul (ParamTower.e γ₁ i y₁) (ParamTower.e γ₂ j y₂)) Z W U = 0)
    (structurableDefect_zero_3 _ _ W U)
    (fun a b ha hb => by rw [structurableDefect_add_3, ha, hb, add_zero])
    (fun r a ha => by rw [structurableDefect_smul_3, ha, smul_zero])
    (fun z₁ z₂ => ?_) Z
  refine forall_tensorAlg_of_basis
    (P := fun W => structurableDefect (tmul (ParamTower.e γ₁ i x₁) (ParamTower.e γ₂ j x₂))
      (tmul (ParamTower.e γ₁ i y₁) (ParamTower.e γ₂ j y₂))
      (tmul (ParamTower.e γ₁ i z₁) (ParamTower.e γ₂ j z₂)) W U = 0)
    (structurableDefect_zero_4 _ _ _ U)
    (fun a b ha hb => by rw [structurableDefect_add_4, ha, hb, add_zero])
    (fun r a ha => by rw [structurableDefect_smul_4, ha, smul_zero])
    (fun w₁ w₂ => ?_) W
  refine forall_tensorAlg_of_basis
    (P := fun U => structurableDefect (tmul (ParamTower.e γ₁ i x₁) (ParamTower.e γ₂ j x₂))
      (tmul (ParamTower.e γ₁ i y₁) (ParamTower.e γ₂ j y₂))
      (tmul (ParamTower.e γ₁ i z₁) (ParamTower.e γ₂ j z₂))
      (tmul (ParamTower.e γ₁ i w₁) (ParamTower.e γ₂ j w₂)) U = 0)
    (structurableDefect_zero_5 _ _ _ _)
    (fun a b ha hb => by rw [structurableDefect_add_5, ha, hb, add_zero])
    (fun r a ha => by rw [structurableDefect_smul_5, ha, smul_zero])
    (fun u₁ u₂ => ?_) U
  rw [ParamTower.structurableDefect_tensor_e, intTensorDefect_eq_zero hi hj, Int.cast_zero,
    mul_zero, zero_smul]

/-- Specialization of `ParamTower.structurableDefect_tensor_eq_zero` to the standard parameter
vector `γ = -1`, covering all 10 Freudenthal-Tits magic-square pairs `i, j ≤ 3`. The statement is
about `ParamTower (fun _ => (-1 : R))`, which `ParamTower.equivTower` identifies with `Tower R`;
the transport of the tensor product along that map is not proved here. -/
theorem Tower.structurableDefect_tensor_eq_zero {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3)
    (X Y Z W U : TensorAlg R (ParamTower (fun _ => (-1 : R)) i)
      (ParamTower (fun _ => (-1 : R)) j)) :
    structurableDefect X Y Z W U = 0 :=
  ParamTower.structurableDefect_tensor_eq_zero hi hj _ _ X Y Z W U

end TensorLift

end CompositionTensor

/-! ### Sedenion failure witness and `(n + 5)`-subspace Allison obstruction -/

section Obstructions

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]

omit [TrivialStar R] in
private theorem Tower.star_e_sign (k : ℕ) (p : BitVec k) :
    star (Tower.e R k p) = (starSign k p : R) • Tower.e R k p := by
  rw [Tower.star_e, starSign]
  split_ifs <;> simp only [Int.cast_one, one_smul, Int.cast_neg, neg_smul]

private theorem Tower.smul_mul_and_mul_smul :
    ∀ {k : ℕ} (r : R) (x y : Tower R k),
      (r • x) * y = r • (x * y) ∧ x * (r • y) = r • (x * y)
  | 0, r, (x : R), (y : R) =>
    ⟨mul_assoc r x y, mul_left_comm x r y⟩
  | k + 1, r, x, y => by
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    have ih := Tower.smul_mul_and_mul_smul (k := k) r
    constructor
    · apply CayleyDickson.ext
      · change (r • x1) * y1 - star y2 * (r • x2) = r • (x1 * y1 - star y2 * x2)
        rw [(ih _ _).1, (ih _ _).2, smul_sub]
      · change y2 * (r • x1) + (r • x2) * star y1 = r • (y2 * x1 + x2 * star y1)
        rw [(ih _ _).2, (ih _ _).1, smul_add]
    · apply CayleyDickson.ext
      · change x1 * (r • y1) - star (r • y2) * x2 = r • (x1 * y1 - star y2 * x2)
        rw [Tower.star_smul', (ih _ _).2, (ih _ _).1, smul_sub]
      · change (r • y2) * x1 + x2 * star (r • y1) = r • (y2 * x1 + x2 * star y1)
        rw [Tower.star_smul', (ih _ _).1, (ih _ _).2, smul_add]

/-- Closed form of `structurableV` on basis units of `Tower R k`. -/
theorem Tower.structurableV_e (k : ℕ) (p q r : BitVec k) :
    structurableV (Tower.e R k p) (Tower.e R k q) (Tower.e R k r) =
      (vCoeff k p q r : R) • Tower.e R k (p ^^^ q ^^^ r) := by
  have : SMulCommClass R (Tower R k) (Tower R k) :=
    ⟨fun s a b => (Tower.smul_mul_and_mul_smul s a b).2.symm⟩
  have : IsScalarTower R (Tower R k) (Tower R k) :=
    ⟨fun s a b => (Tower.smul_mul_and_mul_smul s a b).1⟩
  have hm : ∀ a b c : BitVec k,
      (Tower.e R k a * star (Tower.e R k b)) * Tower.e R k c =
        ((starSign k b * Tower.sign k a b * Tower.sign k (a ^^^ b) c : ℤ) : R) •
          Tower.e R k (a ^^^ b ^^^ c) := fun a b c => by
    rw [Tower.star_e_sign, mul_smul_comm, Tower.e_mul_e_sign, ← Int.cast_smul_eq_zsmul R,
      smul_smul, smul_mul_assoc, Tower.e_mul_e_sign, ← Int.cast_smul_eq_zsmul R, smul_smul,
      Int.cast_mul, Int.cast_mul]
  rw [structurableV, hm p q r, hm r q p, hm r p q]
  have h1 : r ^^^ q ^^^ p = p ^^^ q ^^^ r := by ac_rfl
  have h2 : r ^^^ p ^^^ q = p ^^^ q ^^^ r := by ac_rfl
  rw [h1, h2, ← add_smul, ← sub_smul]
  congr 1
  simp only [vCoeff, tripleSign, Int.cast_add, Int.cast_sub]

/-- Closed form of `structurableDefect` on basis units of `Tower R k`. -/
theorem Tower.structurableDefect_e (k : ℕ) (x y z w u : BitVec k) :
    structurableDefect (Tower.e R k x) (Tower.e R k y) (Tower.e R k z) (Tower.e R k w)
        (Tower.e R k u) =
      ((vCoeff k x y (z ^^^ w ^^^ u) * vCoeff k z w u -
        vCoeff k z w (x ^^^ y ^^^ u) * vCoeff k x y u -
        (vCoeff k x y z * vCoeff k (x ^^^ y ^^^ z) w u -
          vCoeff k y x w * vCoeff k z (y ^^^ x ^^^ w) u) : ℤ) : R) •
        Tower.e R k (x ^^^ y ^^^ z ^^^ w ^^^ u) := by
  have : SMulCommClass R (Tower R k) (Tower R k) :=
    ⟨fun s a b => (Tower.smul_mul_and_mul_smul s a b).2.symm⟩
  have : IsScalarTower R (Tower R k) (Tower R k) :=
    ⟨fun s a b => (Tower.smul_mul_and_mul_smul s a b).1⟩
  have : StarModule R (Tower R k) := ⟨fun s a => by rw [star_trivial s]; exact Tower.star_smul' s a⟩
  simp only [structurableDefect, Tower.structurableV_e, structurableV_smul_1, structurableV_smul_2,
    structurableV_smul_3, smul_smul]
  have hx1 : x ^^^ y ^^^ (z ^^^ w ^^^ u) = x ^^^ y ^^^ z ^^^ w ^^^ u := by ac_rfl
  have hx2 : z ^^^ w ^^^ (x ^^^ y ^^^ u) = x ^^^ y ^^^ z ^^^ w ^^^ u := by ac_rfl
  have hx3 : z ^^^ (y ^^^ x ^^^ w) ^^^ u = x ^^^ y ^^^ z ^^^ w ^^^ u := by ac_rfl
  rw [hx1, hx2, hx3, ← sub_smul, ← sub_smul, ← sub_smul]
  congr 1
  simp only [Int.cast_sub, Int.cast_mul]
  ring

/-- **Full sedenion failure witness matching `gororoba_structurable`**: on `Tower R 4`, the first
failing basis tuple `[0, 1, 0, 2, 12]` of `TensorAlgebra::new(4, 0).structurable_defect()` gives
`structurableDefect = (8 : R) • e 15`. -/
theorem Tower.structurableDefect_four_witness :
    structurableDefect (Tower.e R 4 0#4) (Tower.e R 4 1#4) (Tower.e R 4 0#4) (Tower.e R 4 2#4)
        (Tower.e R 4 12#4) = (8 : R) • Tower.e R 4 15#4 := by
  rw [Tower.structurableDefect_e]
  have hv : vCoeff 4 0#4 1#4 (0#4 ^^^ 2#4 ^^^ 12#4) * vCoeff 4 0#4 2#4 12#4 -
      vCoeff 4 0#4 2#4 (0#4 ^^^ 1#4 ^^^ 12#4) * vCoeff 4 0#4 1#4 12#4 -
      (vCoeff 4 0#4 1#4 0#4 * vCoeff 4 (0#4 ^^^ 1#4 ^^^ 0#4) 2#4 12#4 -
        vCoeff 4 1#4 0#4 2#4 * vCoeff 4 0#4 (1#4 ^^^ 0#4 ^^^ 2#4) 12#4) = 8 := by decide
  have hx : (0#4 : BitVec 4) ^^^ 1#4 ^^^ 0#4 ^^^ 2#4 ^^^ 12#4 = 15#4 := by decide
  rw [hv, hx]
  norm_cast

/-- Failure of Allison's structurable identity on `Tower R 4` whenever `(8 : R) ≠ 0`. -/
theorem Tower.exists_structurableDefect_four_ne_zero (h8 : (8 : R) ≠ 0) :
    ∃ x y z w u : Tower R 4, structurableDefect x y z w u ≠ 0 := by
  refine ⟨Tower.e R 4 0#4, Tower.e R 4 1#4, Tower.e R 4 0#4, Tower.e R 4 2#4, Tower.e R 4 12#4, ?_⟩
  rw [Tower.structurableDefect_four_witness]
  intro h0
  have hd := congrArg (fun t => Tower.dot 4 t (Tower.e R 4 15#4)) h0
  rw [Tower.dot_smul_left, Tower.dot_e_e, ite_eq_left rfl, mul_one, Tower.dot_zero_left] at hd
  exact h8 hd

/-- Explicit canonical `(n + 5)`-dimensional norm-multiplicative subspace of `Tower ℝ n`
attaining `NormMultiplicativeSubspace.isGreatest_finrank_normMul`: `⊤` at `n ≤ 3`, extended at
each doubling `n + 1` by `mk w (s • 1)` (`w ∈ canonicalNormMulSubspace n`, `s : ℝ`). -/
noncomputable def Tower.canonicalNormMulSubspace : (n : ℕ) → Submodule ℝ (Tower ℝ n)
  | 0 => ⊤
  | 1 => ⊤
  | 2 => ⊤
  | 3 => ⊤
  | n + 4 =>
    LinearMap.range
      ({ toFun := fun z : Tower.canonicalNormMulSubspace (n + 3) × ℝ =>
          Tower.mk z.1.1 (z.2 • (1 : Tower ℝ (n + 3)))
         map_add' := fun y z => by
          change Tower.mk (y.1.1 + z.1.1) ((y.2 + z.2) • 1) =
            Tower.mk y.1.1 (y.2 • 1) + Tower.mk z.1.1 (z.2 • 1)
          rw [Tower.add_mk, add_smul]
         map_smul' := fun r z => by
          change Tower.mk (r • z.1.1) ((r * z.2) • 1) = r • Tower.mk z.1.1 (z.2 • 1)
          rw [Tower.smul_mk, mul_smul] } :
        Tower.canonicalNormMulSubspace (n + 3) × ℝ →ₗ[ℝ] Tower ℝ (n + 4))

theorem Tower.finrank_canonicalNormMulSubspace :
    ∀ {n : ℕ}, 3 ≤ n → finrank ℝ (Tower.canonicalNormMulSubspace n) = n + 5
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, _ => by
    rw [Tower.canonicalNormMulSubspace, finrank_top, Tower.finrank_eq]
    norm_num
  | n + 4, _ => by
    have ih := Tower.finrank_canonicalNormMulSubspace (n := n + 3) (by omega)
    have hinj : Function.Injective (fun z : Tower.canonicalNormMulSubspace (n + 3) × ℝ =>
        Tower.mk z.1.1 (z.2 • (1 : Tower ℝ (n + 3)))) := by
      rintro ⟨⟨w, hw⟩, s⟩ ⟨⟨w', hw'⟩, s'⟩ h
      obtain ⟨h1, h2⟩ := Tower.mk_inj.1 h
      have h3 := congrArg (Tower.re (n + 3)) h2
      rw [Tower.re_smul, Tower.re_smul, Tower.re_one, mul_one, mul_one] at h3
      exact Prod.ext (Subtype.ext h1) h3
    rw [Tower.canonicalNormMulSubspace, LinearMap.finrank_range_of_inj hinj, finrank_prod,
      finrank_self, ih]

theorem Tower.normMul_of_mem_canonicalNormMulSubspace :
    ∀ {n : ℕ}, 3 ≤ n → ∀ w ∈ Tower.canonicalNormMulSubspace n, Tower.NormMul w
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, _ => fun w _ x => Tower.dot_mul_self_of_le_three le_rfl w x
  | n + 4, _ => by
    rintro _ ⟨⟨⟨w, hw⟩, s⟩, rfl⟩
    exact (Tower.normMul_of_mem_canonicalNormMulSubspace (by omega) w hw).mk_smul_one s

private theorem Tower.mem_canonicalNormMulSubspace_four_iff (a b : Tower ℝ 3) :
    Tower.mk a b ∈ Tower.canonicalNormMulSubspace 4 ↔ ∃ s : ℝ, b = s • (1 : Tower ℝ 3) := by
  constructor
  · rintro ⟨⟨⟨w, _⟩, s⟩, h⟩
    exact ⟨s, (Tower.mk_inj.1 h).2.symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨⟨⟨a, Submodule.mem_top⟩, s⟩, rfl⟩

private theorem Tower.e_four_mem_canonicalNormMulSubspace (p : BitVec 4)
    (hp : p.toNat ≤ 8) : Tower.e ℝ 4 p ∈ Tower.canonicalNormMulSubspace 4 := by
  by_cases hm : p.msb
  · have hp8 : p = 8#4 := by
      have hlt : p.toNat < 16 := p.isLt
      have hge : 8 ≤ p.toNat := by
        rw [BitVec.msb_eq_decide] at hm
        exact of_decide_eq_true hm
      apply BitVec.eq_of_toNat_eq
      change p.toNat = 8
      omega
    subst hp8
    rw [Tower.e_succ_of_msb (by decide), Tower.mem_canonicalNormMulSubspace_four_iff]
    exact ⟨1, by rw [one_smul]; exact Tower.e_zero 3⟩
  · rw [Tower.e_succ_of_not_msb (Bool.eq_false_iff.2 hm),
      Tower.mem_canonicalNormMulSubspace_four_iff]
    exact ⟨0, by rw [zero_smul]⟩

/-- **Non-closure of `W_4` under `structurableV`**: on the 9D canonical norm-multiplicative
subspace `W_4 = canonicalNormMulSubspace 4 ⊂ Tower ℝ 4`, `e 0, e 1, e 8 ∈ W_4` yet
`V_{e 0, e 1}(e 8) = e 9 ∉ W_4`. -/
theorem Tower.canonicalNormMulSubspace_not_closed_structurableV :
    Tower.e ℝ 4 0#4 ∈ Tower.canonicalNormMulSubspace 4 ∧
    Tower.e ℝ 4 1#4 ∈ Tower.canonicalNormMulSubspace 4 ∧
    Tower.e ℝ 4 8#4 ∈ Tower.canonicalNormMulSubspace 4 ∧
    structurableV (Tower.e ℝ 4 0#4) (Tower.e ℝ 4 1#4) (Tower.e ℝ 4 8#4) = Tower.e ℝ 4 9#4 ∧
    Tower.e ℝ 4 9#4 ∉ Tower.canonicalNormMulSubspace 4 := by
  refine ⟨Tower.e_four_mem_canonicalNormMulSubspace 0#4 (by decide),
    Tower.e_four_mem_canonicalNormMulSubspace 1#4 (by decide),
    Tower.e_four_mem_canonicalNormMulSubspace 8#4 (by decide), ?_, ?_⟩
  · rw [Tower.structurableV_e]
    have hv : vCoeff 4 0#4 1#4 8#4 = 1 := by decide
    have hx : (0#4 : BitVec 4) ^^^ 1#4 ^^^ 8#4 = 9#4 := by decide
    rw [hv, hx, Int.cast_one, one_smul]
  · intro hmem
    rw [Tower.e_succ_of_msb (by decide), Tower.mem_canonicalNormMulSubspace_four_iff] at hmem
    obtain ⟨s, hs⟩ := hmem
    have h1 := congrArg (fun t => Tower.dot 3 t (Tower.e ℝ 3 1#3)) hs
    have hsw : (9#4 : BitVec 4).setWidth 3 = 1#3 := by decide
    rw [hsw, Tower.dot_e_e, ite_eq_left rfl, Tower.dot_smul_left, ← Tower.e_zero 3,
      Tower.dot_e_e, ite_eq_right (by decide), mul_zero] at h1
    exact one_ne_zero h1

/-- **Refutation of ambient Allison structurability on `W_4`**: even when all five arguments lie in
the 9D canonical norm-multiplicative subspace `W_4 = canonicalNormMulSubspace 4 ⊂ Tower ℝ 4`,
`(e 0, e 1, e 2, e 4, e 8) ∈ W_4^5` has Allison defect `(-4 : ℝ) • e 15 ≠ 0`. -/
theorem Tower.canonicalNormMulSubspace_structurableDefect_ne_zero :
    Tower.e ℝ 4 0#4 ∈ Tower.canonicalNormMulSubspace 4 ∧
    Tower.e ℝ 4 1#4 ∈ Tower.canonicalNormMulSubspace 4 ∧
    Tower.e ℝ 4 2#4 ∈ Tower.canonicalNormMulSubspace 4 ∧
    Tower.e ℝ 4 4#4 ∈ Tower.canonicalNormMulSubspace 4 ∧
    Tower.e ℝ 4 8#4 ∈ Tower.canonicalNormMulSubspace 4 ∧
    structurableDefect (Tower.e ℝ 4 0#4) (Tower.e ℝ 4 1#4) (Tower.e ℝ 4 2#4) (Tower.e ℝ 4 4#4)
      (Tower.e ℝ 4 8#4) = (-4 : ℝ) • Tower.e ℝ 4 15#4 ∧
    structurableDefect (Tower.e ℝ 4 0#4) (Tower.e ℝ 4 1#4) (Tower.e ℝ 4 2#4) (Tower.e ℝ 4 4#4)
      (Tower.e ℝ 4 8#4) ≠ 0 := by
  have hdef : structurableDefect (Tower.e ℝ 4 0#4) (Tower.e ℝ 4 1#4) (Tower.e ℝ 4 2#4)
      (Tower.e ℝ 4 4#4) (Tower.e ℝ 4 8#4) = (-4 : ℝ) • Tower.e ℝ 4 15#4 := by
    rw [Tower.structurableDefect_e]
    have hv : vCoeff 4 0#4 1#4 (2#4 ^^^ 4#4 ^^^ 8#4) * vCoeff 4 2#4 4#4 8#4 -
        vCoeff 4 2#4 4#4 (0#4 ^^^ 1#4 ^^^ 8#4) * vCoeff 4 0#4 1#4 8#4 -
        (vCoeff 4 0#4 1#4 2#4 * vCoeff 4 (0#4 ^^^ 1#4 ^^^ 2#4) 4#4 8#4 -
          vCoeff 4 1#4 0#4 4#4 * vCoeff 4 2#4 (1#4 ^^^ 0#4 ^^^ 4#4) 8#4) = -4 := by decide
    have hx : (0#4 : BitVec 4) ^^^ 1#4 ^^^ 2#4 ^^^ 4#4 ^^^ 8#4 = 15#4 := by decide
    rw [hv, hx]
    norm_cast
  refine ⟨Tower.e_four_mem_canonicalNormMulSubspace 0#4 (by decide),
    Tower.e_four_mem_canonicalNormMulSubspace 1#4 (by decide),
    Tower.e_four_mem_canonicalNormMulSubspace 2#4 (by decide),
    Tower.e_four_mem_canonicalNormMulSubspace 4#4 (by decide),
    Tower.e_four_mem_canonicalNormMulSubspace 8#4 (by decide), hdef, ?_⟩
  rw [hdef]
  intro h0
  have hd := congrArg (fun t => Tower.dot 4 t (Tower.e ℝ 4 15#4)) h0
  rw [Tower.dot_smul_left, Tower.dot_e_e, ite_eq_left rfl, mul_one, Tower.dot_zero_left] at hd
  norm_num at hd

private theorem Tower.mk_zero_mul {k : ℕ} (a b : Tower ℝ k) :
    Tower.mk a 0 * Tower.mk b 0 = Tower.mk (a * b) 0 := by
  rw [Tower.mk_mul_mk, star_zero, zero_mul, sub_zero, zero_mul, zero_mul, add_zero]

private theorem Tower.mk_zero_sub {k : ℕ} (a b : Tower ℝ k) :
    Tower.mk a 0 - Tower.mk b 0 = Tower.mk (a - b) 0 := by
  apply CayleyDickson.ext
  · rfl
  · change (0 : Tower ℝ k) - 0 = 0
    exact sub_self 0

private theorem Tower.mk_zero_structurableV {k : ℕ} (a b c : Tower ℝ k) :
    structurableV (Tower.mk a 0) (Tower.mk b 0) (Tower.mk c 0) =
      Tower.mk (structurableV a b c) 0 := by
  simp only [structurableV, Tower.star_mk, neg_zero, Tower.mk_zero_mul, Tower.add_mk, add_zero,
    Tower.mk_zero_sub]

private theorem Tower.mk_zero_structurableDefect {k : ℕ} (x y z w u : Tower ℝ k) :
    structurableDefect (Tower.mk x 0) (Tower.mk y 0) (Tower.mk z 0) (Tower.mk w 0)
      (Tower.mk u 0) = Tower.mk (structurableDefect x y z w u) 0 := by
  simp only [structurableDefect, Tower.mk_zero_structurableV, Tower.mk_zero_sub]

private theorem Tower.mk_zero_mem_canonicalNormMulSubspace_iff {k : ℕ} (a : Tower ℝ (k + 4)) :
    Tower.mk a 0 ∈ Tower.canonicalNormMulSubspace (k + 5) ↔
      a ∈ Tower.canonicalNormMulSubspace (k + 4) := by
  constructor
  · rintro ⟨⟨⟨w, hw⟩, _⟩, h⟩
    have ha : w = a := (Tower.mk_inj.1 h).1
    exact ha ▸ hw
  · intro ha
    exact ⟨⟨⟨a, ha⟩, 0⟩, by change Tower.mk a ((0 : ℝ) • 1) = Tower.mk a 0; rw [zero_smul]⟩

/-- **Non-closure of `W_n` under `structurableV` at every level `n ≥ 4`**: lifting the `W_4`
witness `(e 0, e 1, e 8) ↦ e 9 ∉ W_4` by iterated left inclusions `x ↦ mk x 0` refutes ambient
`structurableV` closure on `canonicalNormMulSubspace n` for every `n ≥ 4`. -/
theorem Tower.canonicalNormMulSubspace_not_closed_structurableV_all :
    ∀ {n : ℕ}, 4 ≤ n →
      ∃ a ∈ Tower.canonicalNormMulSubspace n,
      ∃ b ∈ Tower.canonicalNormMulSubspace n,
      ∃ c ∈ Tower.canonicalNormMulSubspace n,
        structurableV a b c ∉ Tower.canonicalNormMulSubspace n := by
  have hstep : ∀ k : ℕ,
      ∃ a ∈ Tower.canonicalNormMulSubspace (k + 4),
      ∃ b ∈ Tower.canonicalNormMulSubspace (k + 4),
      ∃ c ∈ Tower.canonicalNormMulSubspace (k + 4),
        structurableV a b c ∉ Tower.canonicalNormMulSubspace (k + 4) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨h0, h1, h8, hv, hnot⟩ := Tower.canonicalNormMulSubspace_not_closed_structurableV
      exact ⟨_, h0, _, h1, _, h8, by rw [hv]; exact hnot⟩
    | succ k ih =>
      obtain ⟨a, ha, b, hb, c, hc, hnot⟩ := ih
      refine ⟨Tower.mk a 0, (Tower.mk_zero_mem_canonicalNormMulSubspace_iff a).2 ha,
        Tower.mk b 0, (Tower.mk_zero_mem_canonicalNormMulSubspace_iff b).2 hb,
        Tower.mk c 0, (Tower.mk_zero_mem_canonicalNormMulSubspace_iff c).2 hc, ?_⟩
      rw [Tower.mk_zero_structurableV, Tower.mk_zero_mem_canonicalNormMulSubspace_iff]
      exact hnot
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hstep k

/-- **Refutation of ambient Allison structurability on `W_n` at every level `n ≥ 4`**: lifting the
`W_4` 5-tuple `(e 0, e 1, e 2, e 4, e 8)` (`defect = -4 • e 15 ≠ 0`) by iterated left inclusions
`x ↦ mk x 0` produces a failing 5-tuple inside `(canonicalNormMulSubspace n)^5` for every
`n ≥ 4`. -/
theorem Tower.canonicalNormMulSubspace_structurableDefect_ne_zero_all :
    ∀ {n : ℕ}, 4 ≤ n →
      ∃ x ∈ Tower.canonicalNormMulSubspace n,
      ∃ y ∈ Tower.canonicalNormMulSubspace n,
      ∃ z ∈ Tower.canonicalNormMulSubspace n,
      ∃ w ∈ Tower.canonicalNormMulSubspace n,
      ∃ u ∈ Tower.canonicalNormMulSubspace n,
        structurableDefect x y z w u ≠ 0 := by
  have hstep : ∀ k : ℕ,
      ∃ x ∈ Tower.canonicalNormMulSubspace (k + 4),
      ∃ y ∈ Tower.canonicalNormMulSubspace (k + 4),
      ∃ z ∈ Tower.canonicalNormMulSubspace (k + 4),
      ∃ w ∈ Tower.canonicalNormMulSubspace (k + 4),
      ∃ u ∈ Tower.canonicalNormMulSubspace (k + 4),
        structurableDefect x y z w u ≠ 0 := by
    intro k
    induction k with
    | zero =>
      obtain ⟨h0, h1, h2, h4, h8, _, hne⟩ :=
        Tower.canonicalNormMulSubspace_structurableDefect_ne_zero
      exact ⟨_, h0, _, h1, _, h2, _, h4, _, h8, hne⟩
    | succ k ih =>
      obtain ⟨x, hx, y, hy, z, hz, w, hw, u, hu, hne⟩ := ih
      refine ⟨Tower.mk x 0, (Tower.mk_zero_mem_canonicalNormMulSubspace_iff x).2 hx,
        Tower.mk y 0, (Tower.mk_zero_mem_canonicalNormMulSubspace_iff y).2 hy,
        Tower.mk z 0, (Tower.mk_zero_mem_canonicalNormMulSubspace_iff z).2 hz,
        Tower.mk w 0, (Tower.mk_zero_mem_canonicalNormMulSubspace_iff w).2 hw,
        Tower.mk u 0, (Tower.mk_zero_mem_canonicalNormMulSubspace_iff u).2 hu, ?_⟩
      rw [Tower.mk_zero_structurableDefect]
      intro h0
      exact hne (Tower.mk_inj.1 h0).1
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hstep k

end Obstructions

/-! ### Spin-factor Jordan algebra on `H_2(ParamTower γ n)` at every level `n ≥ 0` -/

section SpinFactorJordan

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {γ : ℕ → R} {n : ℕ}

omit [TrivialStar R] in
private theorem ParamTower.form_add_left (x y z : ParamTower γ n) :
    ParamTower.form (x + y) z = ParamTower.form x z + ParamTower.form y z := by
  simp only [ParamTower.form_eq_sum_repr, map_add, FunLike.coe_add, Pi.add_apply, add_mul,
    mul_add, Finset.sum_add_distrib]

omit [TrivialStar R] in
private theorem ParamTower.form_add_right (x y z : ParamTower γ n) :
    ParamTower.form x (y + z) = ParamTower.form x y + ParamTower.form x z := by
  rw [ParamTower.form_comm, ParamTower.form_add_left, ParamTower.form_comm y x,
    ParamTower.form_comm z x]

omit [TrivialStar R] in
private theorem ParamTower.form_smul_left (r : R) (x y : ParamTower γ n) :
    ParamTower.form (r • x) y = r * ParamTower.form x y := by
  simp only [ParamTower.form_eq_sum_repr, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

omit [TrivialStar R] in
private theorem ParamTower.form_smul_right (r : R) (x y : ParamTower γ n) :
    ParamTower.form x (r • y) = r * ParamTower.form x y := by
  rw [ParamTower.form_comm, ParamTower.form_smul_left, ParamTower.form_comm]

/-- Polarized norm identity at every level `n`: `x * star y + y * star x = (2 * form x y) • 1`
and `star x * y + star y * x = (2 * form x y) • 1`. -/
theorem ParamTower.mul_star_add_mul_star (x y : ParamTower γ n) :
    x * star y + y * star x = (2 * ParamTower.form x y) • (1 : ParamTower γ n) ∧
      star x * y + star y * x = (2 * ParamTower.form x y) • (1 : ParamTower γ n) := by
  have h1 := (ParamTower.mul_star_eq_normSq (x + y)).1
  have h2 := (ParamTower.mul_star_eq_normSq (x + y)).2
  have hn : ParamTower.normSq (x + y) =
      ParamTower.normSq x + ParamTower.normSq y + 2 * ParamTower.form x y := by
    simp only [ParamTower.normSq, ParamTower.form_add_left, ParamTower.form_add_right,
      ParamTower.form_comm y x]
    ring
  rw [star_add, add_mul, mul_add, mul_add, (ParamTower.mul_star_eq_normSq x).1,
    (ParamTower.mul_star_eq_normSq y).1, hn, add_smul, add_smul] at h1
  rw [star_add, add_mul, mul_add, mul_add, (ParamTower.mul_star_eq_normSq x).2,
    (ParamTower.mul_star_eq_normSq y).2, hn, add_smul, add_smul] at h2
  constructor
  · have e1 : x * star y + y * star x =
        (ParamTower.normSq x • (1 : ParamTower γ n) + x * star y +
          (y * star x + ParamTower.normSq y • 1)) -
          (ParamTower.normSq x • 1 + ParamTower.normSq y • 1) := by abel
    rw [e1, h1]
    abel
  · have e2 : star x * y + star y * x =
        (ParamTower.normSq x • (1 : ParamTower γ n) + star x * y +
          (star y * x + ParamTower.normSq y • 1)) -
          (ParamTower.normSq x • 1 + ParamTower.normSq y • 1) := by abel
    rw [e2, h2]
    abel

/-- A `2 × 2` Hermitian matrix over `ParamTower γ n` with scalar diagonal `(α, β)` and
off-diagonal `x`. -/
def ParamTower.herm2Matrix (α β : R) (x : ParamTower γ n) :
    Matrix (Fin 2) (Fin 2) (ParamTower γ n) :=
  !![α • (1 : ParamTower γ n), x; star x, β • (1 : ParamTower γ n)]

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

theorem ParamTower.isHermitian_herm2Matrix (α β : R) (x : ParamTower γ n) :
    (ParamTower.herm2Matrix (γ := γ) (n := n) α β x).IsHermitian := by
  ext i j
  revert i j
  refine fin2_cases ?_ ?_ <;> refine fin2_cases ?_ ?_ <;>
    simp only [Matrix.conjTranspose_apply, ParamTower.herm2Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ParamTower.star_smul',
      star_one, star_star]

/-- Closed-form Jordan product `SedenionJordan.symMul X Y = X * Y + Y * X` on `H_2(ParamTower γ n)`:
off-diagonal products collapse to the trace form `(2 * form x y) • 1` at every level `n ≥ 0`. -/
theorem ParamTower.symMul_herm2Matrix (α β α' β' : R) (x y : ParamTower γ n) :
    SedenionJordan.symMul (ParamTower.herm2Matrix α β x) (ParamTower.herm2Matrix α' β' y) =
      ParamTower.herm2Matrix
        (2 * α * α' + 2 * ParamTower.form x y)
        (2 * β * β' + 2 * ParamTower.form x y)
        ((α + β) • y + (α' + β') • x) := by
  ext i j
  revert i j
  refine fin2_cases ?_ ?_ <;> refine fin2_cases ?_ ?_ <;>
    simp only [SedenionJordan.symMul, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      ParamTower.herm2Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, smul_smul]
    have hxy := (ParamTower.mul_star_add_mul_star x y).1
    have e : (α * α') • (1 : ParamTower γ n) + x * star y + ((α' * α) • 1 + y * star x) =
        ((α * α' + α' * α) • 1) + (x * star y + y * star x) := by rw [add_smul]; abel
    rw [e, hxy, ← add_smul]
    congr 1
    ring
  · rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      mul_one, add_smul, add_smul]
    abel
  · rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      one_mul, star_add, ParamTower.star_smul', ParamTower.star_smul', add_smul, add_smul]
    abel
  · rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, smul_smul]
    have hxy := (ParamTower.mul_star_add_mul_star x y).2
    have e : star x * y + (β * β') • (1 : ParamTower γ n) + (star y * x + (β' * β) • 1) =
        ((β * β' + β' * β) • 1) + (star x * y + star y * x) := by rw [add_smul]; abel
    rw [e, hxy, ← add_smul]
    congr 1
    ring

/-- Commutativity of `symMul` on `H_2(ParamTower γ n)`. -/
theorem ParamTower.symMul_herm2Matrix_comm (α β α' β' : R) (x y : ParamTower γ n) :
    SedenionJordan.symMul (ParamTower.herm2Matrix α β x) (ParamTower.herm2Matrix α' β' y) =
      SedenionJordan.symMul (ParamTower.herm2Matrix α' β' y) (ParamTower.herm2Matrix α β x) := by
  rw [ParamTower.symMul_herm2Matrix, ParamTower.symMul_herm2Matrix, ParamTower.form_comm y x,
    mul_right_comm 2 α' α, mul_right_comm 2 β' β, add_comm ((α' + β') • x)]

/-- Closure of `H_2(V)` under `symMul` for every `R`-submodule `V ⊆ ParamTower γ n` (including
every `(n + 5)`-dimensional norm-multiplicative subspace). -/
theorem ParamTower.symMul_herm2Matrix_mem_submodule (V : Submodule R (ParamTower γ n))
    (α β α' β' : R) {x y : ParamTower γ n} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ α'' β'' : R, ∃ z ∈ V,
      SedenionJordan.symMul (ParamTower.herm2Matrix α β x) (ParamTower.herm2Matrix α' β' y) =
        ParamTower.herm2Matrix α'' β'' z :=
  ⟨2 * α * α' + 2 * ParamTower.form x y, 2 * β * β' + 2 * ParamTower.form x y,
    (α + β) • y + (α' + β') • x, V.add_mem (V.smul_mem _ hy) (V.smul_mem _ hx),
    ParamTower.symMul_herm2Matrix α β α' β' x y⟩

/-- **Spin-factor Jordan identity on `H_2(ParamTower γ n)` at every level `n ≥ 0`**: for every
commutative ring `R` with trivial star, every parameter vector `γ`, and every `X, Y ∈ H_2`,
`(X² ∘ Y) ∘ X = X² ∘ (Y ∘ X)` holds identically (contrasting with `H_3(Tower ℤ 4)` in
`SedenionJordanWitness.lean`). -/
theorem ParamTower.herm2Matrix_jordan (α β α' β' : R) (x y : ParamTower γ n) :
    let X := ParamTower.herm2Matrix (γ := γ) (n := n) α β x
    let Y := ParamTower.herm2Matrix (γ := γ) (n := n) α' β' y
    SedenionJordan.symMul (SedenionJordan.symMul (SedenionJordan.symMul X X) Y) X =
      SedenionJordan.symMul (SedenionJordan.symMul X X) (SedenionJordan.symMul Y X) := by
  dsimp only
  simp only [ParamTower.symMul_herm2Matrix, ParamTower.form_add_left, ParamTower.form_add_right,
    ParamTower.form_smul_left, ParamTower.form_smul_right, ParamTower.form_comm y x]
  congr 1
  · ring
  · ring
  · module

/-- A `2 × 2` Hermitian matrix over the standard tower `Tower R n` with scalar diagonal `(α, β)`
and off-diagonal `x`. -/
def Tower.herm2Matrix (α β : R) (x : Tower R n) : Matrix (Fin 2) (Fin 2) (Tower R n) :=
  !![α • (1 : Tower R n), x; star x, β • (1 : Tower R n)]

private theorem map_symMul_equivTower {n : ℕ}
    (M N : Matrix (Fin 2) (Fin 2) (ParamTower (fun _ => (-1 : R)) n)) :
    let e := ParamTower.equivTower (R := R) (γ := fun _ => (-1 : R)) (k := n) (fun _ _ => rfl)
    SedenionJordan.symMul (M.map e) (N.map e) = (SedenionJordan.symMul M N).map e := by
  intro e
  ext i j
  simp only [SedenionJordan.symMul, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    Fin.sum_univ_two, map_add, map_mul]

private theorem map_herm2Matrix_equivTower (α β : R) (x : Tower R n) :
    let e := ParamTower.equivTower (R := R) (γ := fun _ => (-1 : R)) (k := n) (fun _ _ => rfl)
    (ParamTower.herm2Matrix (γ := fun _ => (-1 : R)) (n := n) α β (e.symm x)).map e =
      Tower.herm2Matrix α β x := by
  intro e
  ext i j
  revert i j
  refine fin2_cases ?_ ?_ <;> refine fin2_cases ?_ ?_ <;>
    simp only [Matrix.map_apply, ParamTower.herm2Matrix, Tower.herm2Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rfl

/-- **Spin-factor Jordan identity on `H_2(Tower R n)` at every level `n ≥ 0`**: transported
directly from `ParamTower.herm2Matrix_jordan` along `ParamTower.equivTower`. -/
theorem Tower.herm2Matrix_jordan (α β α' β' : R) (x y : Tower R n) :
    let X := Tower.herm2Matrix (R := R) (n := n) α β x
    let Y := Tower.herm2Matrix (R := R) (n := n) α' β' y
    SedenionJordan.symMul (SedenionJordan.symMul (SedenionJordan.symMul X X) Y) X =
      SedenionJordan.symMul (SedenionJordan.symMul X X) (SedenionJordan.symMul Y X) := by
  dsimp only
  let e := ParamTower.equivTower (R := R) (γ := fun _ => (-1 : R)) (k := n) (fun _ _ => rfl)
  rw [← map_herm2Matrix_equivTower α β x, ← map_herm2Matrix_equivTower α' β' y]
  simp only [map_symMul_equivTower]
  exact congrArg (fun M => M.map e)
    (ParamTower.herm2Matrix_jordan (γ := fun _ => (-1 : R)) α β α' β' (e.symm x) (e.symm y))

end SpinFactorJordan

end CayleyDickson
