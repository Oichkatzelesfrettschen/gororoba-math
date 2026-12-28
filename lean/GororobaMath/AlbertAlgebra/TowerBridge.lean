/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.AlbertAlgebra.Support.ZornOctonion
public import GororobaMath.CayleyDickson.ParameterTower

/-!
# Bridge from `CayleyDickson.ParamTower` to `TauCeti.Octonion` (Zorn split octonions)

`TauCeti.Octonion R` (`AlbertAlgebra/Support/ZornOctonion.lean`) models the split octonions over
any commutative ring `R` as Zorn vector matrices `⟨a, b, v, w⟩` with norm `a * b - v ⬝ᵥ w`.
`CayleyDickson.ParamTower (splitOctonionGamma R) 3` (`CayleyDickson/ParameterTower.lean`) doubles
`R` three times with parameters `(γ 0, γ 1, γ 2) = (-1, -1, 1)`, yielding the diagonal norm form
`x₀² + x₁² + x₂² + x₃² - x₄² - x₅² - x₆² - x₇²`.

Over any commutative ring `R` with trivial star, the map
`paramTowerToZorn` sending `(((x₀, x₁), (x₂, x₃)), ((x₄, x₅), (x₆, x₇)))` to

  `a = x₀ + x₄`,   `b = x₀ - x₄`,
  `v = ![x₅ - x₁, x₆ - x₂, x₇ - x₃]`,
  `w = ![x₅ + x₁, x₆ + x₂, x₇ + x₃]`

is an `R`-linear unital ring homomorphism transporting `star` to `TauCeti.Octonion.conj` and
`ParamTower.normSq` to `TauCeti.Octonion.norm`. When `2` is invertible in `R`
(`[Invertible (2 : R)]`), `paramTowerEquivZorn` upgrades it to a ring equivalence. The
invertibility of `2` is sharp for `paramTowerToZorn`: over `ℤ`, every image element has diagonal
sum `a + b = (x₀ + x₄) + (x₀ - x₄) = 2 * x₀`, which is even, whereas the primitive idempotent
`⟨1, 0, 0, 0⟩ : TauCeti.Octonion ℤ` has `a + b = 1` and therefore lies outside the image.

## Main results

* `TauCeti.Octonion.splitOctonionGamma`: parameter sequence `(-1, -1, 1, -1, ...)`.
* `TauCeti.Octonion.paramTowerToZorn`: `R`-linear ring homomorphism
  `ParamTower (splitOctonionGamma R) 3 →+* TauCeti.Octonion R` preserving conjugation and norm.
* `TauCeti.Octonion.paramTowerEquivZorn`: ring equivalence
  `ParamTower (splitOctonionGamma R) 3 ≃+* TauCeti.Octonion R` under `[Invertible (2 : R)]`.
-/

@[expose] public section

namespace TauCeti.Octonion

open CayleyDickson Matrix

section Hom

private theorem ext_coords {R : Type*} {x y : Octonion R} (ha : x.a = y.a) (hb : x.b = y.b)
    (hv0 : x.v 0 = y.v 0) (hv1 : x.v 1 = y.v 1) (hv2 : x.v 2 = y.v 2)
    (hw0 : x.w 0 = y.w 0) (hw1 : x.w 1 = y.w 1) (hw2 : x.w 2 = y.w 2) : x = y := by
  refine Octonion.ext ha hb (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    exacts [hv0, hv1, hv2]
  · fin_cases i
    exacts [hw0, hw1, hw2]

private theorem vec3_0 {R : Type*} (a b c : R) : (![a, b, c] : Fin 3 → R) 0 = a := rfl
private theorem vec3_1 {R : Type*} (a b c : R) : (![a, b, c] : Fin 3 → R) 1 = b := rfl
private theorem vec3_2 {R : Type*} (a b c : R) : (![a, b, c] : Fin 3 → R) 2 = c := rfl

variable (R : Type*) [CommRing R]

/-- Doubling parameters `(γ 0, γ 1, γ 2) = (-1, -1, 1)` for the split octonion algebra
`Cay(ℍ, +1)` in `CayleyDickson.ParamTower`. -/
def splitOctonionGamma : ℕ → R := fun i => if i = 2 then 1 else -1

variable {R}

private theorem vec3_dot (a0 a1 a2 b0 b1 b2 : R) :
    (![a0, a1, a2] : Fin 3 → R) ⬝ᵥ ![b0, b1, b2] = a0 * b0 + a1 * b1 + a2 * b2 := by
  rw [Matrix.vec3_dotProduct]; rfl

private theorem vec3_cross0 (a0 a1 a2 b0 b1 b2 : R) :
    ((![a0, a1, a2] : Fin 3 → R) ⨯₃ ![b0, b1, b2]) 0 = a1 * b2 - a2 * b1 := by
  rw [cross_apply]; rfl

private theorem vec3_cross1 (a0 a1 a2 b0 b1 b2 : R) :
    ((![a0, a1, a2] : Fin 3 → R) ⨯₃ ![b0, b1, b2]) 1 = a2 * b0 - a0 * b2 := by
  rw [cross_apply]; rfl

private theorem vec3_cross2 (a0 a1 a2 b0 b1 b2 : R) :
    ((![a0, a1, a2] : Fin 3 → R) ⨯₃ ![b0, b1, b2]) 2 = a0 * b1 - a1 * b0 := by
  rw [cross_apply]; rfl

private theorem splitGamma0 : splitOctonionGamma R 0 = -1 := rfl
private theorem splitGamma1 : splitOctonionGamma R 1 = -1 := rfl
private theorem splitGamma2 : splitOctonionGamma R 2 = 1 := rfl

/-- Scalar lift into level `0` of `ParamTower (splitOctonionGamma R)`. -/
def pt0 (x : R) : ParamTower (splitOctonionGamma R) 0 := x

private theorem pt0_normSq (x : R) : ParamTower.normSq (pt0 x) = x * x := rfl

section WithStar

variable [StarRing R]

/-- Construct an element of `ParamTower (splitOctonionGamma R) 3` from its eight `R` coordinates
`(((x₀, x₁), (x₂, x₃)), ((x₄, x₅), (x₆, x₇)))`. -/
def pt3 (x0 x1 x2 x3 x4 x5 x6 x7 : R) : ParamTower (splitOctonionGamma R) 3 :=
  ParamTower.mk
    (ParamTower.mk (ParamTower.mk (pt0 x0) (pt0 x1)) (ParamTower.mk (pt0 x2) (pt0 x3)))
    (ParamTower.mk (ParamTower.mk (pt0 x4) (pt0 x5)) (ParamTower.mk (pt0 x6) (pt0 x7)))

omit [StarRing R] in
theorem exists_pt3 (x : ParamTower (splitOctonionGamma R) 3) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 : R, x = pt3 x0 x1 x2 x3 x4 x5 x6 x7 := by
  obtain ⟨a, b, rfl⟩ := ParamTower.exists_mk x
  obtain ⟨a0, a1, rfl⟩ := ParamTower.exists_mk a
  obtain ⟨b0, b1, rfl⟩ := ParamTower.exists_mk b
  obtain ⟨x0, x1, rfl⟩ := ParamTower.exists_mk a0
  obtain ⟨x2, x3, rfl⟩ := ParamTower.exists_mk a1
  obtain ⟨x4, x5, rfl⟩ := ParamTower.exists_mk b0
  obtain ⟨x6, x7, rfl⟩ := ParamTower.exists_mk b1
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

/-- Map `ParamTower (splitOctonionGamma R) 3 → Octonion R` sending nested pairs to Zorn vector
matrices. -/
def ptToZornFun (x : ParamTower (splitOctonionGamma R) 3) : Octonion R :=
  match x with
  | ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩ =>
    let a0 : R := x0
    let a1 : R := x1
    let a2 : R := x2
    let a3 : R := x3
    let a4 : R := x4
    let a5 : R := x5
    let a6 : R := x6
    let a7 : R := x7
    ⟨a0 + a4, a0 - a4, ![a5 - a1, a6 - a2, a7 - a3], ![a5 + a1, a6 + a2, a7 + a3]⟩

omit [StarRing R] in
theorem ptToZornFun_pt3 (x0 x1 x2 x3 x4 x5 x6 x7 : R) :
    ptToZornFun (pt3 x0 x1 x2 x3 x4 x5 x6 x7) =
      ⟨x0 + x4, x0 - x4, ![x5 - x1, x6 - x2, x7 - x3], ![x5 + x1, x6 + x2, x7 + x3]⟩ := rfl

private theorem pt0_add (x y : R) : pt0 x + pt0 y = pt0 (x + y) := rfl
private theorem pt0_neg (x : R) : -pt0 x = pt0 (-x) := rfl
private theorem pt0_mul (x y : R) : pt0 x * pt0 y = pt0 (x * y) := rfl
private theorem pt0_smul (r x : R) : r • pt0 x = pt0 (r * x) := rfl

theorem ptToZornFun_add (x y : ParamTower (splitOctonionGamma R) 3) :
    ptToZornFun (x + y) = ptToZornFun x + ptToZornFun y := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := exists_pt3 x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := exists_pt3 y
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change (x0 + y0) + (x4 + y4) = (x0 + x4) + (y0 + y4); ring
  · change (x0 + y0) - (x4 + y4) = (x0 - x4) + (y0 - y4); ring
  · change (x5 + y5) - (x1 + y1) = (x5 - x1) + (y5 - y1); ring
  · change (x6 + y6) - (x2 + y2) = (x6 - x2) + (y6 - y2); ring
  · change (x7 + y7) - (x3 + y3) = (x7 - x3) + (y7 - y3); ring
  · change (x5 + y5) + (x1 + y1) = (x5 + x1) + (y5 + y1); ring
  · change (x6 + y6) + (x2 + y2) = (x6 + x2) + (y6 + y2); ring
  · change (x7 + y7) + (x3 + y3) = (x7 + x3) + (y7 + y3); ring

theorem ptToZornFun_zero : ptToZornFun (0 : ParamTower (splitOctonionGamma R) 3) = 0 := by
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | (change (0 : R) + 0 = 0; ring) | (change (0 : R) - 0 = 0; ring)

theorem ptToZornFun_one : ptToZornFun (1 : ParamTower (splitOctonionGamma R) 3) = 1 := by
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change (1 : R) + 0 = 1; ring
  · change (1 : R) - 0 = 1; ring
  · change (0 : R) - 0 = 0; ring
  · change (0 : R) - 0 = 0; ring
  · change (0 : R) - 0 = 0; ring
  · change (0 : R) + 0 = 0; ring
  · change (0 : R) + 0 = 0; ring
  · change (0 : R) + 0 = 0; ring

section TrivialStar

variable [TrivialStar R]

private theorem pt0_star (x : R) : star (pt0 x) = pt0 x := star_trivial x

theorem ptToZornFun_mul (x y : ParamTower (splitOctonionGamma R) 3) :
    ptToZornFun (x * y) = ptToZornFun x * ptToZornFun y := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := exists_pt3 x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := exists_pt3 y
  have hmul :
      pt3 x0 x1 x2 x3 x4 x5 x6 x7 * pt3 y0 y1 y2 y3 y4 y5 y6 y7 =
        pt3
          (x0 * y0 - x1 * y1 - x2 * y2 - x3 * y3 + x4 * y4 + x5 * y5 + x6 * y6 + x7 * y7)
          (x0 * y1 + x1 * y0 + x2 * y3 - x3 * y2 - x4 * y5 + x5 * y4 + x6 * y7 - x7 * y6)
          (x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1 - x4 * y6 - x5 * y7 + x6 * y4 + x7 * y5)
          (x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0 - x4 * y7 + x5 * y6 - x6 * y5 + x7 * y4)
          (x0 * y4 - x1 * y5 - x2 * y6 - x3 * y7 + x4 * y0 + x5 * y1 + x6 * y2 + x7 * y3)
          (x0 * y5 + x1 * y4 - x2 * y7 + x3 * y6 - x4 * y1 + x5 * y0 - x6 * y3 + x7 * y2)
          (x0 * y6 + x1 * y7 + x2 * y4 - x3 * y5 - x4 * y2 + x5 * y3 + x6 * y0 - x7 * y1)
          (x0 * y7 - x1 * y6 + x2 * y5 + x3 * y4 - x4 * y3 - x5 * y2 + x6 * y1 + x7 * y0) := by
    simp only [pt3, ParamTower.mk_mul_mk, ParamTower.star_mk, ParamTower.add_mk, ParamTower.neg_mk,
      ParamTower.smul_mk, splitGamma0, splitGamma1, splitGamma2, pt0_star, pt0_mul, pt0_smul,
      pt0_add, pt0_neg, ParamTower.mk_inj]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
      exact congrArg pt0 (by ring)
  rw [hmul, ptToZornFun_pt3, ptToZornFun_pt3, ptToZornFun_pt3]
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mul_a, vec3_dot]; dsimp only; ring
  · rw [mul_b, vec3_dot]; dsimp only; ring
  · rw [mul_v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only
    rw [vec3_cross0, vec3_0, vec3_0, vec3_0]; ring
  · rw [mul_v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only
    rw [vec3_cross1, vec3_1, vec3_1, vec3_1]; ring
  · rw [mul_v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only
    rw [vec3_cross2, vec3_2, vec3_2, vec3_2]; ring
  · rw [mul_w, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only
    rw [vec3_cross0, vec3_0, vec3_0, vec3_0]; ring
  · rw [mul_w, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only
    rw [vec3_cross1, vec3_1, vec3_1, vec3_1]; ring
  · rw [mul_w, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only
    rw [vec3_cross2, vec3_2, vec3_2, vec3_2]; ring

/-- Unital ring homomorphism from the split octonion tower `ParamTower (splitOctonionGamma R) 3`
into Zorn vector matrices `TauCeti.Octonion R`. -/
def paramTowerToZorn : ParamTower (splitOctonionGamma R) 3 →+* Octonion R where
  toFun := ptToZornFun
  map_one' := ptToZornFun_one
  map_mul' := ptToZornFun_mul
  map_zero' := ptToZornFun_zero
  map_add' := ptToZornFun_add

/-- `paramTowerToZorn` is `R`-linear. -/
theorem paramTowerToZorn_smul (r : R) (x : ParamTower (splitOctonionGamma R) 3) :
    paramTowerToZorn (r • x) = r • paramTowerToZorn x := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := exists_pt3 x
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change r * x0 + r * x4 = r * (x0 + x4); ring
  · change r * x0 - r * x4 = r * (x0 - x4); ring
  · change r * x5 - r * x1 = r * (x5 - x1); ring
  · change r * x6 - r * x2 = r * (x6 - x2); ring
  · change r * x7 - r * x3 = r * (x7 - x3); ring
  · change r * x5 + r * x1 = r * (x5 + x1); ring
  · change r * x6 + r * x2 = r * (x6 + x2); ring
  · change r * x7 + r * x3 = r * (x7 + x3); ring

/-- `paramTowerToZorn` intertwines `star` and `TauCeti.Octonion.conj`. -/
theorem paramTowerToZorn_star (x : ParamTower (splitOctonionGamma R) 3) :
    paramTowerToZorn (star x) = conj (paramTowerToZorn x) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := exists_pt3 x
  have hstar : star (pt3 x0 x1 x2 x3 x4 x5 x6 x7) =
      pt3 x0 (-x1) (-x2) (-x3) (-x4) (-x5) (-x6) (-x7) := by
    simp only [pt3, ParamTower.star_mk, ParamTower.neg_mk, pt0_star, pt0_neg]
  change ptToZornFun (star (pt3 x0 x1 x2 x3 x4 x5 x6 x7)) =
    conj (ptToZornFun (pt3 x0 x1 x2 x3 x4 x5 x6 x7))
  rw [hstar, ptToZornFun_pt3, ptToZornFun_pt3]
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [conj_a]; dsimp only; ring
  · rw [conj_b]; dsimp only; ring
  · rw [conj_v, Pi.neg_apply]; dsimp only; rw [vec3_0, vec3_0]; ring
  · rw [conj_v, Pi.neg_apply]; dsimp only; rw [vec3_1, vec3_1]; ring
  · rw [conj_v, Pi.neg_apply]; dsimp only; rw [vec3_2, vec3_2]; ring
  · rw [conj_w, Pi.neg_apply]; dsimp only; rw [vec3_0, vec3_0]; ring
  · rw [conj_w, Pi.neg_apply]; dsimp only; rw [vec3_1, vec3_1]; ring
  · rw [conj_w, Pi.neg_apply]; dsimp only; rw [vec3_2, vec3_2]; ring

/-- `paramTowerToZorn` preserves the quadratic norm. -/
theorem norm_paramTowerToZorn (x : ParamTower (splitOctonionGamma R) 3) :
    norm (paramTowerToZorn x) = ParamTower.normSq x := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := exists_pt3 x
  change norm (ptToZornFun (pt3 x0 x1 x2 x3 x4 x5 x6 x7)) =
    ParamTower.normSq (pt3 x0 x1 x2 x3 x4 x5 x6 x7)
  rw [ptToZornFun_pt3, norm_def, vec3_dot]
  simp only [pt3, ParamTower.normSq_mk, pt0_normSq, splitGamma0, splitGamma1, splitGamma2]
  ring

end TrivialStar

end WithStar

end Hom

section Equiv

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] [Invertible (2 : R)]

/-- Inverse map from Zorn vector matrices `TauCeti.Octonion R` to
`ParamTower (splitOctonionGamma R) 3`, using `⅟2`. -/
def zornToPtFun (z : Octonion R) : ParamTower (splitOctonionGamma R) 3 :=
  let h : R := ⅟(2 : R)
  pt3
    (h * (z.a + z.b)) (h * (z.w 0 - z.v 0))
    (h * (z.w 1 - z.v 1)) (h * (z.w 2 - z.v 2))
    (h * (z.a - z.b)) (h * (z.w 0 + z.v 0))
    (h * (z.w 1 + z.v 1)) (h * (z.w 2 + z.v 2))

theorem zornToPtFun_left_inv (x : ParamTower (splitOctonionGamma R) 3) :
    zornToPtFun (paramTowerToZorn x) = x := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := exists_pt3 x
  have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
  change pt3
      (⅟(2 : R) * ((x0 + x4) + (x0 - x4))) (⅟(2 : R) * ((x5 + x1) - (x5 - x1)))
      (⅟(2 : R) * ((x6 + x2) - (x6 - x2))) (⅟(2 : R) * ((x7 + x3) - (x7 - x3)))
      (⅟(2 : R) * ((x0 + x4) - (x0 - x4))) (⅟(2 : R) * ((x5 + x1) + (x5 - x1)))
      (⅟(2 : R) * ((x6 + x2) + (x6 - x2))) (⅟(2 : R) * ((x7 + x3) + (x7 - x3))) =
    pt3 x0 x1 x2 x3 x4 x5 x6 x7
  have h0 : ⅟(2 : R) * ((x0 + x4) + (x0 - x4)) = x0 := by linear_combination x0 * h2
  have h1 : ⅟(2 : R) * ((x5 + x1) - (x5 - x1)) = x1 := by linear_combination x1 * h2
  have h2' : ⅟(2 : R) * ((x6 + x2) - (x6 - x2)) = x2 := by linear_combination x2 * h2
  have h3 : ⅟(2 : R) * ((x7 + x3) - (x7 - x3)) = x3 := by linear_combination x3 * h2
  have h4 : ⅟(2 : R) * ((x0 + x4) - (x0 - x4)) = x4 := by linear_combination x4 * h2
  have h5 : ⅟(2 : R) * ((x5 + x1) + (x5 - x1)) = x5 := by linear_combination x5 * h2
  have h6 : ⅟(2 : R) * ((x6 + x2) + (x6 - x2)) = x6 := by linear_combination x6 * h2
  have h7 : ⅟(2 : R) * ((x7 + x3) + (x7 - x3)) = x7 := by linear_combination x7 * h2
  rw [h0, h1, h2', h3, h4, h5, h6, h7]

theorem zornToPtFun_right_inv (z : Octonion R) :
    paramTowerToZorn (zornToPtFun z) = z := by
  have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
  refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change ⅟(2 : R) * (z.a + z.b) + ⅟(2 : R) * (z.a - z.b) = z.a
    linear_combination z.a * h2
  · change ⅟(2 : R) * (z.a + z.b) - ⅟(2 : R) * (z.a - z.b) = z.b
    linear_combination z.b * h2
  · change ⅟(2 : R) * (z.w 0 + z.v 0) - ⅟(2 : R) * (z.w 0 - z.v 0) = z.v 0
    linear_combination z.v 0 * h2
  · change ⅟(2 : R) * (z.w 1 + z.v 1) - ⅟(2 : R) * (z.w 1 - z.v 1) = z.v 1
    linear_combination z.v 1 * h2
  · change ⅟(2 : R) * (z.w 2 + z.v 2) - ⅟(2 : R) * (z.w 2 - z.v 2) = z.v 2
    linear_combination z.v 2 * h2
  · change ⅟(2 : R) * (z.w 0 + z.v 0) + ⅟(2 : R) * (z.w 0 - z.v 0) = z.w 0
    linear_combination z.w 0 * h2
  · change ⅟(2 : R) * (z.w 1 + z.v 1) + ⅟(2 : R) * (z.w 1 - z.v 1) = z.w 1
    linear_combination z.w 1 * h2
  · change ⅟(2 : R) * (z.w 2 + z.v 2) + ⅟(2 : R) * (z.w 2 - z.v 2) = z.w 2
    linear_combination z.w 2 * h2

/-- Ring equivalence `ParamTower (splitOctonionGamma R) 3 ≃+* TauCeti.Octonion R` whenever `2`
is invertible in `R` (including `ℝ`, `ℚ`, `ℂ`, and `ZMod p` for odd primes `p`). -/
def paramTowerEquivZorn : ParamTower (splitOctonionGamma R) 3 ≃+* Octonion R where
  toFun := paramTowerToZorn
  invFun := zornToPtFun
  left_inv := zornToPtFun_left_inv
  right_inv := zornToPtFun_right_inv
  map_mul' := paramTowerToZorn.map_mul'
  map_add' := paramTowerToZorn.map_add'

end Equiv

end TauCeti.Octonion
