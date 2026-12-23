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
`ParamTower.normSq` to `TauCeti.Octonion.norm`. When `2` is invertible in `R` (`[Invertible (2 : R)]`),
`paramTowerEquivZorn` upgrades it to a ring equivalence. The invertibility of `2` is sharp: over
`ℤ`, the primitive idempotent `⟨1, 0, 0, 0⟩ : TauCeti.Octonion ℤ` has odd trace `1`, whereas every
element of `ParamTower _ 3` over `ℤ` satisfies `star x + x = (2 * re x) • 1` and thus has even
trace.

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

variable (R : Type*) [CommRing R] [StarRing R] [TrivialStar R]

/-- Doubling parameters `(γ 0, γ 1, γ 2) = (-1, -1, 1)` for the split octonion algebra
`Cay(ℍ, +1)` in `CayleyDickson.ParamTower`. -/
def splitOctonionGamma : ℕ → R := fun i => if i = 2 then 1 else -1

variable {R}

/-- Extract the eight scalar coordinates of an element of `ParamTower γ 3` from its nested pair
representation `(((x₀, x₁), (x₂, x₃)), ((x₄, x₅), (x₆, x₇)))`. -/
private def ptToZornFun (x : ParamTower (splitOctonionGamma R) 3) : Octonion R :=
  let x0 : R := x.1.1.1
  let x1 : R := x.1.1.2
  let x2 : R := x.1.2.1
  let x3 : R := x.1.2.2
  let x4 : R := x.2.1.1
  let x5 : R := x.2.1.2
  let x6 : R := x.2.2.1
  let x7 : R := x.2.2.2
  ⟨x0 + x4, x0 - x4, ![x5 - x1, x6 - x2, x7 - x3], ![x5 + x1, x6 + x2, x7 + x3]⟩

private theorem ptToZornFun_add (x y : ParamTower (splitOctonionGamma R) 3) :
    ptToZornFun (x + y) = ptToZornFun x + ptToZornFun y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
  · change (x0 + y0) + (x4 + y4) = (x0 + x4) + (y0 + y4); ring
  · change (x0 + y0) - (x4 + y4) = (x0 - x4) + (y0 - y4); ring
  · fin_cases i <;>
      simp only [ptToZornFun, add_v, Pi.add_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      change (_ + _) - (_ + _) = (_ - _) + (_ - _) <;> ring
  · fin_cases i <;>
      simp only [ptToZornFun, add_w, Pi.add_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      change (_ + _) + (_ + _) = (_ + _) + (_ + _) <;> ring

private theorem ptToZornFun_one : ptToZornFun (1 : ParamTower (splitOctonionGamma R) 3) = 1 := by
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
  · change (1 : R) + 0 = 1; ring
  · change (1 : R) - 0 = 1; ring
  · fin_cases i <;>
      simp only [ptToZornFun, one_v, Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      change (0 : R) - 0 = 0 <;> ring
  · fin_cases i <;>
      simp only [ptToZornFun, one_w, Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      change (0 : R) + 0 = 0 <;> ring

private theorem ptToZornFun_mul (x y : ParamTower (splitOctonionGamma R) 3) :
    ptToZornFun (x * y) = ptToZornFun x * ptToZornFun y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  have hm : ∀ (a : R), star a = a := star_trivial
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
  · simp only [ptToZornFun, mul_a, Matrix.vec3_dotProduct, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ParamTower.mk_mul_mk, splitOctonionGamma,
      ParamTower.star_mk, Tower.star_mk, hm, ParamTower.add_mk, ParamTower.neg_mk,
      ParamTower.smul_mk]
    change _ = _
    dsimp [HMul.hMul, Mul.mul, ParamTower.mulAux, HSMul.hSMul, SMul.smul, Star.star,
      Tower.star_mk, Tower.mk, CayleyDickson.mk]
    simp only [hm, smul_eq_mul]
    ring
  · simp only [ptToZornFun, mul_b, Matrix.vec3_dotProduct, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ParamTower.mk_mul_mk, splitOctonionGamma,
      ParamTower.star_mk, Tower.star_mk, hm, ParamTower.add_mk, ParamTower.neg_mk,
      ParamTower.smul_mk]
    dsimp [HMul.hMul, Mul.mul, ParamTower.mulAux, HSMul.hSMul, SMul.smul, Star.star,
      Tower.star_mk, Tower.mk, CayleyDickson.mk]
    simp only [hm, smul_eq_mul]
    ring
  · fin_cases i <;>
      simp only [ptToZornFun, mul_v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cross_apply, Matrix.vecHead, Matrix.vecTail, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ParamTower.mk_mul_mk,
        splitOctonionGamma, ParamTower.star_mk, Tower.star_mk, hm, ParamTower.add_mk,
        ParamTower.neg_mk, ParamTower.smul_mk] <;>
      dsimp [HMul.hMul, Mul.mul, ParamTower.mulAux, HSMul.hSMul, SMul.smul, Star.star,
        Tower.star_mk, Tower.mk, CayleyDickson.mk] <;>
      simp only [hm, smul_eq_mul] <;>
      ring
  · fin_cases i <;>
      simp only [ptToZornFun, mul_w, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cross_apply, Matrix.vecHead, Matrix.vecTail, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ParamTower.mk_mul_mk,
        splitOctonionGamma, ParamTower.star_mk, Tower.star_mk, hm, ParamTower.add_mk,
        ParamTower.neg_mk, ParamTower.smul_mk] <;>
      dsimp [HMul.hMul, Mul.mul, ParamTower.mulAux, HSMul.hSMul, SMul.smul, Star.star,
        Tower.star_mk, Tower.mk, CayleyDickson.mk] <;>
      simp only [hm, smul_eq_mul] <;>
      ring

/-- Unital ring homomorphism from the split octonion `ParamTower (-1, -1, 1) 3` into Zorn vector
matrices `TauCeti.Octonion R`. -/
def paramTowerToZorn : ParamTower (splitOctonionGamma R) 3 →+* Octonion R where
  toFun := ptToZornFun
  map_one' := ptToZornFun_one
  map_mul' := ptToZornFun_mul
  map_zero' := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
    · change (0 : R) + 0 = 0; ring
    · change (0 : R) - 0 = 0; ring
    · fin_cases i <;>
        simp only [ptToZornFun, zero_v, Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        change (0 : R) - 0 = 0 <;> ring
    · fin_cases i <;>
        simp only [ptToZornFun, zero_w, Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        change (0 : R) + 0 = 0 <;> ring
  map_add' := ptToZornFun_add

/-- `paramTowerToZorn` is `R`-linear. -/
theorem paramTowerToZorn_smul (r : R) (x : ParamTower (splitOctonionGamma R) 3) :
    paramTowerToZorn (r • x) = r • paramTowerToZorn x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
  · change r * x0 + r * x4 = r * (x0 + x4); ring
  · change r * x0 - r * x4 = r * (x0 - x4); ring
  · fin_cases i <;>
      simp only [paramTowerToZorn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ptToZornFun,
        smul_v, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      change r * _ - r * _ = r * (_ - _) <;> ring
  · fin_cases i <;>
      simp only [paramTowerToZorn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ptToZornFun,
        smul_w, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      change r * _ + r * _ = r * (_ + _) <;> ring

/-- `paramTowerToZorn` intertwines `star` and `TauCeti.Octonion.conj`. -/
theorem paramTowerToZorn_star (x : ParamTower (splitOctonionGamma R) 3) :
    paramTowerToZorn (star x) = conj (paramTowerToZorn x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  have hm : ∀ (a : R), star a = a := star_trivial
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
  · change star x0 + -x4 = x0 - x4; rw [hm]; ring
  · change star x0 - -x4 = x0 + x4; rw [hm]; ring
  · fin_cases i <;>
      simp only [paramTowerToZorn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ptToZornFun,
        conj_v, Pi.neg_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      change -_ - -_ = -(_ - _) <;> ring
  · fin_cases i <;>
      simp only [paramTowerToZorn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ptToZornFun,
        conj_w, Pi.neg_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      change -_ + -_ = -(_ + _) <;> ring

/-- `paramTowerToZorn` preserves the quadratic norm. -/
theorem norm_paramTowerToZorn (x : ParamTower (splitOctonionGamma R) 3) :
    norm (paramTowerToZorn x) = ParamTower.normSq x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [norm_def, paramTowerToZorn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    ptToZornFun, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ParamTower.normSq, ParamTower.form, splitOctonionGamma]
  ring

end Hom

section Equiv

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] [Invertible (2 : R)]

/-- Inverse map from Zorn vector matrices `TauCeti.Octonion R` to `ParamTower (-1, -1, 1) 3`,
using `⅟2`. -/
private def zornToPtFun (z : Octonion R) : ParamTower (splitOctonionGamma R) 3 :=
  let h : R := ⅟(2 : R)
  ParamTower.mk
    (ParamTower.mk
      (ParamTower.mk (h * (z.a + z.b)) (h * (z.w 0 - z.v 0)))
      (ParamTower.mk (h * (z.w 1 - z.v 1)) (h * (z.w 2 - z.v 2))))
    (ParamTower.mk
      (ParamTower.mk (h * (z.a - z.b)) (h * (z.w 0 + z.v 0)))
      (ParamTower.mk (h * (z.w 1 + z.v 1)) (h * (z.w 2 + z.v 2))))

/-- Ring equivalence `ParamTower (-1, -1, 1) 3 ≃+* TauCeti.Octonion R` whenever `2` is invertible
in `R` (including `ℝ`, `ℚ`, `ℂ`, and `ZMod p` for odd primes `p`). -/
def paramTowerEquivZorn : ParamTower (splitOctonionGamma R) 3 ≃+* Octonion R :=
  RingEquiv.ofHomInv paramTowerToZorn
    { toFun := zornToPtFun
      map_one' := by
        have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
        change ParamTower.mk
            (ParamTower.mk
              (ParamTower.mk (⅟(2 : R) * (1 + 1)) (⅟(2 : R) * (0 - 0)))
              (ParamTower.mk (⅟(2 : R) * (0 - 0)) (⅟(2 : R) * (0 - 0))))
            (ParamTower.mk
              (ParamTower.mk (⅟(2 : R) * (1 - 1)) (⅟(2 : R) * (0 + 0)))
              (ParamTower.mk (⅟(2 : R) * (0 + 0)) (⅟(2 : R) * (0 + 0)))) =
          ParamTower.mk (ParamTower.mk (ParamTower.mk 1 0) (ParamTower.mk 0 0))
            (ParamTower.mk (ParamTower.mk 0 0) (ParamTower.mk 0 0))
        simp only [one_add_one_eq_two, h2, sub_self, add_zero, mul_zero]
      map_mul' := fun z₁ z₂ => by
        have hleft : ∀ u : ParamTower (splitOctonionGamma R) 3,
            zornToPtFun (paramTowerToZorn u) = u := by
          intro u
          rcases u with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
          have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
          simp only [zornToPtFun, paramTowerToZorn, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, ptToZornFun, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, ParamTower.mk_inj]
          refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
            linear_combination (norm := ring) _ * h2
        have hright : ∀ w : Octonion R, paramTowerToZorn (zornToPtFun w) = w := by
          intro w
          have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
          refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
          · change ⅟(2 : R) * (w.a + w.b) + ⅟(2 : R) * (w.a - w.b) = w.a
            linear_combination w.a * h2
          · change ⅟(2 : R) * (w.a + w.b) - ⅟(2 : R) * (w.a - w.b) = w.b
            linear_combination w.b * h2
          · fin_cases i <;>
              simp only [paramTowerToZorn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                ptToZornFun, zornToPtFun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
              linear_combination w.v _ * h2
          · fin_cases i <;>
              simp only [paramTowerToZorn, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                ptToZornFun, zornToPtFun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
              linear_combination w.w _ * h2
        rw [← hleft (zornToPtFun z₁ * zornToPtFun z₂), map_mul, hright, hright]
      map_zero' := by
        simp only [zornToPtFun, zero_a, zero_b, zero_v, zero_w, Pi.zero_apply, add_zero,
          sub_self, mul_zero]
        rfl
      map_add' := fun z₁ z₂ => by
        simp only [zornToPtFun, add_a, add_b, add_v, add_w, Pi.add_apply, ParamTower.add_mk,
          ParamTower.mk_inj]
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> ring }
    (by
      ext x
      rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
      have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
      simp only [RingHom.comp_apply, RingHom.id_apply, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, zornToPtFun, paramTowerToZorn, ptToZornFun, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ParamTower.mk_inj]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
        linear_combination (norm := ring) _ * h2)
    (by
      ext z
      · have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
        change ⅟(2 : R) * (z.a + z.b) + ⅟(2 : R) * (z.a - z.b) = z.a
        linear_combination z.a * h2
      · have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
        change ⅟(2 : R) * (z.a + z.b) - ⅟(2 : R) * (z.a - z.b) = z.b
        linear_combination z.b * h2
      · funext i
        have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
        fin_cases i <;>
          simp only [RingHom.comp_apply, RingHom.id_apply, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, paramTowerToZorn, ptToZornFun, zornToPtFun, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          linear_combination z.v _ * h2
      · funext i
        have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
        fin_cases i <;>
          simp only [RingHom.comp_apply, RingHom.id_apply, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, paramTowerToZorn, ptToZornFun, zornToPtFun, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          linear_combination z.w _ * h2)

end Equiv

end TauCeti.Octonion
