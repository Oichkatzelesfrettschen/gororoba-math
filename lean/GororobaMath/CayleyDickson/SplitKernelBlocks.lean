/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AssociatorSpace
public import GororobaMath.CayleyDickson.TraceForm

/-!
# The kernel of left multiplication over a ring with a square root of `-1`: two blocks

Convention: the product of `Tower R k` is the Cayley-Dickson product
`(p, q) (c, d) = (p c - star d q, d p + q star c)` of `GororobaMath.CayleyDickson.Basic`, with the
identity as the star of `R`; `mulLeft R k p` is `x ↦ p * x` and `mulRight R k q` is
`x ↦ x * q`. An element is pure when `star x = -x`.

Let `I * I = -1` in `R` and let `2` be invertible. For pure `p`, `q` and `y = star d` the equation
`(p, q) (c, d) = 0` reads `p c - y q = 0` and `p y + c q = 0`. In the coordinates `u = c + I y` and
`v = c - I y` the two equations separate: `p u + I (u q) = 0` and `p v - I (v q) = 0`. The kernel of
left multiplication by `(p, q)` is therefore the product of the kernels of the two blocks
`L p + I R q` and `L p - I R q` of half the size. With scalar parts `a` and `b` added to `p` and `q`
the blocks couple through `a + I b` and `a - I b`.

Over the reals the blocks live over the complex numbers and are conjugate, so one of them gives the
nullity with a factor `2`: `Tower.finrank_ker_mulLeft_mk_eq` of
`GororobaMath.CayleyDickson.MorenoKernel`. Over a ring that holds `I` the two blocks are
independent, and the one-block formula fails: `GororobaMath.CayleyDickson.SedenionNullityBound` has
operands at level 4 whose blocks have nullities `6` and `4`.

## Main results

* `Tower.kerBlock`: the block `L p + I R q`.
* `Tower.splitCoord`: the coordinates `(c + I star d, c - I star d)` of `(c, d)`.
* `Tower.mk_add_mul_eq_zero_iff`: the coupled system of an element with scalar parts.
* `Tower.mk_mul_eq_zero_iff_kerBlock`: the separated system of a pair of pure elements.
* `Tower.kerMulLeftEquiv`, `Tower.finrank_ker_mulLeft_mk_eq_add`: the kernel is the product of the
  kernels of the two blocks, and over a field the nullities add.
* `Tower.kerBlock_one`, `Tower.kerBlock_apply_of_star_eq_neg`: the block sends `1` to `p + I q` and
  a pure `x` to `(p - I q) x` minus a multiple of `1`, the bordered form of left multiplication by
  `p - I q` on the pure elements.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

universe u

section Ring

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The block `x ↦ p * x + I • (x * q)` of the kernel system. -/
def kerBlock (I : R) (p q : Tower R k) : Tower R k →ₗ[R] Tower R k :=
  mulLeft R k p + I • mulRight R k q

@[simp] theorem kerBlock_apply (I : R) (p q x : Tower R k) :
    kerBlock I p q x = p * x + I • (x * q) := rfl

theorem kerBlock_one (I : R) (p q : Tower R k) : kerBlock I p q 1 = p + I • q := by
  rw [kerBlock_apply, mul_one, one_mul]

/-- For pure `x` and `q` the products `x * q` and `q * x` add to twice the scalar `re (q * x)`. -/
theorem mul_add_mul_eq_re_smul_one {q x : Tower R k} (hq : star q = -q) (hx : star x = -x) :
    x * q + q * x = (2 * re k (q * x)) • (1 : Tower R k) := by
  rw [← star_add_self k (q * x), star_mul, hq, hx, neg_mul_neg]

/-- On a pure element the block is left multiplication by `p - I q` up to a multiple of `1`. -/
theorem kerBlock_apply_of_star_eq_neg (I : R) {p q x : Tower R k} (hq : star q = -q)
    (hx : star x = -x) :
    kerBlock I p q x = (p - I • q) * x + (I * (2 * re k (q * x))) • (1 : Tower R k) := by
  rw [kerBlock_apply, sub_mul, smul_mul_assoc', mul_smul, ← mul_add_mul_eq_re_smul_one hq hx]
  module

/-- The coordinates `(c + I star d, c - I star d)` of the pair `(c, d)`. -/
def splitCoord {I : R} (hI : I * I = -1) [Invertible (2 : R)] (k : ℕ) :
    Tower R (k + 1) ≃ₗ[R] Tower R k × Tower R k where
  toFun y := (CayleyDickson.re (A := Tower R k) y + I • star (CayleyDickson.im (A := Tower R k) y),
    CayleyDickson.re (A := Tower R k) y - I • star (CayleyDickson.im (A := Tower R k) y))
  map_add' x y := by
    change (_ + _ + I • star (_ + _), _ + _ - I • star (_ + _)) = _
    rw [star_add]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.mk_add_mk] <;> module
  map_smul' r y := by
    change (r • _ + I • star (r • _), r • _ - I • star (r • _)) = _
    rw [star_smul']
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, RingHom.id_apply] <;> module
  invFun w := mk (⅟(2 : R) • (w.1 + w.2)) (star ((-(⅟(2 : R) * I)) • (w.1 - w.2)))
  left_inv y := by
    obtain ⟨c, d⟩ := y
    have h2 : ⅟(2 : R) * 2 = 1 := invOf_mul_self 2
    change mk _ _ = mk c d
    refine mk_inj.2 ⟨?_, ?_⟩
    · linear_combination (norm := module) h2 • c
    · rw [star_smul', star_sub, star_add, star_sub, star_smul', star_star]
      linear_combination (norm := module) h2 • d - (⅟(2 : R) * 2) • (hI • d)
  right_inv w := by
    obtain ⟨u, v⟩ := w
    have h2 : ⅟(2 : R) * 2 = 1 := invOf_mul_self 2
    change (⅟(2 : R) • (u + v) + I • star (star ((-(⅟(2 : R) * I)) • (u - v))),
      ⅟(2 : R) • (u + v) - I • star (star ((-(⅟(2 : R) * I)) • (u - v)))) = (u, v)
    rw [star_star]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · linear_combination (norm := module) h2 • u - ⅟(2 : R) • (hI • (u - v))
    · linear_combination (norm := module) h2 • v + ⅟(2 : R) • (hI • (u - v))

theorem splitCoord_mk {I : R} (hI : I * I = -1) [Invertible (2 : R)] (c d : Tower R k) :
    splitCoord hI k (mk c d) = (c + I • star d, c - I • star d) := rfl

/-- The kernel system of `(a + p, b + q)` with scalars `a`, `b` and pure `p`, `q`, in the split
coordinates: `(a + I b) u + (L p - I R q) v = 0` and `(L p + I R q) u + (a - I b) v = 0`. -/
theorem mk_add_mul_eq_zero_iff {I : R} (hI : I * I = -1) [Invertible (2 : R)] (a b : R)
    {p q : Tower R k} (hp : star p = -p) (hq : star q = -q) (y : Tower R (k + 1)) :
    mk (a • 1 + p) (b • 1 + q) * y = 0 ↔
      (a + I * b) • (splitCoord hI k y).1 + kerBlock (-I) p q (splitCoord hI k y).2 = 0 ∧
        kerBlock I p q (splitCoord hI k y).1 + (a - I * b) • (splitCoord hI k y).2 = 0 := by
  obtain ⟨c, d, rfl⟩ : ∃ c d, y = mk c d := ⟨CayleyDickson.re (A := Tower R k) y,
    CayleyDickson.im (A := Tower R k) y, rfl⟩
  have h2 : ⅟(2 : R) * 2 = 1 := invOf_mul_self 2
  rw [splitCoord_mk, mk_mul_mk, zero_eq_mk, mk_inj]
  have hstar : d * (a • 1 + p) + (b • 1 + q) * star c = 0 ↔
      a • star d - p * star d + b • c - c * q = 0 := by
    rw [← star_eq_zero, star_add, star_mul, star_mul, star_star, star_add, star_add, star_smul',
      star_smul', star_one, hp, hq, add_mul, mul_add, smul_mul_assoc', mul_smul_comm', one_mul,
      mul_one, neg_mul, mul_neg]
    constructor <;> intro h <;> rw [← h] <;> abel
  have hfst : (a • 1 + p) * c - star d * (b • 1 + q) =
      a • c + p * c - b • star d - star d * q := by
    rw [add_mul, mul_add, smul_mul_assoc', mul_smul_comm', one_mul, mul_one]
    abel
  rw [hstar, hfst]
  simp only [kerBlock_apply, mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm', smul_mul_assoc']
  set y := star d
  constructor
  · rintro ⟨h, h'⟩
    constructor
    · linear_combination (norm := module) h + I • h' + hI • (b • y + y * q)
    · linear_combination (norm := module) h - I • h' + hI • (b • y + y * q)
  · rintro ⟨h, h'⟩
    constructor
    · linear_combination (norm := module) ⅟(2 : R) • (h + h') -
        h2 • (a • c + p * c - (b • y + y * q)) - (⅟(2 : R) * 2) • (hI • (b • y + y * q))
    · linear_combination (norm := module) (-(⅟(2 : R) * I)) • (h - h') -
        h2 • (a • y - p * y + b • c - c * q) +
        (⅟(2 : R) * 2) • (hI • (a • y - p * y + b • c - c * q))

/-- For pure `p` and `q` the kernel system of `(p, q)` separates into the two blocks. -/
theorem mk_mul_eq_zero_iff_kerBlock {I : R} (hI : I * I = -1) [Invertible (2 : R)]
    {p q : Tower R k} (hp : star p = -p) (hq : star q = -q) (y : Tower R (k + 1)) :
    mk p q * y = 0 ↔
      kerBlock I p q (splitCoord hI k y).1 = 0 ∧ kerBlock (-I) p q (splitCoord hI k y).2 = 0 := by
  have h := mk_add_mul_eq_zero_iff hI 0 0 hp hq y
  simp only [zero_smul, zero_add, mul_zero, sub_zero, add_zero] at h
  rw [h, and_comm]

/-- For pure `p` and `q` the kernel of left multiplication by `(p, q)` is the product of the kernels
of the blocks `L p + I R q` and `L p - I R q`. -/
def kerMulLeftEquiv {I : R} (hI : I * I = -1) [Invertible (2 : R)] {p q : Tower R k}
    (hp : star p = -p) (hq : star q = -q) :
    LinearMap.ker (mulLeft R (k + 1) (mk p q)) ≃ₗ[R]
      LinearMap.ker (kerBlock I p q) × LinearMap.ker (kerBlock (-I) p q) where
  toFun y := (⟨(splitCoord hI k y.1).1, ((mk_mul_eq_zero_iff_kerBlock hI hp hq y.1).1 y.2).1⟩,
    ⟨(splitCoord hI k y.1).2, ((mk_mul_eq_zero_iff_kerBlock hI hp hq y.1).1 y.2).2⟩)
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
  map_smul' r y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
  invFun w := ⟨(splitCoord hI k).symm (w.1.1, w.2.1),
    (mk_mul_eq_zero_iff_kerBlock hI hp hq _).2 (by
      rw [LinearEquiv.apply_symm_apply]
      exact ⟨w.1.2, w.2.2⟩)⟩
  left_inv y := Subtype.ext ((splitCoord hI k).symm_apply_apply y.1)
  right_inv w := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp

end Ring

section Field

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- Over a field with `2 ≠ 0` and `I * I = -1`, the nullity of a pair `(p, q)` of pure elements is
the sum of the nullities of the blocks `L p + I R q` and `L p - I R q`. -/
theorem finrank_ker_mulLeft_mk_eq_add (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {p q : Tower K k} (hp : star p = -p) (hq : star q = -q) :
    finrank K (LinearMap.ker (mulLeft K (k + 1) (mk p q))) =
      finrank K (LinearMap.ker (kerBlock I p q)) +
        finrank K (LinearMap.ker (kerBlock (-I) p q)) := by
  have := invertibleOfNonzero h2
  rw [(kerMulLeftEquiv hI hp hq).finrank_eq, finrank_prod]

end Field

end Tower

end CayleyDickson
