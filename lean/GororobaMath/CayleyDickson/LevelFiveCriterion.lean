/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DoublyPureDeterminant
public import GororobaMath.CayleyDickson.SedenionZeroDivisorValuation
public import GororobaMath.CayleyDickson.SplitCoordinates

/-!
# The zero divisors of level 5 over an ordered field

Convention: the product of `Tower K k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`, and
`Tower.mk` builds a pair. `Tower.dot` is the trace form and `Tower.re` the coordinate of `1`; the
star of `K` is the identity. An element of level 5 is `mk a b` with sedenions `a = mk p q` and
`b = mk r s`, and `z = a + i b` collects its coordinates over a square root `i` of `-1`.

The determinant of left multiplication by a doubly pure element is `N ^ 4` times the squares of
`Q(z) G(z)` and of its conjugate (`Tower.det_mulLeft_eq`, `Tower.cofactorPolynomial_four`), with
`Q` the quadratic form and `G = Q ^ 2 - 4 (U V - W ^ 2)` for the seven imaginary coordinates of
each octonion half. At a real `z`, where `b = 0`, `G` is `|a| ^ 4 - 4 w(a) ^ 2`, the polynomial
whose vanishing marks the zero divisors of the sedenions. Over an ordered field `-1` is no
square, so `Q(z) = 0` and `G(z) = 0` are two real equations each. The real case of the criterion is
`Tower.exists_mul_eq_zero_iff_level_five`; the proof here runs it in the algebraic closure of any
field with a partial order that is compatible with addition and in which every square is
nonnegative (`hsq`), as in `GororobaMath.CayleyDickson.SedenionCriterion`.

When `q` and `s` are imaginary too, `G` is the product of the quadratic forms at
`(p - s) + i (q + r)` and `(p + s) + i (r - q)`, so each factor vanishes on an orthogonal pair of
octonions of equal norm. A valuation sees such a pair through
`Tower.exists_orthogonal_sum_sq_eq_val_iff`, and the valuations of `p` and `s` fix that of `p - s`
unless they agree, which gives the exact list of coordinate valuations on that subspace.

## Main results

* `Tower.mk_isLeftZeroDivisor_level_five_iff`: the zero divisors of level 5 over an ordered
  field.
* `Tower.mk_isLeftZeroDivisor_level_five_iff_of_re_eq_zero`: the same for four imaginary octonion
  halves, as three orthogonal pairs of equal norm.
* `Tower.exists_isLeftZeroDivisor_level_five_val_iff`: the coordinate valuations of the latter, over
  square roots of nonnegative elements and a surjective convex valuation.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u w

open Matrix MvPolynomial PfaffianSixteen

section Complex

variable {R : Type u} [CommRing R]

theorem evalAt_cofactorPolynomial_four {z : BitVec 4 → R} (hz : z 0#4 = 0) :
    evalAt z (cofactorPolynomial 4 (by norm_num)) =
      qv (fun n => z (BitVec.ofNat 4 n)) * gv (fun n => z (BitVec.ofNat 4 n)) := by
  let φ : MvPolynomial (NonzeroIndex 4) ℤ →+* R := eval₂Hom (Int.castRingHom R) fun b => z b.1
  have h : (fun n => φ (genericVector 4 (BitVec.ofNat 4 n))) = fun n => z (BitVec.ofNat 4 n) := by
    ext n
    by_cases hn : BitVec.ofNat 4 n = 0#4
    · rw [hn, genericVector_zero, _root_.map_zero, hz]
    · rw [genericVector_of_ne hn]
      exact eval₂_X _ _ _
  change φ (cofactorPolynomial 4 _) = _
  rw [cofactorPolynomial_four, _root_.map_mul, map_qv, map_gv, h]

variable {S : Type w} [CommRing S] (φ : R →+* S) (ε : S)

/-- With `ε ^ 2 = -1` the forms `U`, `V` and `W` of `z = x + ε y` have the real and imaginary parts
of the complex squares and products. -/
theorem uv_add_mul (hε : ε * ε = -1) (x y : ℕ → R) :
    uv (fun n => φ (x n) + ε * φ (y n)) =
      φ (uv x - uv y) + ε * φ (2 * ∑ k ∈ Finset.range 7, x (k + 1) * y (k + 1)) := by
  simp only [uv, _root_.map_sub, _root_.map_mul, _root_.map_sum, map_ofNat, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by linear_combination φ (y (k + 1)) * φ (y (k + 1)) * hε

theorem vv_add_mul (hε : ε * ε = -1) (x y : ℕ → R) :
    vv (fun n => φ (x n) + ε * φ (y n)) =
      φ (vv x - vv y) + ε * φ (2 * ∑ k ∈ Finset.range 7, x (k + 9) * y (k + 9)) := by
  simp only [vv, _root_.map_sub, _root_.map_mul, _root_.map_sum, map_ofNat, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by linear_combination φ (y (k + 9)) * φ (y (k + 9)) * hε

end Complex

section Coordinates

variable {K : Type u} [Field K] [StarRing K]

/-- The coordinate of `a` at the index `n`. -/
noncomputable def coordFour (a : Tower K 4) (n : ℕ) : K := (basis K 4).repr a (BitVec.ofNat 4 n)

theorem coordFour_low (p q : Tower K 3) {k : ℕ} (hk : k < 7) :
    coordFour (mk p q) (k + 1) = (basis K 3).repr p (BitVec.ofNat 3 (k + 1)) := by
  have h : BitVec.ofNat 4 (k + 1) = BitVec.cons false (BitVec.ofNat 3 (k + 1)) := by
    interval_cases k <;> decide
  rw [coordFour, h, repr_mk_cons_false]

theorem coordFour_high (p q : Tower K 3) {k : ℕ} (hk : k < 7) :
    coordFour (mk p q) (k + 9) = (basis K 3).repr q (BitVec.ofNat 3 (k + 1)) := by
  have h : BitVec.ofNat 4 (k + 9) = BitVec.cons true (BitVec.ofNat 3 (k + 1)) := by
    interval_cases k <;> decide
  rw [coordFour, h, repr_mk_cons_true]

theorem coordFour_eight (p q : Tower K 3) : coordFour (mk p q) 8 = re 3 q := by
  have h : BitVec.ofNat 4 8 = BitVec.cons true 0#3 := by decide
  rw [coordFour, h, repr_mk_cons_true, re_eq_repr_zero]

/-- The sum over the seven imaginary coordinates is the trace form without the real part. -/
theorem sum_seven (x y : Tower K 3) :
    ∑ k ∈ Finset.range 7, (basis K 3).repr x (BitVec.ofNat 3 (k + 1)) *
      (basis K 3).repr y (BitVec.ofNat 3 (k + 1)) = dot 3 x y - re 3 x * re 3 y := by
  have h : (Finset.univ : Finset (BitVec 3)) = {0#3, 1#3, 2#3, 3#3, 4#3, 5#3, 6#3, 7#3} := by
    decide
  rw [dot_eq_sum_repr, re_eq_repr_zero, re_eq_repr_zero, h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem sum_low_low (p q r s : Tower K 3) :
    ∑ k ∈ Finset.range 7, coordFour (mk p q) (k + 1) * coordFour (mk r s) (k + 1) =
      dot 3 p r - re 3 p * re 3 r := by
  rw [← sum_seven]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coordFour_low p q (Finset.mem_range.1 hk), coordFour_low r s (Finset.mem_range.1 hk)]

theorem sum_low_high (p q r s : Tower K 3) :
    ∑ k ∈ Finset.range 7, coordFour (mk p q) (k + 1) * coordFour (mk r s) (k + 9) =
      dot 3 p s - re 3 p * re 3 s := by
  rw [← sum_seven]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coordFour_low p q (Finset.mem_range.1 hk), coordFour_high r s (Finset.mem_range.1 hk)]

theorem sum_high_high (p q r s : Tower K 3) :
    ∑ k ∈ Finset.range 7, coordFour (mk p q) (k + 9) * coordFour (mk r s) (k + 9) =
      dot 3 q s - re 3 q * re 3 s := by
  rw [← sum_seven]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coordFour_high p q (Finset.mem_range.1 hk), coordFour_high r s (Finset.mem_range.1 hk)]

/-- The real part of the quartic `G` at `z = a + i b` for `a = mk p q`, `b = mk r s` with
imaginary `p` and `r`. -/
def quarticRe (p q r s : Tower K 3) : K :=
  (dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s)) ^ 2 - (2 * dot 4 (mk p q) (mk r s)) ^ 2 -
    4 * ((dot 3 p p - dot 3 r r) *
        ((dot 3 q q - re 3 q * re 3 q) - (dot 3 s s - re 3 s * re 3 s)) -
      2 * dot 3 p r * (2 * (dot 3 q s - re 3 q * re 3 s)) -
      ((dot 3 p q - dot 3 r s) ^ 2 - (dot 3 p s + dot 3 r q) ^ 2))

/-- The imaginary part of the quartic `G` at `z = a + i b` for `a = mk p q`, `b = mk r s` with
imaginary `p` and `r`. -/
def quarticIm (p q r s : Tower K 3) : K :=
  2 * (dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s)) * (2 * dot 4 (mk p q) (mk r s)) -
    4 * ((dot 3 p p - dot 3 r r) * (2 * (dot 3 q s - re 3 q * re 3 s)) +
      2 * dot 3 p r * ((dot 3 q q - re 3 q * re 3 q) - (dot 3 s s - re 3 s * re 3 s)) -
      2 * (dot 3 p q - dot 3 r s) * (dot 3 p s + dot 3 r q))

variable {L : Type w} [Field L] (φ : K →+* L) (ε : L)

/-- The quadratic form at `z = a + ε b`. -/
theorem qv_eq (hε : ε * ε = -1) {p q r s : Tower K 3} (hp : re 3 p = 0) (hr : re 3 r = 0) :
    qv (fun n => φ (coordFour (mk p q) n) + ε * φ (coordFour (mk r s) n)) =
      φ (dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s)) +
        ε * φ (2 * dot 4 (mk p q) (mk r s)) := by
  have h (z : ℕ → L) : qv z = uv z + z 8 * z 8 + vv z := by
    simp only [qv, uv, vv, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [h, uv_add_mul φ ε hε, vv_add_mul φ ε hε]
  simp only [uv, vv, sum_low_low, sum_high_high, coordFour_eight, dot_mk, hp, hr,
    _root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_zero, map_ofNat]
  linear_combination φ (re 3 s) * φ (re 3 s) * hε

/-- The quartic at `z = a + ε b`. -/
theorem gv_eq (hε : ε * ε = -1) {p q r s : Tower K 3} (hp : re 3 p = 0) (hr : re 3 r = 0) :
    gv (fun n => φ (coordFour (mk p q) n) + ε * φ (coordFour (mk r s) n)) =
      φ (quarticRe p q r s) + ε * φ (quarticIm p q r s) := by
  have hw : wv (fun n => φ (coordFour (mk p q) n) + ε * φ (coordFour (mk r s) n)) =
      φ (dot 3 p q - dot 3 r s) + ε * φ (dot 3 p s + dot 3 r q) := by
    have h1 := sum_low_high p q p q
    have h2 := sum_low_high r s r s
    have h3 := sum_low_high p q r s
    have h4 := sum_low_high r s p q
    simp only [hp, hr, zero_mul, sub_zero] at h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    simp only [wv, _root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      linear_combination φ (coordFour (mk r s) (k + 1)) * φ (coordFour (mk r s) (k + 9)) * hε
  rw [gv, qv_eq φ ε hε hp hr, hw, uv_add_mul φ ε hε, vv_add_mul φ ε hε]
  simp only [uv, vv, sum_low_low, sum_high_high, hp, hr, quarticRe, quarticIm,
    _root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_pow, map_ofNat, mul_zero, sub_zero]
  generalize φ (dot 4 (mk p q) (mk p q)) = x1
  generalize φ (dot 4 (mk r s) (mk r s)) = x2
  generalize φ (dot 4 (mk p q) (mk r s)) = x3
  generalize φ (dot 3 p p) = y1
  generalize φ (dot 3 r r) = y2
  generalize φ (dot 3 p r) = y3
  generalize φ (dot 3 q q) = y4
  generalize φ (dot 3 s s) = y5
  generalize φ (dot 3 q s) = y6
  generalize φ (dot 3 p q) = y7
  generalize φ (dot 3 r s) = y8
  generalize φ (dot 3 p s) = y9
  generalize φ (dot 3 r q) = y0
  generalize φ (re 3 q) = m
  generalize φ (re 3 s) = n
  linear_combination ((2 * x3) ^ 2 - 4 * (2 * y3 * (2 * (y6 - m * n)) - (y9 + y0) ^ 2)) * hε

end Coordinates

section Determinant

variable {F : Type u} [Field F] [StarRing F] [TrivialStar F]

/-- An element is a left zero divisor exactly when the determinant of its left multiplication
vanishes. -/
theorem exists_mul_eq_zero_iff_det {k : ℕ} (y : Tower F k) :
    (∃ x : Tower F k, x ≠ 0 ∧ y * x = 0) ↔ LinearMap.det (mulLeft F k y) = 0 := by
  have h : LinearMap.det (mulLeft F k y) = 0 ↔ LinearMap.ker (mulLeft F k y) ≠ ⊥ := by
    rw [Ne, ← LinearMap.isUnit_iff_ker_eq_bot, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      not_not]
  rw [h, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, LinearMap.mem_ker.2 hy, hx⟩
  · rintro ⟨x, hy, hx⟩
    exact ⟨x, hx, LinearMap.mem_ker.1 hy⟩

end Determinant

section Criterion

variable {K : Type u} [Field K] [PartialOrder K] [IsOrderedAddMonoid K] [StarRing K]
  [TrivialStar K]

omit [StarRing K] [TrivialStar K] in
/-- Over a field with nonnegative squares a square root of `-1` is independent of the image. -/
theorem map_add_mul_map_eq_zero_iff (hsq : ∀ x : K, 0 ≤ x * x) {L : Type w} [Field L]
    (φ : K →+* L) {ε : L} (hε : ε * ε = -1) (x y : K) : φ x + ε * φ y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h1 : φ (x * x + y * y) = 0 := by
      rw [_root_.map_add, _root_.map_mul, _root_.map_mul]
      linear_combination (φ x - ε * φ y) * h + φ y * φ y * hε
    have h2 := (map_eq_zero φ).1 h1
    have h3 := (add_eq_zero_iff_of_nonneg_left (hsq x) (hsq y)).1 h2
    exact ⟨mul_self_eq_zero.1 h3.1, mul_self_eq_zero.1 h3.2⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- **The zero divisors of level 5 over an ordered field.** A nonzero `mk a b` with
`a = mk p q`, `b = mk r s` is a left zero divisor exactly when `a` and `b` are imaginary and one
of two complex equations holds at `z = a + i b`: `Q(z) = 0`, so `|a| = |b|` and `a ⊥ b`, or
`G(z) = 0`. -/
theorem mk_isLeftZeroDivisor_level_five_iff (hsq : ∀ x : K, 0 ≤ x * x) (p q r s : Tower K 3) :
    ((mk (mk p q) (mk r s) : Tower K 5) ≠ 0 ∧
      ∃ x : Tower K 5, x ≠ 0 ∧ mk (mk p q) (mk r s) * x = 0) ↔
    (mk (mk p q) (mk r s) : Tower K 5) ≠ 0 ∧ re 3 p = 0 ∧ re 3 r = 0 ∧
      ((dot 4 (mk p q) (mk p q) = dot 4 (mk r s) (mk r s) ∧ dot 4 (mk p q) (mk r s) = 0) ∨
        (quarticRe p q r s = 0 ∧ quarticIm p q r s = 0)) := by
  refine and_congr_right fun hy => ?_
  have key : re 3 p = 0 → re 3 r = 0 → ((∃ x : Tower K 5, x ≠ 0 ∧ mk (mk p q) (mk r s) * x = 0) ↔
      ((dot 4 (mk p q) (mk p q) = dot 4 (mk r s) (mk r s) ∧ dot 4 (mk p q) (mk r s) = 0) ∨
        (quarticRe p q r s = 0 ∧ quarticIm p q r s = 0))) := by
    intro hp hr
    let _ : StarRing (AlgebraicClosure K) := starRingOfComm
    have _ : TrivialStar (AlgebraicClosure K) := ⟨fun _ => rfl⟩
    let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    obtain ⟨ε, hε⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure K)
    have hε1 : ε * ε = -1 := hε.symm
    have hε2 : -ε * -ε = -1 := by rw [neg_mul_neg, hε1]
    have h2 : (2 : AlgebraicClosure K) ≠ 0 := by
      have h := (map_ne_zero φ).2 (two_ne_zero_of_sq_nonneg hsq)
      rwa [map_ofNat] at h
    have hz (δ : AlgebraicClosure K) (hδ : δ * δ = -1) :
        evalAt (fun a => (basis _ 4).repr (map φ 4 (mk p q)) a +
          δ * (basis _ 4).repr (map φ 4 (mk r s)) a) (cofactorPolynomial 4 (by norm_num)) =
        (φ (dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s)) +
          δ * φ (2 * dot 4 (mk p q) (mk r s))) *
          (φ (quarticRe p q r s) + δ * φ (quarticIm p q r s)) := by
      have h0 : re 4 (mk p q : Tower K 4) = 0 := hp
      have h1 : re 4 (mk r s : Tower K 4) = 0 := hr
      rw [← qv_eq φ δ hδ hp hr, ← gv_eq φ δ hδ hp hr, evalAt_cofactorPolynomial_four]
      · simp only [repr_map]
        rfl
      · rw [← re_eq_repr_zero, ← re_eq_repr_zero, re_map, re_map, h0, h1, _root_.map_zero, mul_zero,
          add_zero]
    have hdet := map_det_mulLeft φ (mk (mk p q) (mk r s) : Tower K 5)
    have hm : map φ 5 (mk (mk p q) (mk r s)) = mk (map φ 4 (mk p q)) (map φ 4 (mk r s)) := rfl
    have hz1 := hz ε hε1
    have hz2 := hz (-ε) hε2
    simp only [neg_mul, ← sub_eq_add_neg] at hz2
    rw [hm, det_mulLeft_eq h2 ε hε1 (by norm_num)
      (by rw [re_map]; exact (congrArg φ hp).trans (_root_.map_zero φ))
      (by rw [re_map]; exact (congrArg φ hr).trans (_root_.map_zero φ)), hz1, hz2, dot_map, dot_map,
      ← _root_.map_add] at hdet
    have hN : dot 4 (mk p q) (mk p q) + dot 4 (mk r s) (mk r s) ≠ 0 := by
      have h := dot_self_ne_zero hsq hy
      rwa [dot_mk] at h
    have e1 := map_add_mul_map_eq_zero_iff hsq φ hε1
    have e2 : ∀ x y : K, φ x - ε * φ y = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
      rw [sub_eq_add_neg, ← neg_mul]
      exact map_add_mul_map_eq_zero_iff hsq φ hε2 x y
    rw [exists_mul_eq_zero_iff_det, ← map_eq_zero φ, hdet]
    simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero), pow_eq_zero_iff (four_ne_zero),
      map_eq_zero, hN, false_or, e1, e2, sub_eq_zero, two_ne_zero_of_sq_nonneg hsq, or_self]
  constructor
  · rintro ⟨x, hx, hyx⟩
    obtain ⟨c, d, rfl⟩ : ∃ c d : Tower K 4, x = mk c d := ⟨_, _, rfl⟩
    obtain ⟨hp, hr, -, -⟩ := re_halves_eq_zero_of_mk_mul_eq_zero hsq hyx hy hx
    exact ⟨hp, hr, (key hp hr).1 ⟨_, hx, hyx⟩⟩
  · rintro ⟨hp, hr, h⟩
    exact (key hp hr).2 h

omit [TrivialStar K] in
/-- The quartic factors when `q` and `s` are imaginary: `G = f² g²` for
`f = (p - s) + i (q + r)` and `g = (p + s) + i (r - q)`. -/
theorem quartic_eq_zero_iff_of_re_eq_zero (hsq : ∀ x : K, 0 ≤ x * x) {p q r s : Tower K 3}
    (hq : re 3 q = 0) (hs : re 3 s = 0) : quarticRe p q r s = 0 ∧ quarticIm p q r s = 0 ↔
      (dot 3 (p - s) (p - s) = dot 3 (q + r) (q + r) ∧ dot 3 (p - s) (q + r) = 0) ∨
      (dot 3 (p + s) (p + s) = dot 3 (r - q) (r - q) ∧ dot 3 (p + s) (r - q) = 0) := by
  have h1 : quarticRe p q r s =
      (dot 3 (p - s) (p - s) - dot 3 (q + r) (q + r)) *
        (dot 3 (p + s) (p + s) - dot 3 (r - q) (r - q)) -
      (2 * dot 3 (p - s) (q + r)) * (2 * dot 3 (p + s) (r - q)) := by
    simp only [quarticRe, hq, hs, dot_mk, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right,
      dot_comm 3 s p, dot_comm 3 r q, dot_comm 3 s q, dot_comm 3 s r]
    ring
  have h2 : quarticIm p q r s =
      (dot 3 (p - s) (p - s) - dot 3 (q + r) (q + r)) * (2 * dot 3 (p + s) (r - q)) +
      (2 * dot 3 (p - s) (q + r)) * (dot 3 (p + s) (p + s) - dot 3 (r - q) (r - q)) := by
    simp only [quarticIm, hq, hs, dot_mk, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right,
      dot_comm 3 s p, dot_comm 3 r q, dot_comm 3 s q, dot_comm 3 s r]
    ring
  rw [h1, h2, ← sub_eq_zero (a := dot 3 (p - s) (p - s)),
    ← sub_eq_zero (a := dot 3 (p + s) (p + s))]
  generalize dot 3 (p - s) (p - s) - dot 3 (q + r) (q + r) = a
  generalize dot 3 (p + s) (p + s) - dot 3 (r - q) (r - q) = c
  generalize dot 3 (p - s) (q + r) = b
  generalize dot 3 (p + s) (r - q) = d
  constructor
  · rintro ⟨e1, e2⟩
    have h : (a * a + 2 * b * (2 * b)) * (c * c + 2 * d * (2 * d)) = 0 := by
      linear_combination (a * c - 2 * b * (2 * d)) * e1 + (a * (2 * d) + 2 * b * c) * e2
    have hz : ∀ x y : K, x * x + 2 * y * (2 * y) = 0 → x = 0 ∧ y = 0 := fun x y hxy => by
      have h3 := (add_eq_zero_iff_of_nonneg_left (hsq x) (hsq (2 * y))).1 hxy
      exact ⟨mul_self_eq_zero.1 h3.1,
        (mul_eq_zero.1 (mul_self_eq_zero.1 h3.2)).resolve_left (two_ne_zero_of_sq_nonneg hsq)⟩
    exact (mul_eq_zero.1 h).imp (hz a b) (hz c d)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- The zero divisors of level 5 with four imaginary octonion halves: `a = mk p q` and
`b = mk r s` have equal norm and are orthogonal, or one of the pairs `(p - s, q + r)` and
`(p + s, r - q)` of octonions does. -/
theorem mk_isLeftZeroDivisor_level_five_iff_of_re_eq_zero (hsq : ∀ x : K, 0 ≤ x * x)
    {p q r s : Tower K 3} (hp : re 3 p = 0) (hq : re 3 q = 0) (hr : re 3 r = 0)
    (hs : re 3 s = 0) :
    ((mk (mk p q) (mk r s) : Tower K 5) ≠ 0 ∧
      ∃ x : Tower K 5, x ≠ 0 ∧ mk (mk p q) (mk r s) * x = 0) ↔
    (mk (mk p q) (mk r s) : Tower K 5) ≠ 0 ∧
      ((dot 4 (mk p q) (mk p q) = dot 4 (mk r s) (mk r s) ∧ dot 4 (mk p q) (mk r s) = 0) ∨
        (dot 3 (p - s) (p - s) = dot 3 (q + r) (q + r) ∧ dot 3 (p - s) (q + r) = 0) ∨
        (dot 3 (p + s) (p + s) = dot 3 (r - q) (r - q) ∧ dot 3 (p + s) (r - q) = 0)) := by
  rw [mk_isLeftZeroDivisor_level_five_iff hsq, quartic_eq_zero_iff_of_re_eq_zero hsq hq hs]
  simp only [hp, hr, true_and]

end Criterion

section Slice

variable {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]

/-- The values that a difference of two elements of valuations `α` and `β` can have: the larger one
when they differ, and every value up to the common one when they agree. -/
def DiffVal (α β γ : Γ) : Prop := if α = β then γ ≤ α else γ = max α β

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {v : Valuation K Γ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem diffVal_val_sub (x y : K) : DiffVal (v x) (v y) (v (x - y)) := by
  unfold DiffVal
  split_ifs with h
  · exact (v.map_sub x y).trans (by rw [← h, max_self])
  · rw [sub_eq_add_neg, v.map_add_of_distinct_val (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem val_two_eq_one (hv : ConvexVal v) : v 2 = 1 := by
  have h1 := hv 1 2 zero_le_one one_le_two
  rw [_root_.map_one] at h1
  refine le_antisymm ?_ h1
  rw [← one_add_one_eq_two]
  exact (v.map_add _ _).trans (by rw [_root_.map_one, max_self])

/-- Every element of an admissible valuation is a difference of elements of the two valuations. -/
theorem exists_sub_eq_of_diffVal (hv : ConvexVal v) (hs : Function.Surjective v) {α β : Γ} {z : K}
    (h : DiffVal α β (v z)) : ∃ x y : K, v x = α ∧ v y = β ∧ x - y = z := by
  unfold DiffVal at h
  split_ifs at h with hab
  · subst hab
    rcases h.lt_or_eq with hz | hz
    · obtain ⟨x, hx⟩ := hs α
      refine ⟨x, x - z, hx, ?_, by ring⟩
      rw [v.map_sub_eq_of_lt_left (by rwa [hx]), hx]
    · exact ⟨2 * z, z, by rw [_root_.map_mul, val_two_eq_one hv, one_mul, hz], hz, by ring⟩
  · rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [max_eq_right hlt.le] at h
      obtain ⟨x, hx⟩ := hs α
      refine ⟨x, x - z, hx, ?_, by ring⟩
      rw [v.map_sub_eq_of_lt_right (by rwa [hx, h]), h]
    · rw [max_eq_left hlt.le] at h
      obtain ⟨y, hy⟩ := hs β
      refine ⟨z + y, y, ?_, hy, by ring⟩
      rw [v.map_add_eq_of_lt_left (by rwa [hy, h]), h]

/-- The valuation condition of two orthogonal vectors of equal squared norm, the zero pair
included. -/
def OrthoVal {ι : Type*} (α β : ι → Γ) : Prop :=
  (∀ i, ∃ j, α i ≤ β j) ∧ (∀ i, ∃ j, β i ≤ α j) ∧
    ∀ i, α i * β i ≠ 0 → ∃ j, j ≠ i ∧ α i * β i ≤ α j * β j

/-- The condition is exact, over square roots and a surjective convex valuation. -/
theorem exists_orthogonal_iff_orthoVal {ι : Type*} [Fintype ι] (hv : ConvexVal v)
    (hs : Function.Surjective v) (hr : ∀ x : K, 0 ≤ x → ∃ y, y * y = x) (α β : ι → Γ) :
    (∃ a b : ι → K, (∀ i, v (a i) = α i) ∧ (∀ i, v (b i) = β i) ∧ ∑ i, a i * b i = 0 ∧
      ∑ i, a i * a i = ∑ i, b i * b i) ↔ OrthoVal α β := by
  by_cases hα : ∃ i, α i ≠ 0
  · have h := exists_orthogonal_sum_sq_eq_val_iff hv hs hr α β
    simp only [hα, true_and] at h
    refine Iff.trans ⟨?_, ?_⟩ h
    · rintro ⟨a, b, ha, hb, h0, hn⟩
      refine ⟨a, b, ha, hb, h0, hn, fun hz => ?_⟩
      obtain ⟨i, hi⟩ := hα
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (a j)).1 hz i
        (Finset.mem_univ i)
      exact hi (by rw [← ha, mul_self_eq_zero.1 h1, _root_.map_zero])
    · rintro ⟨a, b, ha, hb, h0, hn, -⟩
      exact ⟨a, b, ha, hb, h0, hn⟩
  · have hα0 : ∀ i, α i = 0 := fun i => not_not.1 fun h => hα ⟨i, h⟩
    constructor
    · rintro ⟨a, b, ha, hb, -, hn⟩
      have ha0 : ∀ i, a i = 0 := fun i => (v.zero_iff).1 ((ha i).trans (hα0 i))
      simp only [ha0, mul_zero, Finset.sum_const_zero] at hn
      have hb0 : ∀ i, β i = 0 := fun i => by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (b j)).1 hn.symm i
          (Finset.mem_univ i)
        rw [← hb, mul_self_eq_zero.1 h1, _root_.map_zero]
      exact ⟨fun i => ⟨i, by rw [hα0, hb0]⟩, fun i => ⟨i, by rw [hα0, hb0]⟩,
        fun i hi => absurd (by rw [hα0, zero_mul]) hi⟩
    · rintro ⟨-, h2, -⟩
      have hb0 : ∀ i, β i = 0 := fun i => by
        obtain ⟨j, hj⟩ := h2 i
        exact le_antisymm (hj.trans (hα0 j).le) zero_le
      exact ⟨0, 0, fun i => by simp [hα0], fun i => by simp [hb0], by simp, by simp⟩

variable [StarRing K]

/-- The coordinate vectors of two elements with equal squared norms and zero trace form. -/
theorem orthoVal_of_dot {k : ℕ} {x y : Tower K k} (hv : ConvexVal v)
    (h : dot k x x = dot k y y ∧ dot k x y = 0) :
    OrthoVal (fun i => v ((basis K k).repr x i)) fun i => v ((basis K k).repr y i) := by
  obtain ⟨h1, h2⟩ := h
  rw [dot_eq_sum_repr, dot_eq_sum_repr] at h1
  rw [dot_eq_sum_repr] at h2
  refine ⟨exists_val_le_of_sum_sq_eq mul_self_nonneg hv h1,
    exists_val_le_of_sum_sq_eq mul_self_nonneg hv h1.symm, fun i hi => ?_⟩
  obtain ⟨j, hj, hle⟩ := exists_ne_val_le_of_sum_eq_zero (v := v) h2 (i := i)
    (by rwa [_root_.map_mul])
  exact ⟨j, hj, by rwa [_root_.map_mul, _root_.map_mul] at hle⟩

variable [TrivialStar K]

/-- **The coordinate valuations of the zero divisors of level 5 with four imaginary octonion
halves.** Prescribed valuations `α`, `β`, `γ`, `δ` of the coordinates of `p`, `q`, `r`, `s` are
those of a zero divisor `mk (mk p q) (mk r s)` exactly when the real coordinates vanish, some
coordinate does not, and either the pairs `(p, q)`, `(r, s)` meet the condition of two orthogonal
vectors of equal norm, or values admissible for `p - s` and `q + r` do. -/
theorem exists_isLeftZeroDivisor_level_five_val_iff (hv : ConvexVal v)
    (hs : Function.Surjective v) (hr : ∀ x : K, 0 ≤ x → ∃ y, y * y = x)
    {α β γ δ : BitVec 3 → Γ} (hβ : β 0#3 = 0) (hδ : δ 0#3 = 0) :
    (∃ p q r s : Tower K 3, ((mk (mk p q) (mk r s) : Tower K 5) ≠ 0 ∧
        ∃ x : Tower K 5, x ≠ 0 ∧ mk (mk p q) (mk r s) * x = 0) ∧
      (∀ i, v ((basis K 3).repr p i) = α i) ∧ (∀ i, v ((basis K 3).repr q i) = β i) ∧
      (∀ i, v ((basis K 3).repr r i) = γ i) ∧ ∀ i, v ((basis K 3).repr s i) = δ i) ↔
    (α 0#3 = 0 ∧ γ 0#3 = 0) ∧ (∃ i, α i ≠ 0 ∨ β i ≠ 0 ∨ γ i ≠ 0 ∨ δ i ≠ 0) ∧
      (OrthoVal (Sum.elim α β) (Sum.elim γ δ) ∨
        ∃ μ ν : BitVec 3 → Γ, (∀ i, DiffVal (α i) (δ i) (μ i)) ∧
          (∀ i, DiffVal (β i) (γ i) (ν i)) ∧ OrthoVal μ ν) := by
  have hre : ∀ x : Tower K 3, re 3 x = 0 ↔ v ((basis K 3).repr x 0#3) = 0 := fun x => by
    rw [re_eq_repr_zero, v.zero_iff]
  have hz : ∀ x : Tower K 3, x = 0 ↔ ∀ i, v ((basis K 3).repr x i) = 0 := fun x => by
    simp only [v.zero_iff]
    refine ⟨fun h i => by simp [h], fun h => (basis K 3).ext_elem fun i => by simp [h]⟩
  constructor
  · rintro ⟨p, q, r, s, h, hp, hq, hr', hs'⟩
    have hy := h.1
    have h1 := (mk_isLeftZeroDivisor_level_five_iff mul_self_nonneg p q r s).1 h
    have rq : re 3 q = 0 := by rw [hre, hq, hβ]
    have rs : re 3 s = 0 := by rw [hre, hs', hδ]
    refine ⟨⟨by rw [← hp, ← hre]; exact h1.2.1, by rw [← hr', ← hre]; exact h1.2.2.1⟩, ?_, ?_⟩
    · by_contra hcon
      simp only [not_exists, not_or, not_not] at hcon
      refine hy ?_
      rw [(hz p).2 fun i => (hp i).trans (hcon i).1, (hz q).2 fun i => (hq i).trans (hcon i).2.1,
        (hz r).2 fun i => (hr' i).trans (hcon i).2.2.1,
        (hz s).2 fun i => (hs' i).trans (hcon i).2.2.2]
      rfl
    · rcases ((mk_isLeftZeroDivisor_level_five_iff_of_re_eq_zero mul_self_nonneg h1.2.1 rq h1.2.2.1
        rs).1 h).2 with
        h2 | h2 | h2
      · left
        refine (exists_orthogonal_iff_orthoVal hv hs hr _ _).1
          ⟨Sum.elim ((basis K 3).repr p) ((basis K 3).repr q),
            Sum.elim ((basis K 3).repr r) ((basis K 3).repr s), ?_, ?_, ?_, ?_⟩
        · rintro (i | i)
          exacts [hp i, hq i]
        · rintro (i | i)
          exacts [hr' i, hs' i]
        · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← dot_eq_sum_repr]
          exact h2.2
        · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← dot_eq_sum_repr]
          exact h2.1
      · refine Or.inr ⟨_, _, fun i => ?_, fun i => ?_, orthoVal_of_dot hv h2⟩
        · rw [← hp, ← hs', _root_.map_sub]
          exact diffVal_val_sub _ _
        · rw [← hq, ← hr', _root_.map_add, ← v.map_neg ((basis K 3).repr r i)]
          have h3 := diffVal_val_sub (v := v) ((basis K 3).repr q i) (-(basis K 3).repr r i)
          rwa [sub_neg_eq_add] at h3
      · have h3 : dot 3 (p + s) (p + s) = dot 3 (q - r) (q - r) ∧ dot 3 (p + s) (q - r) = 0 := by
          rw [← neg_sub r q]
          simp only [dot_neg_left, dot_neg_right, neg_neg, neg_eq_zero]
          exact h2
        refine Or.inr ⟨_, _, fun i => ?_, fun i => ?_, orthoVal_of_dot hv h3⟩
        · rw [← hp, ← hs', _root_.map_add, ← v.map_neg ((basis K 3).repr s i)]
          have h4 := diffVal_val_sub (v := v) ((basis K 3).repr p i) (-(basis K 3).repr s i)
          rwa [sub_neg_eq_add] at h4
        · rw [← hq, ← hr', _root_.map_sub]
          exact diffVal_val_sub _ _
  · rintro ⟨⟨hα, hγ⟩, hne, h⟩
    have build : ∀ p q r s : BitVec 3 → K, (∀ i, v (p i) = α i) → (∀ i, v (q i) = β i) →
        (∀ i, v (r i) = γ i) → (∀ i, v (s i) = δ i) →
        ((∑ i, p i * p i + ∑ i, q i * q i = ∑ i, r i * r i + ∑ i, s i * s i ∧
            ∑ i, p i * r i + ∑ i, q i * s i = 0) ∨
          (∑ i, (p i - s i) * (p i - s i) = ∑ i, (q i + r i) * (q i + r i) ∧
            ∑ i, (p i - s i) * (q i + r i) = 0)) →
        ∃ p q r s : Tower K 3, ((mk (mk p q) (mk r s) : Tower K 5) ≠ 0 ∧
          ∃ x : Tower K 5, x ≠ 0 ∧ mk (mk p q) (mk r s) * x = 0) ∧
        (∀ i, v ((basis K 3).repr p i) = α i) ∧ (∀ i, v ((basis K 3).repr q i) = β i) ∧
        (∀ i, v ((basis K 3).repr r i) = γ i) ∧ ∀ i, v ((basis K 3).repr s i) = δ i := by
      intro p q r s hp hq hr' hs' hc
      have hp1 : ∀ i, v ((basis K 3).repr (ofVector p) i) = α i := fun i => by
        rw [repr_ofVector, hp]
      have hq1 : ∀ i, v ((basis K 3).repr (ofVector q) i) = β i := fun i => by
        rw [repr_ofVector, hq]
      have hr1 : ∀ i, v ((basis K 3).repr (ofVector r) i) = γ i := fun i => by
        rw [repr_ofVector, hr']
      have hs1 : ∀ i, v ((basis K 3).repr (ofVector s) i) = δ i := fun i => by
        rw [repr_ofVector, hs']
      refine ⟨ofVector p, ofVector q, ofVector r, ofVector s,
        (mk_isLeftZeroDivisor_level_five_iff_of_re_eq_zero mul_self_nonneg (by rw [hre, hp1, hα])
          (by rw [hre, hq1, hβ]) (by rw [hre, hr1, hγ]) (by rw [hre, hs1, hδ])).2 ⟨?_, ?_⟩,
        hp1, hq1, hr1, hs1⟩
      · intro h0
        have h1 := (mk_inj (a := mk (ofVector p) (ofVector q)) (b := mk (ofVector r) (ofVector s))
          (c := 0) (d := 0)).1 h0
        have h2 := (mk_inj (a := ofVector p) (b := ofVector q) (c := 0) (d := 0)).1 h1.1
        have h3 := (mk_inj (a := ofVector r) (b := ofVector s) (c := 0) (d := 0)).1 h1.2
        obtain ⟨i, hi⟩ := hne
        rw [← hp1, ← hq1, ← hr1, ← hs1, (hz _).1 h2.1, (hz _).1 h2.2, (hz _).1 h3.1,
          (hz _).1 h3.2] at hi
        simp at hi
      · simp only [dot_mk]
        simp only [dot_eq_sum_repr, _root_.map_sub, _root_.map_add, sub_apply, add_apply,
          repr_ofVector]
        exact hc.imp id Or.inl
    rcases h with h | ⟨μ, ν, hμ, hν, h⟩
    · obtain ⟨a, b, ha, hb, h0, hn⟩ := (exists_orthogonal_iff_orthoVal hv hs hr _ _).2 h
      simp only [Fintype.sum_sum_type] at h0 hn
      exact build (fun i => a (Sum.inl i)) (fun i => a (Sum.inr i)) (fun i => b (Sum.inl i))
        (fun i => b (Sum.inr i)) (fun i => ha _) (fun i => ha _) (fun i => hb _) (fun i => hb _)
        (Or.inl ⟨hn, h0⟩)
    · obtain ⟨a, b, ha, hb, h0, hn⟩ := (exists_orthogonal_iff_orthoVal hv hs hr _ _).2 h
      choose p s hp hs' hps using fun i => exists_sub_eq_of_diffVal hv hs ((ha i).symm ▸ hμ i)
      choose q r hq hr' hqr using fun i => exists_sub_eq_of_diffVal hv hs ((hb i).symm ▸ hν i)
      refine build p q (fun i => -r i) s hp hq (fun i => by rw [v.map_neg, hr']) hs' (Or.inr ?_)
      simp only [← sub_eq_add_neg, hps, hqr]
      exact ⟨hn, h0⟩

end Slice

end Tower

end CayleyDickson
