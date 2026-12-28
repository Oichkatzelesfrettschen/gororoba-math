/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LevelFiveCriterion
public import GororobaMath.CayleyDickson.LevelFiveNormLaw

/-!
# Necessary conditions on the zero divisors of level 5

Convention: the product of `Tower K k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`,
`Tower.mk` builds a pair, `Tower.dot` is the trace form, `Tower.re` the coordinate of `1` and
`Tower.basis K k` the basis of units indexed by `BitVec k`. An element of level 5 is `mk a b` with
`a = mk p q` and `b = mk r s`; `q'` and `s'` are `q` and `s` without their real parts. The
star of `K` is the identity in the statements on zero divisors, and `|x| ^ 2` stands for `dot x x`.
The valuation `v` is multiplicative, so a minimum of the additive valuation is a maximum here.

By `Tower.mk_isLeftZeroDivisor_level_five_iff` a zero divisor is imaginary in `p` and `r` and
satisfies `Q(z) = 0` or `G(z) = 0` at `z = a + i b`. The quartic is `G = Q ^ 2 - 4 (X + i Y) ^ 2`
for the bivectors `X = p ∧ q' - r ∧ s'` and `Y = p ∧ s' + r ∧ q'`, with `(X + i Y) ^ 2` the complex
bilinear square. Its real and imaginary parts and the Cauchy-Schwarz inequality for `X` and `Y`
bound both parts of `Q`. Each part of `Q` and `G` is an integer polynomial in the 30 remaining
coordinates, so at a zero no monomial has a valuation above that of all others.

These conditions admit elements that no choice of coordinates with the same valuations turns into a
zero divisor. The initial form of `G` can be the square `(p₁ ^ 2 - q₂ ^ 2) ^ 2`, which vanishes
without a change of sign, while the next term
`2 (re q) ^ 2 (|p| ^ 2 + |q'| ^ 2 - |r| ^ 2 - |s'| ^ 2)` is positive. The bound on `re q` excludes
that family, `Tower.mk_mk_mul_ne_zero_of_dot_eq_zero`.

## Main results

* `Tower.sq_sub_le_and_sq_dot_le_of_mul_eq_zero`: `(|a| ^ 2 - |b| ^ 2) ^ 2 ≤ 4 |X| ^ 2` and
  `⟨a, b⟩ ^ 2 ≤ |Y| ^ 2` for a zero divisor `mk a b`.
* `Tower.sq_sub_sub_wedgeSubSq_eq_of_mul_eq_zero`: when `Q(z) ≠ 0`, the two differences of these
  bounds agree up to the factor 4.
* `Tower.monomialBalanced_of_mul_eq_zero`: the condition on the monomials of `Q` or of `G`.
* `Tower.re_sq_sub_mul_le_of_mul_eq_zero`: a bound on the real parts of `q` and `s` when
  `Q(z) ≠ 0`.
* `Tower.val_re_mul_nrm_le_of_mul_eq_zero`: its valuation when `b` has a smaller valuation than
  `a`.
* `Tower.mk_mk_mul_ne_zero_of_dot_eq_zero`: the regular elements of the last paragraph.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u w

section Bivector

variable {K : Type u} [CommRing K] [StarRing K] {k : ℕ}

/-- The squared norm of the bivector `p ∧ q - r ∧ s`, written with the trace form. -/
def wedgeSubSq (p q r s : Tower K k) : K :=
  dot k p p * dot k q q - dot k p q ^ 2 - 2 * (dot k p r * dot k q s - dot k p s * dot k q r) +
    (dot k r r * dot k s s - dot k r s ^ 2)

/-- The coordinate of `p ∧ q` at a pair of indices. -/
noncomputable def wedgeCoord (p q : Tower K k) (n : BitVec k × BitVec k) : K :=
  (basis K k).repr p n.1 * (basis K k).repr q n.2 - (basis K k).repr p n.2 * (basis K k).repr q n.1

theorem sum_mul_mul_mul (x y z w : Tower K k) :
    ∑ n : BitVec k × BitVec k, (basis K k).repr x n.1 * (basis K k).repr y n.2 *
      ((basis K k).repr z n.1 * (basis K k).repr w n.2) = dot k x z * dot k y w := by
  rw [dot_eq_sum_repr, dot_eq_sum_repr, Finset.sum_mul_sum, ← Finset.univ_product_univ,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Lagrange's identity for two decomposable bivectors. The sum runs over ordered pairs of indices,
so it counts each coordinate twice. -/
theorem sum_wedgeCoord_mul (x y z w : Tower K k) :
    ∑ n, wedgeCoord x y n * wedgeCoord z w n =
      2 * (dot k x z * dot k y w - dot k x w * dot k y z) := by
  have h (n : BitVec k × BitVec k) : wedgeCoord x y n * wedgeCoord z w n =
      (basis K k).repr x n.1 * (basis K k).repr y n.2 *
          ((basis K k).repr z n.1 * (basis K k).repr w n.2) -
        (basis K k).repr x n.1 * (basis K k).repr y n.2 *
          ((basis K k).repr w n.1 * (basis K k).repr z n.2) -
        (basis K k).repr y n.1 * (basis K k).repr x n.2 *
          ((basis K k).repr z n.1 * (basis K k).repr w n.2) +
        (basis K k).repr y n.1 * (basis K k).repr x n.2 *
          ((basis K k).repr w n.1 * (basis K k).repr z n.2) := by
    rw [wedgeCoord, wedgeCoord]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_mul_mul_mul]
  ring

/-- The sum of the squared coordinates of `p ∧ q - r ∧ s` over ordered pairs of indices. -/
theorem two_mul_wedgeSubSq (p q r s : Tower K k) :
    2 * wedgeSubSq p q r s = ∑ n, (wedgeCoord p q n - wedgeCoord r s n) ^ 2 := by
  have h (n : BitVec k × BitVec k) : (wedgeCoord p q n - wedgeCoord r s n) ^ 2 =
      wedgeCoord p q n * wedgeCoord p q n - 2 * (wedgeCoord p q n * wedgeCoord r s n) +
        wedgeCoord r s n * wedgeCoord r s n := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_wedgeCoord_mul, wedgeSubSq, dot_comm k q p, dot_comm k s r]
  ring

theorem re_sub_re_smul_one (x : Tower K k) : re k (x - re k x • 1) = 0 := by
  rw [← dot_one_right, dot_sub_left, dot_smul_left, dot_one_right, dot_one_right, re_one, mul_one,
    sub_self]

end Bivector

section OrderedRing

variable {K : Type u} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] {k : ℕ}

theorem wedgeSubSq_nonneg (p q r s : Tower K k) : 0 ≤ wedgeSubSq p q r s := by
  have h : 0 ≤ ∑ n, (wedgeCoord p q n - wedgeCoord r s n) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← two_mul_wedgeSubSq] at h
  linarith

/-- The Cauchy-Schwarz inequality for `X = p ∧ q - r ∧ s` and `Y = p ∧ s + r ∧ q`. -/
theorem sq_wedge_dot_le (p q r s : Tower K k) :
    ((dot k p p * dot k q s - dot k p s * dot k q p) +
        (dot k p r * dot k q q - dot k p q * dot k q r) -
        (dot k r p * dot k s s - dot k r s * dot k s p) -
        (dot k r r * dot k s q - dot k r q * dot k s r)) ^ 2 ≤
      wedgeSubSq p q r s * wedgeSubSq p s (-r) q := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun n => wedgeCoord p q n - wedgeCoord r s n) fun n => wedgeCoord p s n - wedgeCoord (-r) q n
  rw [← two_mul_wedgeSubSq, ← two_mul_wedgeSubSq] at h
  have h1 (n : BitVec k × BitVec k) : (wedgeCoord p q n - wedgeCoord r s n) *
      (wedgeCoord p s n - wedgeCoord (-r) q n) = wedgeCoord p q n * wedgeCoord p s n -
        wedgeCoord p q n * wedgeCoord (-r) q n - wedgeCoord r s n * wedgeCoord p s n +
        wedgeCoord r s n * wedgeCoord (-r) q n := by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_wedgeCoord_mul,
    dot_neg_right] at h
  refine le_of_mul_le_mul_left ?_ (four_pos (α := K))
  linear_combination h

end OrderedRing

section PartialOrder

variable {K : Type u} [Field K] [PartialOrder K] [IsOrderedAddMonoid K] [StarRing K] [TrivialStar K]
  {p q r s : Tower K 3} {x : Tower K 5}

/-- The criterion of level 5 for an element with a nonzero right annihilator; the element `0` is
allowed. -/
theorem criterion_of_mul_eq_zero (hsq : ∀ x : K, 0 ≤ x * x) (hx : x ≠ 0)
    (h : mk (mk p q) (mk r s) * x = 0) : re 3 p = 0 ∧ re 3 r = 0 ∧
      ((dot 4 (mk p q) (mk p q) = dot 4 (mk r s) (mk r s) ∧ dot 4 (mk p q) (mk r s) = 0) ∨
        (quarticRe p q r s = 0 ∧ quarticIm p q r s = 0)) := by
  by_cases hy : (mk (mk p q) (mk r s) : Tower K 5) = 0
  · rw [zero_eq_mk, mk_inj, zero_eq_mk, mk_inj, mk_inj] at hy
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hy
    have h0 : re 3 (0 : Tower K 3) = 0 := by rw [← dot_one_right, dot_zero_left]
    exact ⟨h0, h0, .inl ⟨rfl, by rw [dot_mk, dot_zero_left, add_zero]⟩⟩
  · exact ((mk_isLeftZeroDivisor_level_five_iff hsq p q r s).1 ⟨hy, x, hx, h⟩).2

omit [PartialOrder K] [IsOrderedAddMonoid K] [TrivialStar K] in
/-- The real part of `G = Q ^ 2 - 4 (X + i Y) ^ 2`. -/
theorem quarticRe_eq {p r : Tower K 3} (hp : re 3 p = 0) (hr : re 3 r = 0) (q s : Tower K 3) :
    quarticRe p q r s =
      (dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s)) ^ 2 -
        (2 * dot 4 (mk p q) (mk r s)) ^ 2 -
        4 * (wedgeSubSq p (q - re 3 q • 1) r (s - re 3 s • 1) -
          wedgeSubSq p (s - re 3 s • 1) (-r) (q - re 3 q • 1)) := by
  have hr' : re 3 (-r) = 0 := by rw [← dot_one_right, dot_neg_left, dot_one_right, hr, neg_zero]
  simp only [quarticRe, wedgeSubSq, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
    dot_neg_left, dot_neg_right, dot_one_right, dot_comm 3 1, re_sub_re_smul_one, hp, hr, hr',
    dot_comm 3 s q, dot_comm 3 s r, dot_comm 3 q r]
  ring

/-- The real part of `G = 0`: for a zero divisor `mk a b` with `Q(z) ≠ 0`, the differences
`(|a| ^ 2 - |b| ^ 2) ^ 2 - 4 |X| ^ 2` and `4 ⟨a, b⟩ ^ 2 - 4 |Y| ^ 2` are equal. -/
theorem sq_sub_sub_wedgeSubSq_eq_of_mul_eq_zero (hsq : ∀ x : K, 0 ≤ x * x) (hx : x ≠ 0)
    (h : mk (mk p q) (mk r s) * x = 0)
    (hQ : ¬(dot 4 (mk p q) (mk p q) = dot 4 (mk r s) (mk r s) ∧ dot 4 (mk p q) (mk r s) = 0)) :
    (dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s)) ^ 2 -
        4 * wedgeSubSq p (q - re 3 q • 1) r (s - re 3 s • 1) =
      4 * dot 4 (mk p q) (mk r s) ^ 2 -
        4 * wedgeSubSq p (s - re 3 s • 1) (-r) (q - re 3 q • 1) := by
  obtain ⟨hp, hr, hG⟩ := criterion_of_mul_eq_zero hsq hx h
  have h1 := (hG.resolve_left hQ).1
  rw [quarticRe_eq hp hr] at h1
  linear_combination h1

/-- **A bound on the real parts.** For a zero divisor `mk a b` with `Q(z) ≠ 0`, `a = mk p q` and
`b = mk r s`, put `μ = (re q) ^ 2 - (re s) ^ 2`, `ν = 2 re q re s` and
`M = |p| ^ 2 + |q'| ^ 2 - |r| ^ 2 - |s'| ^ 2`. Then `μ ^ 2 + 2 μ M` is at most
`ν ^ 2 + 4 ν (⟨p, r⟩ + ⟨q', s'⟩) + 4 (⟨p, r⟩ - ⟨q', s'⟩) ^ 2 + 4 (⟨p, s'⟩ + ⟨r, q'⟩) ^ 2`. -/
theorem re_sq_sub_mul_le_of_mul_eq_zero (hsq : ∀ x : K, 0 ≤ x * x) (hx : x ≠ 0)
    (h : mk (mk p q) (mk r s) * x = 0)
    (hQ : ¬(dot 4 (mk p q) (mk p q) = dot 4 (mk r s) (mk r s) ∧ dot 4 (mk p q) (mk r s) = 0)) :
    (re 3 q ^ 2 - re 3 s ^ 2) ^ 2 + 2 * (re 3 q ^ 2 - re 3 s ^ 2) *
        (dot 3 p p + (dot 3 q q - re 3 q * re 3 q) - dot 3 r r - (dot 3 s s - re 3 s * re 3 s)) ≤
      (2 * re 3 q * re 3 s) ^ 2 +
        4 * (2 * re 3 q * re 3 s) * (dot 3 p r + (dot 3 q s - re 3 q * re 3 s)) +
        4 * (dot 3 p r - (dot 3 q s - re 3 q * re 3 s)) ^ 2 +
        4 * (dot 3 p s + dot 3 r q) ^ 2 := by
  obtain ⟨-, -, hG⟩ := criterion_of_mul_eq_zero hsq hx h
  have h1 := (hG.resolve_left hQ).1
  rw [quarticRe, dot_mk, dot_mk, dot_mk] at h1
  have h2 := add_nonneg (hsq (2 * (dot 3 p q - dot 3 r s)))
    (hsq (dot 3 p p - dot 3 r r - (dot 3 q q - re 3 q * re 3 q) + (dot 3 s s - re 3 s * re 3 s)))
  refine sub_nonneg.1 (h2.trans_eq ?_)
  linear_combination h1

end PartialOrder

section Order

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K]
  [TrivialStar K] {p q r s : Tower K 3} {x : Tower K 5}

/-- **The two bounds on the parts of `Q`.** For a zero divisor `mk a b` with `a = mk p q` and
`b = mk r s` the difference of the squared norms is at most `2 |X|` and `⟨a, b⟩` is at most `|Y|`,
both in absolute value, for `X = p ∧ q' - r ∧ s'` and `Y = p ∧ s' + r ∧ q'`. -/
theorem sq_sub_le_and_sq_dot_le_of_mul_eq_zero (hx : x ≠ 0) (h : mk (mk p q) (mk r s) * x = 0) :
    (dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s)) ^ 2 ≤
        4 * wedgeSubSq p (q - re 3 q • 1) r (s - re 3 s • 1) ∧
      dot 4 (mk p q) (mk r s) ^ 2 ≤ wedgeSubSq p (s - re 3 s • 1) (-r) (q - re 3 q • 1) := by
  obtain ⟨hp, hr, hQ | ⟨h1, h2⟩⟩ := criterion_of_mul_eq_zero mul_self_nonneg hx h
  · rw [hQ.1, hQ.2, sub_self, zero_pow two_ne_zero]
    exact ⟨mul_nonneg (by norm_num) (wedgeSubSq_nonneg _ _ _ _), wedgeSubSq_nonneg _ _ _ _⟩
  have hC := sq_wedge_dot_le p (q - re 3 q • 1) r (s - re 3 s • 1)
  have hX := wedgeSubSq_nonneg p (q - re 3 q • 1) r (s - re 3 s • 1)
  have hY := wedgeSubSq_nonneg p (s - re 3 s • 1) (-r) (q - re 3 q • 1)
  rw [quarticRe_eq hp hr] at h1
  have h3 : (dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s)) * dot 4 (mk p q) (mk r s) =
      2 * (dot 3 p p * dot 3 (q - re 3 q • 1) (s - re 3 s • 1) -
          dot 3 p (s - re 3 s • 1) * dot 3 (q - re 3 q • 1) p +
        (dot 3 p r * dot 3 (q - re 3 q • 1) (q - re 3 q • 1) -
          dot 3 p (q - re 3 q • 1) * dot 3 (q - re 3 q • 1) r) -
        (dot 3 r p * dot 3 (s - re 3 s • 1) (s - re 3 s • 1) -
          dot 3 r (s - re 3 s • 1) * dot 3 (s - re 3 s • 1) p) -
        (dot 3 r r * dot 3 (s - re 3 s • 1) (q - re 3 q • 1) -
          dot 3 r (q - re 3 q • 1) * dot 3 (s - re 3 s • 1) r)) := by
    simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_one_right,
      dot_comm 3 1, re_sub_re_smul_one, hp, hr, dot_comm 3 s q, dot_comm 3 s r,
      dot_comm 3 q r, dot_comm 3 q p, dot_comm 3 s p, dot_comm 3 r p]
    rw [quarticIm] at h2
    linear_combination h2 / 4
  generalize dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s) = A at *
  generalize dot 4 (mk p q) (mk r s) = B at *
  generalize wedgeSubSq p (q - re 3 q • 1) r (s - re 3 s • 1) = X at *
  generalize wedgeSubSq p (s - re 3 s • 1) (-r) (q - re 3 q • 1) = Y at *
  have h4 : (A * B) ^ 2 ≤ 4 * (X * Y) := by
    rw [h3, mul_pow]
    linear_combination 4 * hC
  have h5 : B ^ 2 - Y = (A ^ 2 - 4 * X) / 4 := by linear_combination -h1 / 4
  have h6 : A ^ 2 ≤ 4 * X := by
    by_contra! hcon
    have h7 : 0 < B ^ 2 - Y := by rw [h5]; linarith
    have h8 : 4 * X * Y < A ^ 2 * B ^ 2 := by
      have := mul_pos (sub_pos.2 hcon) h7
      have := mul_nonneg hX h7.le
      have := mul_nonneg hY (sub_pos.2 hcon).le
      linarith
    rw [mul_pow] at h4
    linarith
  exact ⟨h6, by linarith⟩

/-- **The valuation of the real part.** Write `v x` for the largest valuation of a coordinate of
`x`. For a zero divisor `mk a b` with `a = mk p q`, `b = mk r s` and `v b < v a`, the product
`v (re q) * v p` is at most the largest of `v (re s) * v p`, `v (⟨p, r⟩ - ⟨q', s'⟩)` and
`v (⟨p, s'⟩ + ⟨r, q'⟩)`. -/
theorem val_re_mul_nrm_le_of_mul_eq_zero {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (hv : ConvexVal v) (hx : x ≠ 0) (h : mk (mk p q) (mk r s) * x = 0)
    (hba : nrm v 4 (mk r s) < nrm v 4 (mk p q)) :
    v (re 3 q) * nrm v 3 p ≤ max (v (re 3 s) * nrm v 3 p)
      (max (v (dot 3 p r - (dot 3 q s - re 3 q * re 3 s))) (v (dot 3 p s + dot 3 r q))) := by
  have hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0 := fun h0 => by
    rw [zero_eq_mk, mk_inj] at h0
    rw [h0.1, h0.2] at hba
    exact lt_irrefl _ hba
  obtain ⟨c, d, rfl⟩ : ∃ c d : Tower K 4, x = mk c d := ⟨_, _, rfl⟩
  have hA := (nrm_eq_of_mul_eq_zero hv hy hx h hba).1
  by_contra! hcon
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hcon
  obtain ⟨h2, h3⟩ := max_lt_iff.1 h2
  have hA0 : 0 < nrm v 3 p := hA ▸ lt_of_le_of_lt zero_le hba
  have hZ : v (re 3 s) < v (re 3 q) := lt_of_mul_lt_mul_right h1 zero_le
  have hZ0 : 0 < v (re 3 q) := lt_of_le_of_lt zero_le hZ
  have hN := val_dot_self (v := v) mul_self_nonneg hv 4 (mk r s)
  have hP := val_dot_self (v := v) mul_self_nonneg hv 3 p
  have hT := val_dot_self (v := v) mul_self_nonneg hv 4 (mk p q)
  have hb0 := dot_self_nonneg (mul_self_nonneg (R := K)) 4 (mk r s)
  have hlt : v (dot 4 (mk r s) (mk r s)) < v (dot 3 p p) := by
    rw [hN, hP, hA]
    exact pow_lt_pow_left₀ hba zero_le two_ne_zero
  have hD : dot 4 (mk r s) (mk r s) < dot 3 p p := by
    by_contra! hcon
    exact absurd (hv _ _ (dot_self_nonneg mul_self_nonneg 3 p) hcon) (not_le.2 hlt)
  have hS : v (re 3 s ^ 2) < v (re 3 q ^ 2) := by
    rw [_root_.map_pow, _root_.map_pow]
    exact pow_lt_pow_left₀ hZ zero_le two_ne_zero
  have hμ : re 3 s ^ 2 < re 3 q ^ 2 := by
    by_contra! hcon
    exact absurd (hv _ _ (sq_nonneg _) hcon) (not_le.2 hS)
  have hq := re_sq_le_dot_self q
  have hab : dot 4 (mk p q) (mk p q) ≠ dot 4 (mk r s) (mk r s) := by
    have := dot_self_nonneg (mul_self_nonneg (R := K)) 3 q
    rw [dot_mk p q p q]
    exact (by linarith : _ < _).ne'
  have h4 := re_sq_sub_mul_le_of_mul_eq_zero mul_self_nonneg hx h fun hQ => hab hQ.1
  have h5 : 0 ≤ (re 3 q ^ 2 - re 3 s ^ 2) * (dot 3 p p - dot 4 (mk r s) (mk r s)) :=
    mul_nonneg (sub_pos.2 hμ).le (sub_pos.2 hD).le
  have h6 : (re 3 q ^ 2 - re 3 s ^ 2) * (dot 3 p p - dot 4 (mk r s) (mk r s)) ≤
      (re 3 q ^ 2 - re 3 s ^ 2) ^ 2 + 2 * (re 3 q ^ 2 - re 3 s ^ 2) *
        (dot 3 p p + (dot 3 q q - re 3 q * re 3 q) - dot 3 r r -
          (dot 3 s s - re 3 s * re 3 s)) := by
    have k1 := mul_nonneg (sub_pos.2 hμ).le (sub_nonneg.2 hq)
    have k2 := mul_nonneg (sub_pos.2 hμ).le (mul_self_nonneg (re 3 s))
    rw [dot_mk] at h5 ⊢
    linear_combination h5 + 2 * k1 + 2 * k2 + sq_nonneg (re 3 q ^ 2 - re 3 s ^ 2)
  have h7 := hv _ _ h5 (h6.trans h4)
  rw [_root_.map_mul, v.map_sub_eq_of_lt_left hS, v.map_sub_eq_of_lt_left hlt, hP,
    _root_.map_pow, ← mul_pow] at h7
  have h22 := (val_two_eq_one hv).le
  have hk : v (dot 3 p r + (dot 3 q s - re 3 q * re 3 s)) ≤ nrm v 3 p ^ 2 := by
    have k1 := dot_mul_dot_le (mk p (q - re 3 q • 1)) (mk r s)
    have k2 : dot 4 (mk p (q - re 3 q • 1)) (mk p (q - re 3 q • 1)) ≤ dot 4 (mk p q) (mk p q) := by
      rw [dot_mk, dot_mk, dot_sub_re_self]
      linear_combination mul_self_nonneg (re 3 q)
    have k3 := hv _ _ (sq_nonneg _) (k1.trans (mul_le_mul_of_nonneg_right k2 hb0))
    rw [dot_mk, dot_sub_left, dot_smul_left, dot_comm 3 1, dot_one_right, _root_.map_mul,
      _root_.map_pow, hN, hT, ← hA, ← mul_pow] at k3
    refine ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 k3).trans ?_
    rw [sq]
    exact mul_le_mul_right (hA ▸ hba.le) _
  have hsA : v (re 3 s) < nrm v 3 p := by
    have k1 := hv _ _ (mul_self_nonneg (re 3 s)) ((re_sq_le_dot_self s).trans
      ((le_add_of_nonneg_left (dot_self_nonneg mul_self_nonneg 3 r)).trans_eq
        (dot_mk r s r s).symm))
    rw [_root_.map_mul, hN, ← sq] at k1
    exact lt_of_le_of_lt ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 k1) (hA ▸ hba)
  have hG : 0 < (v (re 3 q) * nrm v 3 p) ^ 2 := pow_pos (mul_pos hZ0 hA0) 2
  have hsq2 {y : K} (hy : v y < v (re 3 q) * nrm v 3 p) :
      v (4 * y ^ 2) < (v (re 3 q) * nrm v 3 p) ^ 2 := by
    rw [_root_.map_mul, _root_.map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le val_four_le_one)
      (pow_lt_pow_left₀ hy zero_le two_ne_zero)
  have t1 : v ((2 * re 3 q * re 3 s) ^ 2) < (v (re 3 q) * nrm v 3 p) ^ 2 := by
    rw [_root_.map_pow, _root_.map_mul, _root_.map_mul]
    refine pow_lt_pow_left₀ ?_ zero_le two_ne_zero
    exact lt_of_le_of_lt (mul_le_mul_left (mul_le_of_le_one_left zero_le h22) _)
      (mul_lt_mul_of_pos_left hsA hZ0)
  have t2 : v (4 * (2 * re 3 q * re 3 s) * (dot 3 p r + (dot 3 q s - re 3 q * re 3 s))) <
      (v (re 3 q) * nrm v 3 p) ^ 2 := by
    have e : 4 * (2 * re 3 q * re 3 s) * (dot 3 p r + (dot 3 q s - re 3 q * re 3 s)) =
        4 * 2 * (re 3 q * re 3 s * (dot 3 p r + (dot 3 q s - re 3 q * re 3 s))) := by ring
    rw [e, _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (mul_le_one val_four_le_one h22)) ?_
    refine lt_of_le_of_lt (mul_le_mul_right hk _) ?_
    rw [mul_pow, sq (v (re 3 q))]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hZ hZ0) (pow_pos hA0 2)
  exact absurd h7 (not_le.2 (v.map_add_lt (v.map_add_lt (v.map_add_lt t1 t2) (hsq2 h2)) (hsq2 h3)))

/-- **Regular elements.** When `re s = 0`, `re q ≠ 0`, both `p` and `q` are orthogonal to `r` and
`s`, and every coordinate of `mk r s` has a valuation below the largest one of `p`, the element
`mk (mk p q) (mk r s)` is no left zero divisor. -/
theorem mk_mk_mul_ne_zero_of_dot_eq_zero {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (hv : ConvexVal v) (hx : x ≠ 0) (hs : re 3 s = 0) (hq : re 3 q ≠ 0)
    (hpr : dot 3 p r = 0) (hps : dot 3 p s = 0) (hrq : dot 3 r q = 0) (hqs : dot 3 q s = 0)
    (hlt : nrm v 4 (mk r s) < nrm v 3 p) : mk (mk p q) (mk r s) * x ≠ 0 := by
  intro h
  have h1 := val_re_mul_nrm_le_of_mul_eq_zero hv hx h (hlt.trans_le (le_max_left _ _))
  rw [hs, hpr, hps, hrq, hqs] at h1
  simp only [mul_zero, sub_zero, add_zero, _root_.map_zero, zero_mul, max_self] at h1
  exact absurd h1 (not_le.2 (mul_pos (v.pos_iff.2 hq) (lt_of_le_of_lt zero_le hlt)))

end Order

section Monomial

open MvPolynomial

/-- The 30 coordinates of an element of level 5 whose halves have real part zero: the imaginary
coordinates of `p`, `q`, `r`, `s` and the real coordinates of `q` and `s`. -/
abbrev LevelFiveIndex : Type := Fin 4 × {i : BitVec 3 // i ≠ 0#3} ⊕ Fin 2

/-- The generic trace form of the imaginary parts of two octonion halves. -/
noncomputable def halfForm (h k : Fin 4) : MvPolynomial LevelFiveIndex ℤ :=
  ∑ i, X (.inl (h, i)) * X (.inl (k, i))

/-- The real part of `Q` as an integer polynomial. -/
noncomputable def quadraticRePoly : MvPolynomial LevelFiveIndex ℤ :=
  halfForm 0 0 + X (.inr 0) ^ 2 + halfForm 1 1 - (halfForm 2 2 + X (.inr 1) ^ 2 + halfForm 3 3)

/-- The imaginary part of `Q` as an integer polynomial. -/
noncomputable def quadraticImPoly : MvPolynomial LevelFiveIndex ℤ :=
  2 * (halfForm 0 2 + X (.inr 0) * X (.inr 1) + halfForm 1 3)

/-- The real part of `G` as an integer polynomial. -/
noncomputable def quarticRePoly : MvPolynomial LevelFiveIndex ℤ :=
  quadraticRePoly ^ 2 - quadraticImPoly ^ 2 -
    4 * ((halfForm 0 0 - halfForm 2 2) * (halfForm 1 1 - halfForm 3 3) -
      4 * (halfForm 0 2 * halfForm 1 3) -
      ((halfForm 0 1 - halfForm 2 3) ^ 2 - (halfForm 0 3 + halfForm 2 1) ^ 2))

/-- The imaginary part of `G` as an integer polynomial. -/
noncomputable def quarticImPoly : MvPolynomial LevelFiveIndex ℤ :=
  2 * (quadraticRePoly * quadraticImPoly) -
    8 * ((halfForm 0 0 - halfForm 2 2) * halfForm 1 3 +
      halfForm 0 2 * (halfForm 1 1 - halfForm 3 3) -
      (halfForm 0 1 - halfForm 2 3) * (halfForm 0 3 + halfForm 2 1))

section Ring

variable {K : Type u} [CommRing K] [StarRing K]

/-- The coordinates of `mk (mk p q) (mk r s)`. -/
noncomputable def levelFiveCoord (p q r s : Tower K 3) : LevelFiveIndex → K
  | .inl (h, i) => (basis K 3).repr (![p, q, r, s] h) i
  | .inr j => re 3 (![q, s] j)

theorem aeval_halfForm (p q r s : Tower K 3) (h k : Fin 4) :
    aeval (levelFiveCoord p q r s) (halfForm h k) =
      dot 3 (![p, q, r, s] h) (![p, q, r, s] k) -
        re 3 (![p, q, r, s] h) * re 3 (![p, q, r, s] k) := by
  rw [halfForm, _root_.map_sum, dot_eq_sum_repr, re_eq_repr_zero, re_eq_repr_zero,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 0#3), add_sub_cancel_left]
  simp only [_root_.map_mul, aeval_X, levelFiveCoord]
  exact (Finset.sum_subtype _ (fun i => by simp) fun i =>
    (basis K 3).repr (![p, q, r, s] h) i * (basis K 3).repr (![p, q, r, s] k) i).symm

/-- No monomial of `P` has at `x` a valuation above that of every other monomial of `P`: a monomial
of nonzero valuation is matched by another one. -/
def MonomialBalanced {σ : Type*} {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (P : MvPolynomial σ ℤ) (x : σ → K) : Prop :=
  ∀ m ∈ P.support, v (m.prod fun i n => x i ^ n) ≠ 0 → ∃ m' ∈ P.support, m' ≠ m ∧
    v (m.prod fun i n => x i ^ n) ≤ v (m'.prod fun i n => x i ^ n)

variable [PartialOrder K] [IsOrderedAddMonoid K] {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ}

omit [StarRing K] in
/-- A convex valuation is trivial on the nonzero integers. -/
theorem val_intCast_eq_one (hsq : ∀ x : K, 0 ≤ x * x) (hv : ConvexVal v) {n : ℤ} (hn : n ≠ 0) :
    v (n : K) = 1 := by
  have h0 : (0 : K) ≤ 1 := by simpa using hsq 1
  have h1 (k : ℕ) : (0 : K) ≤ k ∧ v (k : K) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact ⟨add_nonneg ih.1 h0, (v.map_add _ _).trans (max_le ih.2 v.map_one.le)⟩
  have h2 (k : ℕ) (hk : k ≠ 0) : v (k : K) = 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine le_antisymm (h1 _).2 ?_
    rw [← v.map_one]
    refine hv _ _ h0 ?_
    rw [Nat.succ_eq_add_one, Nat.cast_succ]
    exact le_add_of_nonneg_left (h1 j).1
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast]
    exact h2 k (by simpa using hn)
  · rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
    exact h2 k (by simpa using hn)

omit [StarRing K] in
/-- The monomials of an integer polynomial at one of its zeros. -/
theorem monomialBalanced_of_aeval_eq_zero (hsq : ∀ x : K, 0 ≤ x * x) (hv : ConvexVal v)
    {σ : Type*} {P : MvPolynomial σ ℤ} {x : σ → K} (h : aeval x P = 0) :
    MonomialBalanced v P x := by
  intro m hm h0
  have hval (n : P.support) : v ((P.coeff n.1 : K) * n.1.prod fun i k => x i ^ k) =
      v (n.1.prod fun i k => x i ^ k) := by
    rw [_root_.map_mul, val_intCast_eq_one hsq hv (mem_support_iff.1 n.2), one_mul]
  have hsum : ∑ n : P.support, (P.coeff n.1 : K) * n.1.prod (fun i k => x i ^ k) = 0 := by
    rw [aeval_def, eval₂_eq] at h
    rw [← h]
    exact Finset.sum_coe_sort P.support fun n => (P.coeff n : K) * n.prod fun i k => x i ^ k
  obtain ⟨n, hn, hle⟩ := exists_ne_val_le_of_sum_eq_zero (v := v) hsum (i := ⟨m, hm⟩)
    (by rwa [hval])
  rw [hval, hval] at hle
  exact ⟨n.1, n.2, fun h1 => hn (Subtype.ext h1), hle⟩

end Ring

variable {K : Type u} [Field K] [StarRing K]

/-- The four polynomials at the coordinates of an element with imaginary `p` and `r`. -/
theorem aeval_levelFive {p r : Tower K 3} (hp : re 3 p = 0) (hr : re 3 r = 0) (q s : Tower K 3) :
    aeval (levelFiveCoord p q r s) quadraticRePoly =
        dot 4 (mk p q) (mk p q) - dot 4 (mk r s) (mk r s) ∧
      aeval (levelFiveCoord p q r s) quadraticImPoly = 2 * dot 4 (mk p q) (mk r s) ∧
      aeval (levelFiveCoord p q r s) quarticRePoly = quarticRe p q r s ∧
      aeval (levelFiveCoord p q r s) quarticImPoly = quarticIm p q r s := by
  have h0 : levelFiveCoord p q r s (.inr 0) = re 3 q := rfl
  have h1 : levelFiveCoord p q r s (.inr 1) = re 3 s := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [quarticRePoly, quarticImPoly, quadraticRePoly, quadraticImPoly, _root_.map_sub,
      _root_.map_add, _root_.map_mul, _root_.map_pow, map_ofNat, aeval_halfForm, aeval_X, h0, h1,
      Matrix.cons_val, hp, hr, quarticRe, quarticIm, dot_mk]
    ring

/-- **The monomial condition.** At a zero divisor of level 5 the monomials of both parts of `Q`, or
those of both parts of `G`, have no strictly largest valuation. -/
theorem monomialBalanced_of_mul_eq_zero [TrivialStar K] [PartialOrder K] [IsOrderedAddMonoid K]
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    (hsq : ∀ x : K, 0 ≤ x * x) (hv : ConvexVal v) {p q r s : Tower K 3} {x : Tower K 5}
    (hx : x ≠ 0) (h : mk (mk p q) (mk r s) * x = 0) :
    (MonomialBalanced v quadraticRePoly (levelFiveCoord p q r s) ∧
        MonomialBalanced v quadraticImPoly (levelFiveCoord p q r s)) ∨
      (MonomialBalanced v quarticRePoly (levelFiveCoord p q r s) ∧
        MonomialBalanced v quarticImPoly (levelFiveCoord p q r s)) := by
  obtain ⟨hp, hr, hQ⟩ := criterion_of_mul_eq_zero hsq hx h
  obtain ⟨e1, e2, e3, e4⟩ := aeval_levelFive hp hr q s
  refine hQ.imp (fun hQ => ⟨?_, ?_⟩) fun hG => ⟨?_, ?_⟩ <;>
    apply monomialBalanced_of_aeval_eq_zero hsq hv
  · rw [e1, hQ.1, sub_self]
  · rw [e2, hQ.2, mul_zero]
  · rw [e3, hG.1]
  · rw [e4, hG.2]

end Monomial

end Tower

end CayleyDickson
