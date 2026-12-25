/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SedenionZeroDivisorValuation
public import GororobaMath.CayleyDickson.ZeroDivisorPairs

/-!
# Norm laws for the halves of a vanishing product at levels 4 and 5

Convention: the product of `Tower K k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`, `Tower.mk`
builds a pair, `Tower.re` is the coordinate of `1`, `Tower.dot` the trace form and `|x| ^ 2` its
value `dot x x`. The star of the commutative ring `K` is the identity, the inequalities take a
linear order on `K`, and the statements on valuations take a field. For a sedenion `a = mk p q`
with imaginary `p`, `halfArea p q` is the squared area `w(a) ^ 2` of the parallelogram that `p` and
the imaginary part of `q` span.

Biss, Christensen, Dugger and Isaksen, arXiv 0905.2987, Corollary 7.3 and Proposition 3.10, give
the eigenvalues `|a| ^ 2` and `|a| ^ 2 ± 2 w(a)` of `x ↦ star a (a x)` on the sedenions, so
`|a c| ^ 2` differs from `|a| ^ 2 |c| ^ 2` by at most `2 w(a) |c| ^ 2`. The proof here uses no
eigenvalue. The octonion norm is multiplicative, so with `c = mk g h` the difference is twice
`(h p) · (q star g) - (p g) · (star h q)`. That form is linear in `q`, vanishes at `q = 1` and, by
flexibility, at `q = p`; `q` may therefore be replaced by its part orthogonal to `1` and `p`, whose
norm times that of `p` is `w(a)`, and the Cauchy-Schwarz inequality ends the proof.

When `mk a b * mk c d = 0` at level 5, `|a c| = |b d|` and `|a d| = |b c|`. The two bounds for `a`
and the two for `b` add up to `|a| ^ 2 - 2 w(a) ≤ |b| ^ 2 + 2 w(b)`.

With `e = mk 0 1` the trace form of `a c` and `e c` is `re q |c| ^ 2`, and that of `d a` and
`d e` is `re q |d| ^ 2`. At a vanishing product `a c = -(d b)` and `d a = b c`, so
`re q (|c| ^ 2 + |d| ^ 2) = (b c) · (d e) - (d b) · (e c)`. The part `re s e` of `b` cancels, and
the Cauchy-Schwarz inequality leaves `(re q) ^ 2 ≤ |b'| ^ 2 + 2 w(b)` for `b' = b - re s e`.

## Main results

* `Tower.sq_dot_mul_sub_le`: the spectral bound of left multiplication by a sedenion.
* `Tower.dot_le_add_of_mul_eq_zero`: `|a| ^ 2 ≤ |b| ^ 2 + 2 (w(a) + w(b))` for the halves of a zero
  divisor `mk a b` of level 5.
* `Tower.sq_dot_sub_le_of_mul_eq_zero`: `|a| ^ 4 - 4 w(a) ^ 2 ≤ 4 |a| ^ 2 |b| ^ 2`;
  `Tower.sq_dot_sub_four_mul_halfArea` writes the left side as a sum of three terms, which are
  nonnegative over an ordered ring.
* `Tower.re_sq_le_of_mul_eq_zero`: the square of the real part of `q` is at most
  `|b'| ^ 2 + 2 w(b)`, so at most `2 |b'| ^ 2` (`Tower.re_sq_le_two_mul_of_mul_eq_zero`).
* `Tower.val_re_le_nrm_of_mul_eq_zero`, `Tower.nrm_eq_of_mul_eq_zero`,
  `Tower.exists_ne_val_mul_le_of_mul_eq_zero`: the consequences for a convex valuation, and
  `Tower.mk_swap_mul_eq_zero`, which exchanges `a` and `b` in all of them.
* `Tower.halves_of_mk_mul_mk_eq_zero`: the four halves of a vanishing product of nonzero sedenions
  are imaginary and pairwise orthogonal, and those of each factor have equal nonzero squared norm.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u w

section Defect

variable {K : Type u} [CommRing K] [StarRing K] [TrivialStar K]

/-- The Gram determinant of `p` and the imaginary part of `q`, for imaginary `p`: the squared area
of the parallelogram they span. -/
def halfArea (p q : Tower K 3) : K :=
  dot 3 p p * (dot 3 q q - re 3 q * re 3 q) - dot 3 p q * dot 3 p q

/-- The cross term of the squared norm of a sedenion product. -/
def crossTerm (p q g h : Tower K 3) : K :=
  dot 3 (h * p) (q * star g) - dot 3 (p * g) (star h * q)

theorem dot_mk_mul_self (p q g h : Tower K 3) :
    dot 4 (mk p q * mk g h) (mk p q * mk g h) =
      (dot 3 p p + dot 3 q q) * (dot 3 g g + dot 3 h h) + 2 * crossTerm p q g h := by
  rw [mk_mul_mk, dot_mk, dot_sub_self, dot_add_self]
  simp only [dot_mul_self_of_le_three (le_refl 3), dot_star_star, crossTerm]
  ring

theorem crossTerm_one (p g h : Tower K 3) : crossTerm p 1 g h = 0 := by
  rw [crossTerm, one_mul, mul_one, (dot_mul_adjoint 3 h p (star g)).2, ← star_mul,
    ← dot_star_star 3 (p * g) (star h), star_star, dot_comm 3 h, sub_self]

theorem crossTerm_self [IsDomain K] (h2 : (2 : K) ≠ 0) {p : Tower K 3} (hp : re 3 p = 0)
    (g h : Tower K 3) : crossTerm p p g h = 0 := by
  have hs := star_eq_neg_of_re_eq_zero hp
  have h1 : dot 3 (h * p) (p * star g) = -dot 3 h (p * star g * p) := by
    rw [(dot_mul_adjoint 3 h p _).2, hs, mul_neg, dot_neg_right]
  have h3 : dot 3 (p * g) (star h * p) = -dot 3 h (p * (star g * p)) := by
    rw [← dot_star_star 3 (p * g), star_mul, star_mul, star_star, hs, mul_neg, neg_mul,
      dot_neg_left, dot_neg_right, neg_neg, dot_comm 3 (star g * p),
      (dot_mul_adjoint 3 p h _).1, hs, neg_mul, dot_neg_right]
  rw [crossTerm, h1, h3, mul_mul_self_eq (mul_right_injective₀ h2), sub_self]

theorem crossTerm_combine (p q x : Tower K 3) (r s t : K) (g h : Tower K 3) :
    crossTerm p (r • q - s • 1 - t • x) g h =
      r * crossTerm p q g h - s * crossTerm p 1 g h - t * crossTerm p x g h := by
  simp only [crossTerm, sub_mul, mul_sub, smul_mul_assoc', mul_smul_comm', dot_sub_right,
    dot_smul_right]
  ring

/-- The trace form of `a c` and `e c` for `a = mk p q` and `e = mk 0 1`. -/
theorem dot_mk_mul_mk_zero_one_mul [IsDomain K] (h2 : (2 : K) ≠ 0) (p q : Tower K 3)
    (c : Tower K 4) : dot 4 (mk p q * c) (mk 0 1 * c) = re 3 q * dot 4 c c := by
  obtain ⟨g, h, rfl⟩ : ∃ g h : Tower K 3, c = mk g h := ⟨_, _, rfl⟩
  have h0 := dot_mk_mul_self p q g h
  have h1 := dot_mk_mul_self 0 1 g h
  have h3 := dot_mk_mul_self p (q + 1) g h
  have hx : crossTerm p (q + 1) g h = crossTerm p q g h := by
    have h4 : crossTerm p (q + 1) g h = crossTerm p q g h + crossTerm p 1 g h := by
      simp only [crossTerm, add_mul, mul_add, dot_add_right]
      ring
    rw [h4, crossTerm_one, add_zero]
  have hs : (mk p (q + 1) : Tower K 4) = mk p q + mk 0 1 := by rw [add_mk, add_zero]
  have h5 : dot 3 (1 : Tower K 3) 1 = 1 := by rw [dot_one_right, re_one]
  have h6 : dot 3 (1 : Tower K 3) q = re 3 q := by rw [dot_comm, dot_one_right]
  have h7 := dot_one_right 3 q
  rw [hx, hs, add_mul, dot_add_left, dot_add_right, dot_add_right,
    dot_comm 4 (mk 0 1 * mk g h) (mk p q * mk g h), h0, h1, crossTerm_one, dot_zero_left] at h3
  simp only [dot_add_left, dot_add_right, h5, h6, h7] at h3
  rw [dot_mk]
  refine mul_left_cancel₀ h2 ?_
  linear_combination h3

/-- The trace form of `d a` and `d e` for `a = mk p q` and `e = mk 0 1`. -/
theorem dot_mul_mk_mul_mk_zero_one [IsDomain K] (h2 : (2 : K) ≠ 0) (p q : Tower K 3)
    (d : Tower K 4) : dot 4 (d * mk p q) (d * mk 0 1) = re 3 q * dot 4 d d := by
  have h := dot_mk_mul_mk_zero_one_mul h2 (star p) (-q) (star d)
  have he : star (mk 0 1 : Tower K 4) = -mk 0 1 := by rw [star_mk, star_zero, neg_mk, neg_zero]
  have hq : re 3 (-q) = -re 3 q := by rw [← dot_one_right, dot_neg_left, dot_one_right]
  rw [← dot_star_star 4 (d * mk p q), star_mul, star_mul, he, neg_mul, dot_neg_right, star_mk, h,
    dot_star_star, hq]
  ring

omit [TrivialStar K] in
theorem dot_sub_re_self {k : ℕ} (x : Tower K k) :
    dot k (x - re k x • 1) (x - re k x • 1) = dot k x x - re k x * re k x := by
  have h1 : re k (x - re k x • 1) = 0 := by
    rw [← dot_one_right, dot_sub_left, dot_smul_left, dot_one_right, dot_one_right, re_one, mul_one,
      sub_self]
  rw [dot_sub_right, dot_smul_right, dot_one_right, h1, mul_zero, sub_zero, dot_sub_left,
    dot_smul_left, dot_comm k 1, dot_one_right]

end Defect

section Order

variable {K : Type u} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K]
  [TrivialStar K]

omit [TrivialStar K] in
/-- The Cauchy-Schwarz inequality of the trace form. -/
theorem dot_mul_dot_le {k : ℕ} (x y : Tower K k) :
    dot k x y ^ 2 ≤ dot k x x * dot k y y := by
  rw [dot_eq_sum_repr, dot_eq_sum_repr, dot_eq_sum_repr]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (basis K k).repr x i) fun i => (basis K k).repr y i

theorem crossTerm_sq_le_norms (p t g h : Tower K 3) : crossTerm p t g h ^ 2 ≤
    4 * (dot 3 p p * dot 3 t t) * (dot 3 g g * dot 3 h h) := by
  have h1 := dot_mul_dot_le (h * p) (t * star g)
  have h2 := dot_mul_dot_le (p * g) (star h * t)
  simp only [dot_mul_self_of_le_three (le_refl 3), dot_star_star] at h1 h2
  rw [crossTerm]
  nlinarith [sq_nonneg (dot 3 (h * p) (t * star g) + dot 3 (p * g) (star h * t))]

omit [LinearOrder K] [IsStrictOrderedRing K] [TrivialStar K] in
/-- The part of `q` orthogonal to `1` and to an imaginary `p`, scaled by `|p| ^ 2`. -/
theorem dot_orthogonal_part {p : Tower K 3} (hp : re 3 p = 0) (q : Tower K 3) :
    dot 3 (dot 3 p p • q - (dot 3 p p * re 3 q) • 1 - dot 3 p q • p)
      (dot 3 p p • q - (dot 3 p p * re 3 q) • 1 - dot 3 p q • p) = dot 3 p p * halfArea p q := by
  have h1 : dot 3 (1 : Tower K 3) 1 = 1 := by rw [dot_one_right, re_one]
  have h2 : dot 3 (1 : Tower K 3) q = re 3 q := by rw [dot_comm, dot_one_right]
  have h3 : dot 3 (1 : Tower K 3) p = 0 := by rw [dot_comm, dot_one_right, hp]
  have h4 : dot 3 p (1 : Tower K 3) = 0 := by rw [dot_one_right, hp]
  have h5 := dot_one_right 3 q
  simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, h1, h2, h3, h4, h5,
    dot_comm 3 q p, halfArea]
  ring

omit [TrivialStar K] in
theorem halfArea_nonneg {p : Tower K 3} (hp : re 3 p = 0) (q : Tower K 3) : 0 ≤ halfArea p q := by
  by_cases h0 : p = 0
  · rw [halfArea, h0, dot_zero_left, dot_zero_left, zero_mul, zero_mul, sub_zero]
  have hn : 0 < dot 3 p p := lt_of_le_of_ne (dot_self_nonneg mul_self_nonneg 3 p)
    (dot_self_ne_zero mul_self_nonneg h0).symm
  refine nonneg_of_mul_nonneg_right ?_ hn
  rw [← dot_orthogonal_part hp q]
  exact dot_self_nonneg mul_self_nonneg 3 _

theorem crossTerm_sq_le {p : Tower K 3} (hp : re 3 p = 0) (q g h : Tower K 3) :
    crossTerm p q g h ^ 2 ≤ 4 * halfArea p q * (dot 3 g g * dot 3 h h) := by
  by_cases h0 : p = 0
  · have h1 : crossTerm 0 q g h = 0 := by
      rw [crossTerm, mul_zero, zero_mul, dot_zero_left, dot_zero_left, sub_zero]
    rw [halfArea, h0, h1, dot_zero_left, dot_zero_left]
    simp
  have hn : 0 < dot 3 p p := lt_of_le_of_ne (dot_self_nonneg mul_self_nonneg 3 p)
    (dot_self_ne_zero mul_self_nonneg h0).symm
  have h1 := crossTerm_sq_le_norms p
    (dot 3 p p • q - (dot 3 p p * re 3 q) • 1 - dot 3 p q • p) g h
  rw [dot_orthogonal_part hp, crossTerm_combine, crossTerm_one, crossTerm_self two_ne_zero hp] at h1
  refine le_of_mul_le_mul_left ?_ (pow_pos hn 2)
  linear_combination h1

/-- The spectral bound of a sedenion `a = mk p q` with imaginary `p`: the squared norm of `a c`
differs from `|a| ^ 2 |c| ^ 2` by at most `2 w |c| ^ 2`, where `w ^ 2 = halfArea p q`. -/
theorem sq_dot_mul_sub_le {p : Tower K 3} (hp : re 3 p = 0) (q : Tower K 3) (c : Tower K 4) :
    (dot 4 (mk p q * c) (mk p q * c) - dot 4 (mk p q) (mk p q) * dot 4 c c) ^ 2 ≤
      4 * halfArea p q * dot 4 c c ^ 2 := by
  obtain ⟨g, h, rfl⟩ : ∃ g h : Tower K 3, c = mk g h := ⟨_, _, rfl⟩
  have h1 := crossTerm_sq_le hp q g h
  have h2 := halfArea_nonneg hp q
  have h3 := mul_nonneg h2 (sq_nonneg (dot 3 g g - dot 3 h h))
  rw [dot_mk_mul_self, dot_mk, dot_mk]
  linear_combination 4 * h1 + 4 * h3

omit [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] in
/-- The quartic `|a| ^ 4 - 4 w ^ 2` of a sedenion `a = mk p q` as a sum of three terms, which are
nonnegative over an ordered ring. -/
theorem sq_dot_sub_four_mul_halfArea (p q : Tower K 3) :
    dot 4 (mk p q) (mk p q) ^ 2 - 4 * halfArea p q =
      (dot 3 p p - (dot 3 q q - re 3 q * re 3 q)) ^ 2 + 4 * dot 3 p q ^ 2 +
      re 3 q ^ 2 * (2 * dot 3 p p + 2 * (dot 3 q q - re 3 q * re 3 q) + re 3 q ^ 2) := by
  rw [dot_mk, halfArea]
  ring

omit [TrivialStar K] in
theorem re_sq_le_dot_self {k : ℕ} (q : Tower K k) : re k q * re k q ≤ dot k q q := by
  have h := dot_mul_dot_le q (1 : Tower K k)
  rwa [dot_one_right, dot_one_right, re_one, mul_one, sq] at h

omit [TrivialStar K] in
theorem four_mul_halfArea_le (p q : Tower K 3) :
    4 * halfArea p q ≤ dot 4 (mk p q) (mk p q) ^ 2 := by
  have h := sq_dot_sub_four_mul_halfArea p q
  have h1 := re_sq_le_dot_self q
  have h2 := dot_self_nonneg mul_self_nonneg 3 p
  have h3 := mul_nonneg (sq_nonneg (re 3 q)) (add_nonneg (add_nonneg
    (mul_nonneg zero_le_two h2) (mul_nonneg zero_le_two (sub_nonneg.2 h1))) (sq_nonneg (re 3 q)))
  linarith [sq_nonneg (dot 3 p p - (dot 3 q q - re 3 q * re 3 q)), sq_nonneg (dot 3 p q)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The squared norms of the four products of halves of a vanishing product agree in pairs. -/
theorem dot_mul_eq_of_mk_mul_mk_eq_zero {k : ℕ} {a b c d : Tower K k}
    (h : mk a b * mk c d = 0) :
    dot k (a * c) (a * c) = dot k (b * d) (b * d) ∧
      dot k (a * d) (a * d) = dot k (b * c) (b * c) := by
  rw [mk_mul_mk, zero_eq_mk, mk_inj] at h
  constructor
  · rw [sub_eq_zero.1 h.1, dot_star_mul_self, dot_mul_self_comm]
  · rw [dot_mul_self_comm a d, eq_neg_of_add_eq_zero_left h.2, dot_neg_left, dot_neg_right, neg_neg,
      dot_mul_self_comm b, dot_star_mul_self, dot_mul_self_comm]

omit [StarRing K] [TrivialStar K] in
/-- The arithmetic of the level-5 law: two products whose squared norms agree in pairs, each within
its spectral bound. -/
theorem le_of_spectral_bounds {A B C D x y s t : K} (hC : 0 ≤ C) (hD : 0 ≤ D) (hCD : 0 < C + D)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : (x - A * C) ^ 2 ≤ 4 * s ^ 2 * C ^ 2)
    (h2 : (y - A * D) ^ 2 ≤ 4 * s ^ 2 * D ^ 2) (h3 : (x - B * D) ^ 2 ≤ 4 * t ^ 2 * D ^ 2)
    (h4 : (y - B * C) ^ 2 ≤ 4 * t ^ 2 * C ^ 2) : A ≤ B + 2 * (s + t) := by
  have key : ∀ {e r E : K}, 0 ≤ r → 0 ≤ E → e ^ 2 ≤ 4 * r ^ 2 * E ^ 2 → |e| ≤ 2 * r * E :=
    fun {e r E} hr hE h => abs_le_of_sq_le_sq (by linear_combination h) (by positivity)
  have k1 := (abs_le.1 (key hs hC h1)).1
  have k2 := (abs_le.1 (key hs hD h2)).1
  have k3 := (abs_le.1 (key ht hD h3)).2
  have k4 := (abs_le.1 (key ht hC h4)).2
  refine le_of_mul_le_mul_right ?_ hCD
  linear_combination k1 + k2 + k3 + k4

variable {p q r s : Tower K 3} {c d : Tower K 4}

/-- The hypotheses of the arithmetic lemma at a vanishing product. -/
theorem spectral_bounds_of_mul_eq_zero (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0)
    (hx : (mk c d : Tower K 5) ≠ 0) (h : mk (mk p q) (mk r s) * mk c d = 0) :
    re 3 p = 0 ∧ re 3 r = 0 ∧ 0 < dot 4 c c + dot 4 d d := by
  obtain ⟨hp, hr, -, -⟩ := re_halves_eq_zero_of_mk_mul_eq_zero mul_self_nonneg h hy hx
  refine ⟨hp, hr, lt_of_le_of_ne ?_ ?_⟩
  · exact add_nonneg (dot_self_nonneg mul_self_nonneg 4 c) (dot_self_nonneg mul_self_nonneg 4 d)
  · have h1 := dot_self_ne_zero mul_self_nonneg hx
    rw [dot_mk] at h1
    exact h1.symm

/-- The sharp form of the level-5 law. For a zero divisor `mk a b` with `a = mk p q` and
`b = mk r s`, the squared norms of the halves differ by at most twice the sum of the areas. -/
theorem dot_le_add_of_mul_eq_zero (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0)
    (hx : (mk c d : Tower K 5) ≠ 0) (h : mk (mk p q) (mk r s) * mk c d = 0) {u v : K}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hpq : halfArea p q ≤ u ^ 2) (hrs : halfArea r s ≤ v ^ 2) :
    dot 4 (mk p q) (mk p q) ≤ dot 4 (mk r s) (mk r s) + 2 * (u + v) := by
  obtain ⟨hp, hr, hcd⟩ := spectral_bounds_of_mul_eq_zero hy hx h
  obtain ⟨e1, e2⟩ := dot_mul_eq_of_mk_mul_mk_eq_zero h
  have hm : ∀ {g U E : K}, g ≤ U ^ 2 → 4 * g * E ^ 2 ≤ 4 * U ^ 2 * E ^ 2 := fun {g U E} hg =>
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg E)
  exact le_of_spectral_bounds (dot_self_nonneg mul_self_nonneg 4 c)
    (dot_self_nonneg mul_self_nonneg 4 d) hcd hu hv
    ((sq_dot_mul_sub_le hp q c).trans (hm hpq)) ((sq_dot_mul_sub_le hp q d).trans (hm hpq))
    (e1 ▸ (sq_dot_mul_sub_le hr s d).trans (hm hrs))
    (e2 ▸ (sq_dot_mul_sub_le hr s c).trans (hm hrs))

/-- The level-5 law: `|a| ^ 4 - 4 w(a) ^ 2 ≤ 4 |a| ^ 2 |b| ^ 2` for a zero divisor `mk a b`. -/
theorem sq_dot_sub_le_of_mul_eq_zero (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0)
    (hx : (mk c d : Tower K 5) ≠ 0) (h : mk (mk p q) (mk r s) * mk c d = 0) :
    dot 4 (mk p q) (mk p q) ^ 2 - 4 * halfArea p q ≤
      4 * dot 4 (mk p q) (mk p q) * dot 4 (mk r s) (mk r s) := by
  obtain ⟨hp, hr, hcd⟩ := spectral_bounds_of_mul_eq_zero hy hx h
  obtain ⟨e1, e2⟩ := dot_mul_eq_of_mk_mul_mk_eq_zero h
  have b1 := sq_dot_mul_sub_le hp q c
  have b2 := sq_dot_mul_sub_le hp q d
  have b3 := (sq_dot_mul_sub_le hr s d).trans
    (mul_le_mul_of_nonneg_right (four_mul_halfArea_le r s) (sq_nonneg _))
  have b4 := (sq_dot_mul_sub_le hr s c).trans
    (mul_le_mul_of_nonneg_right (four_mul_halfArea_le r s) (sq_nonneg _))
  rw [← e1] at b3
  rw [← e2] at b4
  have hA := dot_self_nonneg (mul_self_nonneg (R := K)) 4 (mk p q)
  have hB := dot_self_nonneg (mul_self_nonneg (R := K)) 4 (mk r s)
  have hC := dot_self_nonneg (mul_self_nonneg (R := K)) 4 c
  have hD := dot_self_nonneg (mul_self_nonneg (R := K)) 4 d
  have hG := halfArea_nonneg hp q
  generalize dot 4 (mk p q) (mk p q) = A at *
  generalize dot 4 (mk r s) (mk r s) = B at *
  generalize dot 4 c c = C at *
  generalize dot 4 d d = D at *
  generalize dot 4 (mk p q * c) (mk p q * c) = x at *
  generalize dot 4 (mk p q * d) (mk p q * d) = y at *
  generalize halfArea p q = G at *
  have k3 := (abs_le.1 (abs_le_of_sq_le_sq (b3.trans_eq (mul_pow B D 2).symm)
    (mul_nonneg hB hD))).2
  have k4 := (abs_le.1 (abs_le_of_sq_le_sq (b4.trans_eq (mul_pow B C 2).symm)
    (mul_nonneg hB hC))).2
  rcases le_total A (2 * B) with hAB | hAB
  · have h1 := mul_le_mul_of_nonneg_left hAB hA
    have h2 := mul_nonneg hA hB
    linarith
  have hxy : (A - 2 * B) * (C + D) ≤ (A * C - x) + (A * D - y) := by linear_combination k3 + k4
  have hprod : (A * C - x) * (A * D - y) ≤ 4 * G * (C * D) := by
    refine (abs_le.1 (abs_le_of_sq_le_sq ?_ (by positivity))).2
    calc ((A * C - x) * (A * D - y)) ^ 2 = (x - A * C) ^ 2 * (y - A * D) ^ 2 := by ring
      _ ≤ (4 * G * C ^ 2) * (4 * G * D ^ 2) := mul_le_mul b1 b2 (sq_nonneg _) (by positivity)
      _ = (4 * G * (C * D)) ^ 2 := by ring
  have hsq : ((A - 2 * B) * (C + D)) ^ 2 ≤ 4 * G * (C + D) ^ 2 := by
    refine (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hAB) hcd.le) hxy 2).trans ?_
    linear_combination b1 + b2 + 2 * hprod
  have hfin : (A - 2 * B) ^ 2 ≤ 4 * G := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hcd 2)
    linear_combination hsq
  linear_combination hfin + 4 * sq_nonneg B

omit [LinearOrder K] [IsStrictOrderedRing K] [TrivialStar K] in
/-- The area of `mk p q` does not depend on the real part of `q`. -/
theorem halfArea_sub_smul_one {p : Tower K 3} (hp : re 3 p = 0) (q : Tower K 3) (t : K) :
    halfArea p (q - t • 1) = halfArea p q := by
  have h1 : dot 3 (1 : Tower K 3) 1 = 1 := by rw [dot_one_right, re_one]
  have h2 : dot 3 (1 : Tower K 3) q = re 3 q := by rw [dot_comm, dot_one_right]
  have h3 : re 3 (q - t • 1) = re 3 q - t := by
    rw [← dot_one_right, dot_sub_left, dot_smul_left, h1, dot_one_right, mul_one]
  simp only [halfArea, h3, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, h2,
    dot_one_right, hp]
  ring

/-- A bound `n` of left multiplication by `b' = mk r (s - re s)` bounds the square of the real part
of `q` at a zero divisor `mk (mk p q) (mk r s)`. -/
theorem re_sq_le_of_forall_dot_mul_le (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0)
    (hx : (mk c d : Tower K 5) ≠ 0) (h : mk (mk p q) (mk r s) * mk c d = 0) {n : K} (hn : 0 ≤ n)
    (hb : ∀ x : Tower K 4, dot 4 (mk r (s - re 3 s • 1) * x) (mk r (s - re 3 s • 1) * x) ≤
      n * dot 4 x x) : re 3 q ^ 2 ≤ n := by
  obtain ⟨-, -, hc, hd⟩ := re_halves_eq_zero_of_mk_mul_eq_zero mul_self_nonneg h hy hx
  obtain ⟨-, -, hcd⟩ := spectral_bounds_of_mul_eq_zero hy hx h
  rw [mk_mul_mk, zero_eq_mk, mk_inj, star_eq_neg_of_re_eq_zero hc, star_eq_neg_of_re_eq_zero hd,
    neg_mul, sub_neg_eq_add, mul_neg, ← sub_eq_add_neg] at h
  have e1 := dot_mk_mul_mk_zero_one_mul two_ne_zero p q c
  have e2 := dot_mul_mk_mul_mk_zero_one two_ne_zero p q d
  have n1 := dot_mk_mul_mk_zero_one_mul two_ne_zero 0 1 c
  have n2 := dot_mul_mk_mul_mk_zero_one two_ne_zero 0 1 d
  rw [re_one, one_mul] at n1 n2
  have hs : (mk r s : Tower K 4) = mk r (s - re 3 s • 1) + re 3 s • mk 0 1 := by
    rw [smul_mk, smul_zero, add_mk, add_zero, sub_add_cancel]
  rw [eq_neg_of_add_eq_zero_left h.1, hs, mul_add, mul_smul_comm', dot_neg_left, dot_add_left,
    dot_smul_left] at e1
  rw [sub_eq_zero.1 h.2, hs, add_mul, smul_mul_assoc', dot_add_left, dot_smul_left] at e2
  have k1 := dot_mul_dot_le (d * mk r (s - re 3 s • 1)) (mk 0 1 * c)
  have k2 := dot_mul_dot_le (mk r (s - re 3 s • 1) * c) (d * mk 0 1)
  have b1 := hb c
  have b2 := hb d
  rw [dot_mul_self_comm] at b2
  rw [n1] at k1
  rw [n2] at k2
  have hC := dot_self_nonneg (mul_self_nonneg (R := K)) 4 c
  have hD := dot_self_nonneg (mul_self_nonneg (R := K)) 4 d
  have k3 := k1.trans (mul_le_mul_of_nonneg_right b2 hC)
  have k4 := k2.trans (mul_le_mul_of_nonneg_right b1 hD)
  have hc' := dot_comm 4 (d * mk 0 1) (mk 0 1 * c)
  generalize dot 4 (d * mk r (s - re 3 s • 1)) (mk 0 1 * c) = y at *
  generalize dot 4 (mk r (s - re 3 s • 1) * c) (d * mk 0 1) = x at *
  generalize dot 4 c c = C at *
  generalize dot 4 d d = D at *
  have hq : re 3 q * (C + D) = x - y := by linear_combination -e1 - e2 - re 3 s * hc'
  refine le_of_mul_le_mul_right ?_ (pow_pos hcd 2)
  rw [← mul_pow, hq]
  linear_combination 2 * k3 + 2 * k4 + sq_nonneg (x + y) + mul_nonneg hn (sq_nonneg (C - D))

/-- The law of the real part. For a zero divisor `mk (mk p q) (mk r s)` the square of the real part
of `q` is at most `|b'| ^ 2 + 2 w(b)`, where `b' = mk r (s - re s)` and
`w(b) ^ 2 = halfArea r s`. -/
theorem re_sq_le_of_mul_eq_zero (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0)
    (hx : (mk c d : Tower K 5) ≠ 0) (h : mk (mk p q) (mk r s) * mk c d = 0) {u : K} (hu : 0 ≤ u)
    (hrs : halfArea r s ≤ u ^ 2) :
    re 3 q ^ 2 ≤ dot 4 (mk r (s - re 3 s • 1)) (mk r (s - re 3 s • 1)) + 2 * u := by
  obtain ⟨-, hr, -⟩ := spectral_bounds_of_mul_eq_zero hy hx h
  have h0 := dot_self_nonneg (mul_self_nonneg (R := K)) 4 (mk r (s - re 3 s • 1))
  refine re_sq_le_of_forall_dot_mul_le hy hx h (add_nonneg h0 (mul_nonneg zero_le_two hu))
    fun x => ?_
  have h1 := sq_dot_mul_sub_le hr (s - re 3 s • 1) x
  rw [halfArea_sub_smul_one hr] at h1
  have hX := dot_self_nonneg (mul_self_nonneg (R := K)) 4 x
  have h2 := mul_le_mul_of_nonneg_right hrs (sq_nonneg (dot 4 x x))
  have h3 : 4 * halfArea r s * dot 4 x x ^ 2 ≤ (2 * u * dot 4 x x) ^ 2 := by
    linear_combination 4 * h2
  have h4 := (abs_le.1 (abs_le_of_sq_le_sq (h1.trans h3)
    (mul_nonneg (mul_nonneg zero_le_two hu) hX))).2
  linear_combination h4

/-- The square of the real part of `q` is at most `2 |b'| ^ 2` for a zero divisor
`mk (mk p q) (mk r s)` and `b' = mk r (s - re s)`. -/
theorem re_sq_le_two_mul_of_mul_eq_zero (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0)
    (hx : (mk c d : Tower K 5) ≠ 0) (h : mk (mk p q) (mk r s) * mk c d = 0) :
    re 3 q ^ 2 ≤ 2 * dot 4 (mk r (s - re 3 s • 1)) (mk r (s - re 3 s • 1)) := by
  obtain ⟨-, hr, -⟩ := spectral_bounds_of_mul_eq_zero hy hx h
  have h0 := dot_self_nonneg (mul_self_nonneg (R := K)) 4 (mk r (s - re 3 s • 1))
  refine re_sq_le_of_forall_dot_mul_le hy hx h (mul_nonneg zero_le_two h0) fun x => ?_
  have h1 := (sq_dot_mul_sub_le hr (s - re 3 s • 1) x).trans
    (mul_le_mul_of_nonneg_right (four_mul_halfArea_le r (s - re 3 s • 1)) (sq_nonneg _))
  have h2 := (abs_le.1 (abs_le_of_sq_le_sq (h1.trans_eq (mul_pow _ _ 2).symm)
    (mul_nonneg h0 (dot_self_nonneg mul_self_nonneg 4 x)))).2
  linear_combination h2

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The law holds with the halves exchanged: `mk b a` annihilates `mk c (-d)` when `mk a b`
annihilates `mk c d` and `c`, `d` are imaginary. -/
theorem mk_swap_mul_eq_zero {k : ℕ} {a b c d : Tower K k} (hc : re k c = 0) (hd : re k d = 0)
    (h : mk a b * mk c d = 0) : mk b a * mk c (-d) = 0 := by
  rw [mk_mul_mk, zero_eq_mk, mk_inj, star_eq_neg_of_re_eq_zero hc, star_eq_neg_of_re_eq_zero hd,
    neg_mul, sub_neg_eq_add, mul_neg, ← sub_eq_add_neg] at h
  rw [mk_mul_mk, zero_eq_mk, mk_inj, star_neg, star_eq_neg_of_re_eq_zero hc,
    star_eq_neg_of_re_eq_zero hd, neg_neg, sub_eq_zero.1 h.2, sub_self, neg_mul, mul_neg,
    ← neg_add, add_comm, h.1, neg_zero]
  exact ⟨rfl, rfl⟩

/-- The two squares of the quartic are each at most `4 |a| ^ 2 |b| ^ 2`. -/
theorem terms_le_of_mul_eq_zero (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0)
    (hx : (mk c d : Tower K 5) ≠ 0) (h : mk (mk p q) (mk r s) * mk c d = 0) :
    (dot 3 p p - (dot 3 q q - re 3 q * re 3 q)) ^ 2 ≤
        4 * (dot 4 (mk p q) (mk p q) * dot 4 (mk r s) (mk r s)) ∧
      dot 3 p q ^ 2 ≤ dot 4 (mk p q) (mk p q) * dot 4 (mk r s) (mk r s) := by
  have h0 := sq_dot_sub_le_of_mul_eq_zero hy hx h
  rw [sq_dot_sub_four_mul_halfArea] at h0
  have h1 := re_sq_le_dot_self q
  have h2 := dot_self_nonneg (mul_self_nonneg (R := K)) 3 p
  have h3 : re 3 q ^ 2 * dot 4 (mk p q) (mk p q) ≤
      re 3 q ^ 2 * (2 * dot 3 p p + 2 * (dot 3 q q - re 3 q * re 3 q) + re 3 q ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [dot_mk, sq]
    linarith
  have h4 := mul_nonneg (sq_nonneg (re 3 q)) (dot_self_nonneg (mul_self_nonneg (R := K)) 4 (mk p q))
  have h5 := sq_nonneg (dot 3 p p - (dot 3 q q - re 3 q * re 3 q))
  have h6 := sq_nonneg (dot 3 p q)
  exact ⟨by linarith, by linarith⟩

end Order

section Valuation

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K]
  [TrivialStar K] {p q r s : Tower K 3} {c d : Tower K 4} {Γ : Type w}
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

omit [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] in
theorem val_four_le_one : v 4 ≤ 1 := by
  have h2 : v ((1 : K) + 1) ≤ 1 := (v.map_add _ _).trans (by rw [_root_.map_one, max_self])
  have h4 : (4 : K) = (1 + 1) + (1 + 1) := by norm_num
  rw [h4]
  exact (v.map_add _ _).trans (max_le h2 h2)

/-- (L1) The real coordinate of the second octonion half of `a` is at most the valuation of `b`
without that coordinate of its own. -/
theorem val_re_le_nrm_of_mul_eq_zero (hv : ConvexVal v)
    (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0) (hx : (mk c d : Tower K 5) ≠ 0)
    (h : mk (mk p q) (mk r s) * mk c d = 0) :
    v (re 3 q) ≤ nrm v 4 (mk r (s - re 3 s • 1)) := by
  have h0 := dot_self_nonneg (mul_self_nonneg (R := K)) 4 (mk r (s - re 3 s • 1))
  have h1 := hv _ _ (sq_nonneg (re 3 q)) ((re_sq_le_two_mul_of_mul_eq_zero hy hx h).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : K) ≤ 4) h0))
  rw [_root_.map_mul, _root_.map_pow, val_dot_self mul_self_nonneg hv] at h1
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
    (h1.trans (mul_le_of_le_one_left zero_le val_four_le_one))

omit [TrivialStar K] in
/-- Removing the real part of the second half does not raise the valuation of a pair. -/
theorem nrm_mk_sub_re_le (hv : ConvexVal v) (r s : Tower K 3) :
    nrm v 4 (mk r (s - re 3 s • 1)) ≤ nrm v 4 (mk r s) := by
  have h1 : dot 4 (mk r (s - re 3 s • 1)) (mk r (s - re 3 s • 1)) ≤ dot 4 (mk r s) (mk r s) := by
    rw [dot_mk, dot_mk, dot_sub_re_self]
    linear_combination mul_self_nonneg (re 3 s)
  have h2 := hv _ _ (dot_self_nonneg mul_self_nonneg 4 _) h1
  rw [val_dot_self mul_self_nonneg hv, val_dot_self mul_self_nonneg hv] at h2
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 h2

/-- (L2) When `|b| < |a|` in valuation, both octonion halves of `a`, the second without its real
part, have the valuation of `a`. -/
theorem nrm_eq_of_mul_eq_zero (hv : ConvexVal v)
    (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0) (hx : (mk c d : Tower K 5) ≠ 0)
    (h : mk (mk p q) (mk r s) * mk c d = 0) (hba : nrm v 4 (mk r s) < nrm v 4 (mk p q)) :
    nrm v 3 p = nrm v 4 (mk p q) ∧ nrm v 3 (q - re 3 q • 1) = nrm v 4 (mk p q) := by
  have hq' := dot_sub_re_self q
  have hA0 : 0 < nrm v 4 (mk p q) := lt_of_le_of_lt zero_le hba
  have h0 := hv _ _ (sq_nonneg _) (terms_le_of_mul_eq_zero hy hx h).1
  have h1 := (val_re_le_nrm_of_mul_eq_zero hv hy hx h).trans (nrm_mk_sub_re_le hv r s)
  have hX := val_dot_self (v := v) mul_self_nonneg hv 3 p
  have hY := val_dot_self (v := v) mul_self_nonneg hv 3 (q - re 3 q • 1)
  have hN := val_dot_self (v := v) mul_self_nonneg hv 4 (mk p q)
  have hsum : dot 4 (mk p q) (mk p q) = dot 3 p p + dot 3 (q - re 3 q • 1) (q - re 3 q • 1) +
      re 3 q ^ 2 := by rw [hq', dot_mk]; ring
  simp only [_root_.map_mul, _root_.map_pow, val_dot_self mul_self_nonneg hv, ← hq'] at h0
  have hd : v (dot 3 p p - dot 3 (q - re 3 q • 1) (q - re 3 q • 1)) < nrm v 4 (mk p q) ^ 2 := by
    refine (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (lt_of_le_of_lt h0 ?_)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right val_four_le_one zero_le) ?_
    rw [one_mul, sq (nrm v 4 (mk p q) ^ 2)]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hba zero_le two_ne_zero) (pow_pos hA0 2)
  have hz : v (re 3 q ^ 2) < nrm v 4 (mk p q) ^ 2 := by
    rw [_root_.map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_lt h1 hba) zero_le two_ne_zero
  have hle : ∀ x : Tower K 3, dot 3 x x ≤ dot 4 (mk p q) (mk p q) →
      ¬ v (dot 3 x x) < nrm v 4 (mk p q) ^ 2 → nrm v 3 x = nrm v 4 (mk p q) := fun x hx1 hx2 => by
    have h2 := hv _ _ (dot_self_nonneg mul_self_nonneg 3 x) hx1
    rw [hN] at h2
    have h3 := le_antisymm h2 (not_lt.1 hx2)
    rw [val_dot_self mul_self_nonneg hv] at h3
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).1 h3
  have hp0 := dot_self_nonneg (mul_self_nonneg (R := K)) 3 p
  have hq0 := dot_self_nonneg (mul_self_nonneg (R := K)) 3 (q - re 3 q • 1)
  have hz0 := sq_nonneg (re 3 q)
  have hcon : ¬ (v (dot 3 p p) < nrm v 4 (mk p q) ^ 2 ∧
      v (dot 3 (q - re 3 q • 1) (q - re 3 q • 1)) < nrm v 4 (mk p q) ^ 2) := fun ⟨k1, k2⟩ => by
    rw [hsum] at hN
    exact absurd hN (v.map_add_lt (v.map_add_lt k1 k2) hz).ne
  refine ⟨hle p (by linarith) fun k => hcon ⟨k, ?_⟩, hle _ (by linarith) fun k => hcon ⟨?_, k⟩⟩
  · have h2 := v.map_sub_lt k hd
    rwa [sub_sub_cancel] at h2
  · have h2 := v.map_add_lt hd k
    rwa [sub_add_cancel] at h2

/-- (L3) A product of corresponding coordinates of `p` and `q` beyond `|a| |b|` in valuation is
matched by another one. -/
theorem exists_ne_val_mul_le_of_mul_eq_zero (hv : ConvexVal v)
    (hy : (mk (mk p q) (mk r s) : Tower K 5) ≠ 0) (hx : (mk c d : Tower K 5) ≠ 0)
    (h : mk (mk p q) (mk r s) * mk c d = 0) (i : BitVec 3)
    (hi : nrm v 4 (mk p q) * nrm v 4 (mk r s) <
      v ((basis K 3).repr p i) * v ((basis K 3).repr q i)) :
    ∃ j, j ≠ i ∧ v ((basis K 3).repr p i) * v ((basis K 3).repr q i) ≤
      v ((basis K 3).repr p j) * v ((basis K 3).repr q j) := by
  classical
  have h0 := hv _ _ (sq_nonneg _) (terms_le_of_mul_eq_zero hy hx h).2
  simp only [_root_.map_mul, _root_.map_pow, val_dot_self mul_self_nonneg hv, ← mul_pow] at h0
  have h1 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 h0
  by_contra hcon
  have hlt : ∀ j ∈ Finset.univ.erase i, v ((basis K 3).repr p j * (basis K 3).repr q j) <
      v ((basis K 3).repr p i * (basis K 3).repr q i) := fun j hj => by
    rw [_root_.map_mul, _root_.map_mul]
    exact not_le.1 fun hle => hcon ⟨j, Finset.ne_of_mem_erase hj, hle⟩
  have hne : v ((basis K 3).repr p i * (basis K 3).repr q i) ≠ 0 := by
    rw [_root_.map_mul]
    exact (lt_of_le_of_lt zero_le hi).ne'
  have h2 := v.map_sum_lt hne hlt
  rw [dot_eq_sum_repr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    v.map_add_eq_of_lt_left h2, _root_.map_mul] at h1
  exact absurd h1 (not_le.2 hi)

end Valuation

section Corollary

variable {F : Type u} [Field F] [StarRing F] [TrivialStar F] [PartialOrder F]
  [IsOrderedAddMonoid F]

/-- In a vanishing product `mk a b * mk c d = 0` of nonzero sedenions the four halves are
imaginary and pairwise orthogonal, and the halves of each factor have equal nonzero squared norm:
`Tower.pairKer_identities` for the factors of a product. -/
theorem halves_of_mk_mul_mk_eq_zero (hsq : ∀ x : F, 0 ≤ x * x) {a b c d : Tower F 3}
    (hu : (mk a b : Tower F 4) ≠ 0) (hw : (mk c d : Tower F 4) ≠ 0) (h : mk a b * mk c d = 0) :
    (re 3 a = 0 ∧ re 3 b = 0 ∧ re 3 c = 0 ∧ re 3 d = 0) ∧
      (dot 3 a b = 0 ∧ dot 3 a c = 0 ∧ dot 3 a d = 0 ∧ dot 3 b c = 0 ∧ dot 3 b d = 0 ∧
        dot 3 c d = 0) ∧
      (dot 3 a a = dot 3 b b ∧ dot 3 a a ≠ 0) ∧ dot 3 c c = dot 3 d d ∧ dot 3 c c ≠ 0 := by
  obtain ⟨ra, rb, -, nab, na⟩ := criterion_of_mk_mul_mk_eq_zero hsq hu hw h
  obtain ⟨rc, rd, -, ncd, nc⟩ := criterion_of_mk_mul_mk_eq_zero hsq hw hu (mul_eq_zero_rev hsq h)
  have h1 := dot_self_ne_zero hsq hu
  have h2 := dot_self_ne_zero hsq hw
  rw [dot_mk] at h1 h2
  have hc := star_eq_neg_of_re_eq_zero rc
  have hd := star_eq_neg_of_re_eq_zero rd
  obtain ⟨-, -, hcd, hab, hac, hbd, had, hbc⟩ :=
    pairKer_identities (two_ne_zero_of_sq_nonneg hsq) (star_eq_neg_of_re_eq_zero ra)
      (star_eq_neg_of_re_eq_zero rb) hc hd ((mk_mul_mk_eq_zero_iff_pairKer hc hd).1 h) h1 h2
  exact ⟨⟨ra, rb, rc, rd⟩, ⟨hab, hac, had, hbc, hbd, hcd⟩, ⟨nab, na⟩, ncd, nc⟩

end Corollary

end Tower

end CayleyDickson
