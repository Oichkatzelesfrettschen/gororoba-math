/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.Kaplansky
public import GororobaMath.CayleyDickson.NormMultiplicative
public import GororobaMath.CayleyDickson.Quaternion

/-!
# Every pure unit has a partner that makes a zero divisor one level up

Convention: the product of `Tower ℝ k` is `(a, b) (c, d) = (a c - star d b, d a + b star c)`,
`Tower.dot` is the sum of the products of corresponding coordinates and `Tower.re` the coordinate
of `1`. An element is pure when that coordinate vanishes.

Moreno, "The zero divisors of the Cayley-Dickson algebras over the real numbers"
(arXiv:math/0512517), Corollary 4.5, asserts a partner for the units it treats. Its proof uses a
theorem that fails from level 5 on. The statement here is the existence of one partner, for every
pure unit, by another construction.

## Main results

* `Tower.mk_mul_eq_zero_of_isotropic`: for pure orthogonal `α`, `β` of equal norm and pure `w₁`,
  `w₂` with `α w₁ = β w₂` and `α w₂ = -β w₁`, removing the components of `w₁ + i w₂` along
  `α + i β` gives an element that `mk α β` annihilates.
* `Tower.exists_alternative_unit`: from level 2 on, some pure unit `b` orthogonal to two given
  elements satisfies `b (b v) = -v` and `(v b) b = -v` for every `v`.
* `Tower.exists_partner`: for every pure unit `α` of level `j + 3` there are a pure
  unit `β` orthogonal to `α` and pure `c`, `d`, not both zero, such that `mk α β` annihilates
  both `mk c d` and `mk (-d) c`.
* `Tower.exists_partner_zero_divisor`: the pair is a left zero divisor of level `j + 4`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

variable {k : ℕ}

private theorem dot_mul_eq_zero {b x : Tower ℝ k} (hb : re k b = 0) : dot k x (b * x) = 0 := by
  rw [dot_comm, dot_mul_self_right, hb, mul_zero]

private theorem dot_mul_skew {b x y : Tower ℝ k} (hb : re k b = 0) :
    dot k x (b * y) = -dot k y (b * x) := by
  rw [dot_comm, (dot_mul_adjoint k b y x).1, star_eq_neg_of_re_eq_zero hb, neg_mul, dot_neg_right]

/-- Two pure orthogonal elements anticommute. -/
private theorem mul_eq_neg_mul {u v : Tower ℝ k} (hu : re k u = 0) (hv : re k v = 0)
    (h : dot k u v = 0) : u * v = -(v * u) := by
  have e := mul_add_mul_of_star_eq_neg (star_eq_neg_of_re_eq_zero hu)
    (star_eq_neg_of_re_eq_zero hv)
  rw [h, mul_zero, zero_smul] at e
  exact eq_neg_of_add_eq_zero_left e

/-- For pure orthogonal `α`, `β` of equal norm, a complex annihilator `w₁ + i w₂` of `α + i β`
gives an element that `mk α β` annihilates, after its component along `α + i β` is removed. -/
theorem mk_mul_eq_zero_of_isotropic {α β w₁ w₂ : Tower ℝ k} (ha : re k α = 0) (hb : re k β = 0)
    (h1 : re k w₁ = 0) (h2 : re k w₂ = 0) (hn : dot k α α = dot k β β) (hab : dot k α β = 0)
    (e1 : α * w₁ = β * w₂) (e2 : α * w₂ = -(β * w₁)) :
    mk α β * mk (dot k α α • w₁ - dot k α w₁ • α + dot k α w₂ • β)
      (dot k α α • w₂ - dot k α w₁ • β - dot k α w₂ • α) = 0 := by
  have sa := star_eq_neg_of_re_eq_zero ha
  have sb := star_eq_neg_of_re_eq_zero hb
  have s1 := star_eq_neg_of_re_eq_zero h1
  have s2 := star_eq_neg_of_re_eq_zero h2
  have pw : ∀ {u v : Tower ℝ k}, star u = -u → star v = -v →
      u * v + v * u = (-2 * dot k u v) • (1 : Tower ℝ k) :=
    fun hu hv => mul_add_mul_of_star_eq_neg hu hv
  have red : ∀ {u v : Tower ℝ k}, star u = -u → re k (u * v) = -dot k u v := fun {u v} hu => by
    rw [← dot_one_right, (dot_mul_adjoint k u v 1).1, mul_one, hu, dot_neg_right, dot_comm]
  -- The dot products follow from the two complex equations.
  have d1 : dot k α w₁ = dot k β w₂ := by
    have := congrArg (re k) e1
    rw [red sa, red sb] at this
    linarith
  have d2 : dot k α w₂ = -dot k β w₁ := by
    have := congrArg (re k) e2
    rw [← neg_mul, red sa, red (by rw [star_neg, sb]), dot_neg_left] at this
    linarith
  have qa := mul_self_of_star_eq_neg sa
  have qb := mul_self_of_star_eq_neg sb
  have ab : β * α = -(α * β) := by
    rw [mul_eq_neg_mul hb ha (by rw [dot_comm, hab])]
  have w1a : w₁ * α = (-2 * dot k α w₁) • (1 : Tower ℝ k) - α * w₁ :=
    eq_sub_of_add_eq' (pw sa s1)
  have w2a : w₂ * α = (-2 * dot k α w₂) • (1 : Tower ℝ k) - α * w₂ :=
    eq_sub_of_add_eq' (pw sa s2)
  have w2b : w₂ * β = (-2 * dot k β w₂) • (1 : Tower ℝ k) - β * w₂ :=
    eq_sub_of_add_eq' (pw sb s2)
  rw [mk_mul_mk, zero_eq_mk, mk_inj]
  simp only [star_add, star_sub, star_smul', sa, sb, s1, s2, mul_add, mul_sub, sub_mul,
    mul_smul_comm', smul_mul_assoc', neg_mul, mul_neg, w2a, w2b, qa, qb, ab, e1, e2]
  constructor
  · rw [← d1, ← hn]
    module
  · rw [← hn]
    module

/-- From level 2 on, some pure unit orthogonal to two given elements squares to `-1` as a left and
as a right multiplication. -/
theorem exists_alternative_unit : ∀ (j : ℕ) (x y : Tower ℝ (j + 2)), ∃ b : Tower ℝ (j + 2),
    re (j + 2) b = 0 ∧ dot (j + 2) b b = 1 ∧ dot (j + 2) b x = 0 ∧ dot (j + 2) b y = 0 ∧
      (∀ v, b * (b * v) = -v) ∧ ∀ v, v * b * b = -v
  | 0, x, y => by
    let f : Tower ℝ 2 →ₗ[ℝ] Fin 3 → ℝ :=
      { toFun := fun b => ![dot 2 b 1, dot 2 b x, dot 2 b y]
        map_add' := fun b c => by
          ext i
          fin_cases i <;> simp [dot_add_left]
        map_smul' := fun r b => by
          ext i
          fin_cases i <;> simp [dot_smul_left] }
    have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [finrank_eq, Module.finrank_fin_fun]
      norm_num)
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hf : ![dot 2 b 1, dot 2 b x, dot 2 b y] = 0 := hb
    have f0 : dot 2 b 1 = 0 := congrFun hf 0
    have f1 : dot 2 b x = 0 := congrFun hf 1
    have f2 : dot 2 b y = 0 := congrFun hf 2
    have hsq : ∀ t : ℝ, 0 ≤ t * t := mul_self_nonneg
    have hpos : 0 < dot 2 b b :=
      lt_of_le_of_ne (dot_self_nonneg hsq 2 b) (Ne.symm (dot_self_ne_zero hsq hb0))
    set r : ℝ := (Real.sqrt (dot 2 b b))⁻¹ with hr
    have hrr : r * (r * dot 2 b b) = 1 := by
      have hs := Real.mul_self_sqrt hpos.le
      have hs0 : Real.sqrt (dot 2 b b) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      rw [hr]
      field_simp
      rw [sq, hs]
    have hre : re 2 (r • b) = 0 := by rw [re_smul, ← dot_one_right, f0, mul_zero]
    have hnorm : dot 2 (r • b) (r • b) = 1 := by rw [dot_smul_left, dot_smul_right, hrr]
    have hq : (r • b) * (r • b) = -1 := by
      rw [mul_self_of_star_eq_neg (star_eq_neg_of_re_eq_zero hre), hnorm, neg_smul, one_smul]
    refine ⟨r • b, hre, hnorm, by rw [dot_smul_left, f1, mul_zero],
      by rw [dot_smul_left, f2, mul_zero], fun v => ?_, fun v => ?_⟩
    · rw [← mul_assoc_two, hq, neg_mul, one_mul]
    · rw [mul_assoc_two, hq, mul_neg, mul_one]
  | j + 1, ⟨x0, x1⟩, ⟨y0, y1⟩ => by
    obtain ⟨b, hb, hn, hx, hy, hl, hr⟩ := exists_alternative_unit j x0 y0
    have sb := star_eq_neg_of_re_eq_zero hb
    refine ⟨mk b 0, hb, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dot_mk, dot_zero_left, add_zero, hn]
    · change dot (j + 2) b x0 + dot (j + 2) 0 x1 = 0
      rw [dot_zero_left, add_zero, hx]
    · change dot (j + 2) b y0 + dot (j + 2) 0 y1 = 0
      rw [dot_zero_left, add_zero, hy]
    · rintro ⟨c, d⟩
      change mk b 0 * (mk b 0 * mk c d) = -mk c d
      simp only [mk_mul_mk, mul_zero, zero_mul, sub_zero, add_zero, hl, hr, neg_mk]
    · rintro ⟨c, d⟩
      change mk c d * mk b 0 * mk b 0 = -mk c d
      simp only [mk_mul_mk, star_zero, zero_mul, sub_zero, zero_add, sb, mul_neg, neg_mul,
        neg_neg, hr, neg_mk, neg_zero]

/-- The part of the construction in the halves: with `X = x - i y`, the vectors `(X, i X)` and
`(x + b x, y - b y) + i (-(y + b y), x - b x)` multiply to zero. -/
private theorem halves_mul {b x y : Tower ℝ k} (hb : re k b = 0) (hx : re k x = 0)
    (hy : re k y = 0) (bx : dot k b x = 0) (b_y : dot k b y = 0) :
    mk x y * mk (x + b * x) (y - b * y) = mk (-y) x * mk (-(y + b * y)) (x - b * x) ∧
    mk x y * mk (-(y + b * y)) (x - b * x) = -(mk (-y) x * mk (x + b * x) (y - b * y)) := by
  have sb := star_eq_neg_of_re_eq_zero hb
  have sx := star_eq_neg_of_re_eq_zero hx
  have sy := star_eq_neg_of_re_eq_zero hy
  have cx : x * b = -(b * x) := mul_eq_neg_mul hx hb (by rw [dot_comm, bx])
  have cy : y * b = -(b * y) := mul_eq_neg_mul hy hb (by rw [dot_comm, b_y])
  have sbx : star (b * x) = -(b * x) := by rw [star_mul, sb, sx, neg_mul_neg, cx]
  have sby : star (b * y) = -(b * y) := by rw [star_mul, sb, sy, neg_mul_neg, cy]
  have rp : ∀ {u : Tower ℝ k}, star u = -u → dot k b u = 0 → re k (b * u) = 0 := fun {u} _ h => by
    rw [← dot_one_right, (dot_mul_adjoint k b u 1).1, mul_one, sb, dot_neg_right, dot_comm, h,
      neg_zero]
  have a1 : x * (b * x) = -(b * x * x) := mul_eq_neg_mul hx (rp sx bx) (dot_mul_eq_zero hb)
  have a2 : y * (b * y) = -(b * y * y) := mul_eq_neg_mul hy (rp sy b_y) (dot_mul_eq_zero hb)
  have a3 : x * (b * y) + b * y * x + (y * (b * x) + b * x * y) = 0 := by
    rw [mul_add_mul_of_star_eq_neg sx sby, mul_add_mul_of_star_eq_neg sy sbx,
      dot_mul_skew (x := x) (y := y) hb]
    module
  have a4 : b * y * x = -(x * (b * y)) - (y * (b * x) + b * x * y) := by
    rw [← sub_eq_zero, ← a3]
    abel
  simp only [mk_mul_mk, neg_mk, mk_inj, star_add, star_sub, star_neg, sbx, sby, sx, sy, mul_add,
    sub_mul, neg_mul, mul_neg, neg_neg, neg_add_rev, neg_sub, a1, a2, a4]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> abel

/-- The part of the construction in the newest unit `mk 0 1` and in `mk b 0`. -/
private theorem newest_mul {b x y : Tower ℝ k} (hb : re k b = 0) (hx : re k x = 0)
    (hy : re k y = 0) (bx : dot k b x = 0) (b_y : dot k b y = 0) (hl : ∀ v, b * (b * v) = -v) :
    mk 0 1 * mk (x + b * x) (y - b * y) = mk b 0 * mk (-(y + b * y)) (x - b * x) ∧
    mk 0 1 * mk (-(y + b * y)) (x - b * x) = -(mk b 0 * mk (x + b * x) (y - b * y)) := by
  have sb := star_eq_neg_of_re_eq_zero hb
  have sx := star_eq_neg_of_re_eq_zero hx
  have sy := star_eq_neg_of_re_eq_zero hy
  have cx : x * b = -(b * x) := mul_eq_neg_mul hx hb (by rw [dot_comm, bx])
  have cy : y * b = -(b * y) := mul_eq_neg_mul hy hb (by rw [dot_comm, b_y])
  have sbx : star (b * x) = -(b * x) := by rw [star_mul, sb, sx, neg_mul_neg, cx]
  have sby : star (b * y) = -(b * y) := by rw [star_mul, sb, sy, neg_mul_neg, cy]
  have cbx : b * x * b = x := by
    rw [mul_eq_neg_mul (u := b * x) (v := b) (by
      rw [← dot_one_right, (dot_mul_adjoint k b x 1).1, mul_one, sb, dot_neg_right, dot_comm, bx,
        neg_zero]) hb (by rw [dot_mul_self_left, hx, mul_zero]), hl, neg_neg]
  have cby : b * y * b = y := by
    rw [mul_eq_neg_mul (u := b * y) (v := b) (by
      rw [← dot_one_right, (dot_mul_adjoint k b y 1).1, mul_one, sb, dot_neg_right, dot_comm, b_y,
        neg_zero]) hb (by rw [dot_mul_self_left, hy, mul_zero]), hl, neg_neg]
  simp only [mk_mul_mk, neg_mk, mk_inj, star_add, star_sub, star_neg, sbx, sby, sx, sy, mul_add,
    sub_mul, mul_neg, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, cx, cy, cbx, cby, hl]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> abel

/-- The construction for `α = (x, s + y)` and `β = (-y + s b, x)` from a vector `(x', y')`. -/
private theorem partner_core {b x y x' y' : Tower ℝ k} {s : ℝ} (hb : re k b = 0)
    (hbb : dot k b b = 1) (hx : re k x = 0) (hy : re k y = 0) (bx : dot k b x = 0)
    (b_y : dot k b y = 0) (hl : ∀ v, b * (b * v) = -v) (hx' : re k x' = 0) (hy' : re k y' = 0)
    (bx' : dot k b x' = 0) (b_y' : dot k b y' = 0) (h0 : ¬(x' = 0 ∧ y' = 0))
    (e1 : mk x y * mk (x' + b * x') (y' - b * y') =
      mk (-y) x * mk (-(y' + b * y')) (x' - b * x'))
    (e2 : mk x y * mk (-(y' + b * y')) (x' - b * x') =
      -(mk (-y) x * mk (x' + b * x') (y' - b * y')))
    (hn : dot (k + 1) (mk x (y + s • 1)) (mk x (y + s • 1)) = 1) :
    ∃ β c d : Tower ℝ (k + 1), re (k + 1) β = 0 ∧ dot (k + 1) β β = 1 ∧
      dot (k + 1) (mk x (y + s • 1)) β = 0 ∧ re (k + 1) c = 0 ∧ re (k + 1) d = 0 ∧
      ¬(c = 0 ∧ d = 0) ∧ mk (mk x (y + s • 1)) β * mk c d = 0 ∧
      mk (mk x (y + s • 1)) β * mk (-d) c = 0 := by
  have rb : ∀ {u : Tower ℝ k}, dot k b u = 0 → re k (b * u) = 0 := fun {u} h => by
    rw [← dot_one_right, (dot_mul_adjoint k b u 1).1, mul_one, star_eq_neg_of_re_eq_zero hb,
      dot_neg_right, dot_comm, h, neg_zero]
  obtain ⟨n1, n2⟩ := newest_mul hb hx' hy' bx' b_y' hl
  set w₁ : Tower ℝ (k + 1) := mk (x' + b * x') (y' - b * y') with hw₁
  set w₂ : Tower ℝ (k + 1) := mk (-(y' + b * y')) (x' - b * x') with hw₂
  have hα : (mk x (y + s • 1) : Tower ℝ (k + 1)) = mk x y + s • mk 0 1 := by
    rw [smul_mk, add_mk, smul_zero, add_zero]
  have hβ : (mk (-y + s • b) x : Tower ℝ (k + 1)) = mk (-y) x + s • mk b 0 := by
    rw [smul_mk, add_mk, smul_zero, add_zero]
  have f1 : mk x (y + s • 1) * w₁ = mk (-y + s • b) x * w₂ := by
    rw [hα, hβ, add_mul, add_mul, smul_mul_assoc', smul_mul_assoc', e1, n1]
  have f2 : mk x (y + s • 1) * w₂ = -(mk (-y + s • b) x * w₁) := by
    rw [hα, hβ, add_mul, add_mul, smul_mul_assoc', smul_mul_assoc', e2, n2, smul_neg, neg_add]
  have ra : re (k + 1) (mk x (y + s • 1)) = 0 := hx
  have rβ : re (k + 1) (mk (-y + s • b) x) = 0 := by
    change re k (-y + s • b) = 0
    rw [← dot_one_right, dot_add_left, dot_neg_left, dot_smul_left, dot_one_right, dot_one_right,
      hy, hb]
    ring
  have r1 : re (k + 1) w₁ = 0 := by
    change re k (x' + b * x') = 0
    rw [re_add, hx', rb bx', add_zero]
  have r2 : re (k + 1) w₂ = 0 := by
    change re k (-(y' + b * y')) = 0
    rw [← dot_one_right, dot_neg_left, dot_one_right, re_add, hy', rb b_y', add_zero, neg_zero]
  have xb : dot k x b = 0 := by rw [dot_comm, bx]
  have yb : dot k y b = 0 := by rw [dot_comm, b_y]
  have hββ : dot (k + 1) (mk (-y + s • b) x) (mk (-y + s • b) x) = 1 := by
    rw [← hn, dot_mk, dot_mk]
    simp only [dot_add_left, dot_add_right, dot_neg_left, dot_neg_right, dot_smul_left,
      dot_smul_right, dot_one_right, dot_one_left, re_add, re_smul, re_one, hbb, hy, b_y, yb]
    ring
  have hαβ : dot (k + 1) (mk x (y + s • 1)) (mk (-y + s • b) x) = 0 := by
    rw [dot_mk]
    simp only [dot_add_left, dot_add_right, dot_neg_right, dot_smul_left, dot_smul_right,
      dot_one_left, hx, xb, dot_comm k y x]
    ring
  have z1 := mk_mul_eq_zero_of_isotropic ra rβ r1 r2 (hn.trans hββ.symm) hαβ f1 f2
  have z2 := mk_mul_eq_zero_of_isotropic (w₁ := -w₂) (w₂ := w₁) ra rβ
    (by rw [← dot_one_right, dot_neg_left, dot_one_right, r2, neg_zero]) r1
    (hn.trans hββ.symm) hαβ (by rw [mul_neg, f2, neg_neg]) (by rw [mul_neg, neg_neg, f1])
  set p := dot (k + 1) (mk x (y + s • 1)) w₁ with hp
  set q := dot (k + 1) (mk x (y + s • 1)) w₂ with hq
  rw [hn, one_smul, one_smul] at z1
  rw [hn, one_smul, one_smul, dot_neg_right, ← hq] at z2
  have pure2 : ∀ {u v w : Tower ℝ (k + 1)} (r t : ℝ), re (k + 1) u = 0 → re (k + 1) v = 0 →
      re (k + 1) w = 0 → re (k + 1) (u - r • v - t • w) = 0 := fun r t hu hv hw => by
    rw [re_sub, re_sub, re_smul, re_smul, hu, hv, hw]
    ring
  refine ⟨mk (-y + s • b) x, w₁ - p • mk x (y + s • 1) + q • mk (-y + s • b) x,
    w₂ - p • mk (-y + s • b) x - q • mk x (y + s • 1), rβ, hββ, hαβ, ?_,
    pure2 p q r2 rβ ra, ?_, z1, ?_⟩
  · have := pure2 p (-q) r1 ra rβ
    rwa [neg_smul, sub_neg_eq_add] at this
  · rintro ⟨hc, hd⟩
    rw [hw₁, smul_mk, smul_mk, sub_mk, add_mk, zero_eq_mk, mk_inj] at hc
    rw [hw₂, smul_mk, smul_mk, sub_mk, sub_mk, zero_eq_mk, mk_inj] at hd
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨d1, d2⟩ := hd
    have ps : p * s = 0 := by
      have := congrArg (re k) c2
      rw [re_add, re_sub, re_sub, re_smul, re_smul, re_add, re_smul, re_one, hy', rb b_y', hy, hx,
        re_zero] at this
      linarith
    have qs : q * s = 0 := by
      have := congrArg (re k) d2
      rw [re_sub, re_sub, re_sub, re_smul, re_smul, re_add, re_smul, re_one, hx', rb bx', hy, hx,
        re_zero] at this
      linarith
    have t1 : (2 : ℝ) • (b * x') = 0 := by
      calc (2 : ℝ) • (b * x') = (x' + b * x' - p • x + q • (-y + s • b)) -
            (x' - b * x' - p • x - q • (y + s • 1)) - (q * s) • b - (q * s) • 1 := by module
        _ = 0 := by rw [c1, d2, qs, zero_smul, zero_smul]; simp
    have t2 : (2 : ℝ) • (b * y') = 0 := by
      calc (2 : ℝ) • (b * y') = -(y' - b * y' - p • (y + s • 1) + q • x) -
            (-(y' + b * y') - p • (-y + s • b) - q • x) - (p * s) • b - (p * s) • 1 := by module
        _ = 0 := by rw [c2, d1, ps, zero_smul, zero_smul]; simp
    have g1 : b * x' = 0 := eq_zero_of_smul_eq_zero two_ne_zero t1
    have g2 : b * y' = 0 := eq_zero_of_smul_eq_zero two_ne_zero t2
    refine h0 ⟨?_, ?_⟩
    · rw [← neg_neg x', ← hl x', g1, mul_zero, neg_zero]
    · rw [← neg_neg y', ← hl y', g2, mul_zero, neg_zero]
  · rw [← z2]
    congr 2 <;> module

/-- Every pure unit `α` of level `j + 3` has an orthogonal pure unit `β` such that `mk α β`
annihilates `mk c d` and `mk (-d) c` for some pure `c`, `d` that are not both zero. The two
annihilated vectors are orthogonal and of equal norm. -/
theorem exists_partner (j : ℕ) {α : Tower ℝ (j + 3)} (ha : re (j + 3) α = 0)
    (hn : dot (j + 3) α α = 1) :
    ∃ β c d : Tower ℝ (j + 3), re (j + 3) β = 0 ∧ dot (j + 3) β β = 1 ∧ dot (j + 3) α β = 0 ∧
      re (j + 3) c = 0 ∧ re (j + 3) d = 0 ∧ ¬(c = 0 ∧ d = 0) ∧
      mk α β * mk c d = 0 ∧ mk α β * mk (-d) c = 0 := by
  obtain ⟨x, t⟩ := α
  change re (j + 2) x = 0 at ha
  obtain ⟨s, y, hy, rfl⟩ : ∃ (s : ℝ) (y : Tower ℝ (j + 2)), re (j + 2) y = 0 ∧ t = y + s • 1 :=
    ⟨re (j + 2) t, t - re (j + 2) t • 1, by rw [re_sub, re_smul, re_one, mul_one, sub_self],
      (sub_add_cancel _ _).symm⟩
  obtain ⟨b, hb, hbb, bx, b_y, hl, -⟩ := exists_alternative_unit j x y
  by_cases h0 : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨r, hr, hrr, rb, -, -, -⟩ := exists_alternative_unit j b 0
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [dot_zero_left] at hrr
      exact zero_ne_one hrr
    refine partner_core (x' := r) (y' := 0) hb hbb ha hy bx b_y hl hr hy
      (by rw [dot_comm, rb]) b_y (fun h => hr0 h.1) ?_ ?_ hn
    · rw [neg_zero, ← zero_eq_mk, zero_mul, zero_mul]
    · rw [neg_zero, ← zero_eq_mk, zero_mul, zero_mul, neg_zero]
  · obtain ⟨e1, e2⟩ := halves_mul hb ha hy bx b_y
    exact partner_core hb hbb ha hy bx b_y hl ha hy bx b_y h0 e1 e2 hn

/-- Every pure unit of level `j + 3` has an orthogonal pure unit with which it forms a left zero
divisor of level `j + 4`. -/
theorem exists_partner_zero_divisor (j : ℕ) {α : Tower ℝ (j + 3)} (ha : re (j + 3) α = 0)
    (hn : dot (j + 3) α α = 1) :
    ∃ β : Tower ℝ (j + 3), re (j + 3) β = 0 ∧ dot (j + 3) β β = 1 ∧ dot (j + 3) α β = 0 ∧
      ∃ v : Tower ℝ (j + 4), v ≠ 0 ∧ mk α β * v = 0 := by
  obtain ⟨β, c, d, h1, h2, h3, -, -, h0, h4, -⟩ := exists_partner j ha hn
  refine ⟨β, h1, h2, h3, mk c d, fun h => h0 ?_, h4⟩
  rwa [zero_eq_mk, mk_inj] at h

end Tower

end CayleyDickson
