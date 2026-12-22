/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.AlternativeIdentities
public import GororobaMath.CayleyDickson.Hurwitz
public import GororobaMath.CayleyDickson.ImaginarySquare
public import GororobaMath.CayleyDickson.Kaplansky

/-!
# The largest linear space of norm-multiplicative elements has dimension `n + 5`

Convention: the product of `Tower R k` is the Cayley-Dickson product
`(a, b) (c, d) = (a c - star d b, d a + b star c)`, `dot k` is the trace form and `re k` the
coordinate of `1`. An element is pure when `re k a = 0`, equivalently `star a = -a`.

`Tower.NormMul a` says that left multiplication by `a` scales the trace form by `dot a a`. It is
the same as `star a * (a * x) = dot a a • x` for every `x` (`Tower.normMul_iff`), the left
alternative law `(a a) x = a (a x)` of the single element `a`.

The bound follows Moreno, *Alternative elements in the Cayley-Dickson algebras*
(arXiv:math/0404395). Two pure elements `p`, `q` of level at least 3 with `(p x) q = p (x q)` for
every `x` are linearly dependent. His Theorem 2.3 states this from level 4 on and uses that no
nonzero element annihilates the orthogonal complement of a quaternion subalgebra (Lemma 2.1, also
from level 4 on); here the nullity bound `Tower.finrank_ker_mulLeft_add_le` of Biss, Dugger and
Isaksen supplies that step at every level from 3 on. A pure norm-multiplicative `(p, q)` of level
`n + 1` therefore has the form `(r u, t u + s 1)` with `u` pure and norm-multiplicative
(Theorem 3.3). A linear space of pairs `(r u, t u)` has a common column `(r, t)` or a common row
`u`, so each doubling adds at most one dimension.

## Main results

* `Tower.normMul_iff`: norm-multiplicative elements are the left alternative elements.
* `Tower.dependent_of_commuting`: the vanishing of `(p x) q - p (x q)` forces dependence.
* `Tower.finrank_le_of_forall_normMul`: a linear space of norm-multiplicative elements of
  `Tower ℝ n`, `n ≥ 3`, has dimension at most `n + 5`.
* `Tower.isGreatest_finrank_normMul`: the bound is attained at every `n ≥ 3`.
* `Tower.hurwitzRadon_eq_add_five_iff`: for `n ≥ 3`, `n + 5` equals the Hurwitz-Radon number of
  `2 ^ n` exactly at `n = 3, 4, 5`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Module

/-- Left multiplication by `a` scales the trace form by `dot a a`. -/
def NormMul {k : ℕ} (a : Tower ℝ k) : Prop :=
  ∀ x, dot k (a * x) (a * x) = dot k a a * dot k x x

section Elements

variable {k : ℕ}

private theorem sq_nonneg' (x : ℝ) : 0 ≤ x * x := mul_self_nonneg x

/-- Norm-multiplicative elements are the left alternative ones. -/
theorem normMul_iff (a : Tower ℝ k) :
    NormMul a ↔ ∀ x, star a * (a * x) = dot k a a • x := by
  constructor
  · intro h x
    have polar : ∀ y, dot k (star a * (a * x) - dot k a a • x) y = 0 := by
      intro y
      have hs := h (x + y)
      rw [mul_add, dot_add_left, dot_add_right, dot_add_right, dot_add_left, dot_add_right,
        dot_add_right, h x, h y, dot_comm k (a * y) (a * x), dot_comm k y x] at hs
      have adj := (dot_mul_adjoint k (star a) (a * x) y).1
      rw [star_star] at adj
      rw [dot_sub_left, dot_smul_left, adj]
      linarith
    exact sub_eq_zero.1 (eq_zero_of_dot_self_eq_zero sq_nonneg' (polar _))
  · intro h x
    rw [(dot_mul_adjoint k a x _).1, h x, dot_smul_right]

private theorem star_eq_neg {a : Tower ℝ k} (ha : re k a = 0) : star a = -a :=
  star_eq_neg_of_re_eq_zero ha

/-- For a pure element the law reads `a (a x) = -dot a a • x`. -/
theorem normMul_iff_of_pure {a : Tower ℝ k} (ha : re k a = 0) :
    NormMul a ↔ ∀ x, a * (a * x) = -(dot k a a • x) := by
  rw [normMul_iff, star_eq_neg ha]
  exact forall_congr' fun x => by rw [neg_mul, neg_eq_iff_eq_neg]

private theorem mul_self_of_pure {a : Tower ℝ k} (ha : re k a = 0) :
    a * a = -(dot k a a • (1 : Tower ℝ k)) := by
  rw [mul_self_of_star_eq_neg (star_eq_neg ha), neg_smul]

/-- Orthogonal pure elements anticommute. -/
theorem mul_eq_neg_mul {a b : Tower ℝ k} (ha : re k a = 0) (hb : re k b = 0)
    (hab : dot k a b = 0) : a * b = -(b * a) := by
  have h := mul_self_of_pure (a := a + b) (by rw [re_add, ha, hb, add_zero])
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm k b a, hab, zero_add, add_zero,
    add_smul, mul_add, add_mul, add_mul, mul_self_of_pure ha, mul_self_of_pure hb] at h
  have h' : a * b + b * a = 0 := by
    have e : a * b + b * a = (-(dot k a a • (1 : Tower ℝ k)) + b * a +
        (a * b + -(dot k b b • 1))) + (dot k a a • 1 + dot k b b • 1) := by abel
    rw [e, h]
    abel
  exact eq_neg_of_add_eq_zero_left h'

private theorem re_smul_one (s : ℝ) : re k (s • (1 : Tower ℝ k)) = s := by
  rw [re_smul, re_one, mul_one]

private theorem dot_mul_left_pure {a : Tower ℝ k} (ha : re k a = 0) (x y : Tower ℝ k) :
    dot k (a * x) y = -dot k x (a * y) :=
  dot_mul_left_of_star_eq_neg (star_eq_neg ha) x y

private theorem dot_mul_self_pure {a : Tower ℝ k} (ha : re k a = 0) (x : Tower ℝ k) :
    dot k (a * x) x = 0 := by
  have h := dot_mul_left_pure ha x x
  rw [dot_comm k x] at h
  linarith

end Elements

section Turn

variable {k : ℕ}

/-- The adjoined unit `(0, 1)`. -/
def adj (k : ℕ) : Tower ℝ (k + 1) := mk 0 1

/-- Right multiplication by the adjoined unit, `(c, d) ↦ (-d, c)`. -/
def turn (x : Tower ℝ (k + 1)) : Tower ℝ (k + 1) := x * adj k

theorem turn_mk (c d : Tower ℝ k) : turn (mk c d) = mk (-d) c := by
  rw [turn, adj, mk_mul_mk, star_one, star_zero, mul_zero, one_mul, one_mul, mul_zero, add_zero,
    zero_sub]

theorem turn_turn (x : Tower ℝ (k + 1)) : turn (turn x) = -x := by
  obtain ⟨c, d⟩ := x
  change turn (turn (mk c d)) = -mk c d
  rw [turn_mk, turn_mk, neg_mk]

theorem turn_neg (x : Tower ℝ (k + 1)) : turn (-x) = -turn x := neg_mul _ _

theorem dot_turn_turn (x y : Tower ℝ (k + 1)) :
    dot (k + 1) (turn x) (turn y) = dot (k + 1) x y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  change dot (k + 1) (turn (mk a b)) (turn (mk c d)) = dot (k + 1) (mk a b) (mk c d)
  rw [turn_mk, turn_mk, dot_mk, dot_mk, dot_neg_left, dot_neg_right, neg_neg, add_comm]

theorem dot_turn_self (x : Tower ℝ (k + 1)) : dot (k + 1) (turn x) x = 0 := by
  obtain ⟨a, b⟩ := x
  change dot (k + 1) (turn (mk a b)) (mk a b) = 0
  rw [turn_mk, dot_mk, dot_neg_left, dot_comm k b a, neg_add_cancel]

theorem dot_turn_left (x y : Tower ℝ (k + 1)) :
    dot (k + 1) (turn x) y = -dot (k + 1) x (turn y) := by
  have h := dot_turn_turn x (turn y)
  rw [turn_turn, dot_neg_right] at h
  linarith

/-- Both halves are pure: orthogonal to `1` and to the adjoined unit. -/
def PureHalves (x : Tower ℝ (k + 1)) : Prop :=
  re (k + 1) x = 0 ∧ re (k + 1) (turn x) = 0

theorem pureHalves_mk {c d : Tower ℝ k} : PureHalves (mk c d) ↔ re k c = 0 ∧ re k d = 0 := by
  rw [PureHalves, turn_mk, re_mk, re_mk]
  refine and_congr_right fun _ => ?_
  rw [← dot_one_right, dot_neg_left, dot_one_right, neg_eq_zero]

theorem PureHalves.turn {x : Tower ℝ (k + 1)} (h : PureHalves x) : PureHalves (turn x) := by
  refine ⟨h.2, ?_⟩
  rw [turn_turn, ← dot_one_right, dot_neg_left, dot_one_right, h.1, neg_zero]

theorem turn_one : turn (1 : Tower ℝ (k + 1)) = adj k := one_mul _

theorem re_turn (x : Tower ℝ (k + 1)) : re (k + 1) (turn x) = -dot (k + 1) x (adj k) := by
  rw [← dot_one_right, dot_turn_left, turn_one]

/-- Lemma 1.1 of Moreno: `(turn a) x = -turn (a x)` for doubly pure `x`. -/
theorem turn_mul (a : Tower ℝ (k + 1)) {x : Tower ℝ (k + 1)} (hx : PureHalves x) :
    turn a * x = -turn (a * x) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c, d⟩ := x
  change PureHalves (mk c d) at hx
  change turn (mk a1 a2) * mk c d = -turn (mk a1 a2 * mk c d)
  obtain ⟨hc, hd⟩ := pureHalves_mk.1 hx
  rw [turn_mk, mk_mul_mk, mk_mul_mk, turn_mk, neg_mk, mk_inj, star_eq_neg hc, star_eq_neg hd]
  constructor
  · simp only [neg_mul, mul_neg]; abel
  · simp only [neg_mul, mul_neg]; abel

/-- For orthogonal doubly pure elements with `turn a` also orthogonal to `x`. -/
theorem mul_turn {a x : Tower ℝ (k + 1)} (ha : PureHalves a) (hx : PureHalves x)
    (h1 : dot (k + 1) a x = 0) (h2 : dot (k + 1) a (turn x) = 0) :
    a * turn x = -turn (a * x) := by
  rw [mul_eq_neg_mul ha.1 hx.turn.1 h2, turn_mul x ha, neg_neg, mul_eq_neg_mul ha.1 hx.1 h1,
    turn_neg, neg_neg]

theorem adj_mul {x : Tower ℝ (k + 1)} (hx : PureHalves x) : adj k * x = -turn x := by
  rw [← turn_one, turn_mul 1 hx, one_mul]

theorem mul_adj (x : Tower ℝ (k + 1)) : x * adj k = turn x := rfl

theorem adj_mul_adj : adj k * adj k = -(1 : Tower ℝ (k + 1)) := by
  rw [mul_adj, ← turn_one, turn_turn]

theorem turn_adj : turn (adj k) = -(1 : Tower ℝ (k + 1)) := adj_mul_adj

theorem re_adj : re (k + 1) (adj k) = 0 := by
  rw [adj, re_mk, ← dot_one_right, dot_zero_left]

/-- A doubly pure `a` satisfies `a (turn a) = -dot a a • (0, 1)`. -/
theorem mul_turn_self {a : Tower ℝ (k + 1)} (ha : PureHalves a) :
    a * turn a = -(dot (k + 1) a a • adj k) := by
  have h : dot (k + 1) a (turn a) = 0 := by rw [dot_comm, dot_turn_self]
  rw [mul_eq_neg_mul ha.1 ha.turn.1 h, turn_mul a ha, neg_neg, mul_self_of_pure ha.1, turn_neg,
    turn, smul_mul_assoc', one_mul]

end Turn

section Dependence

variable {k : ℕ}

/-- The trace form against a fixed vector, as a linear functional. -/
def dotWith {k : ℕ} (y : Tower ℝ k) : Tower ℝ k →ₗ[ℝ] ℝ where
  toFun x := dot k y x
  map_add' := dot_add_right k y
  map_smul' r x := by rw [dot_smul_right, RingHom.id_apply, smul_eq_mul]

theorem dotWith_apply {k : ℕ} (y x : Tower ℝ k) : dotWith y x = dot k y x := rfl

theorem dotWith_one {k : ℕ} (x : Tower ℝ k) : dotWith 1 x = re k x := by
  rw [dotWith_apply, dot_comm, dot_one_right]

/-- From level 3 on, some `x` orthogonal to `1`, `(0, 1)`, `a` and `turn a` has `a x ≠ 0`. -/
theorem exists_test (hk : 2 ≤ k) {a : Tower ℝ (k + 1)} (h0 : a ≠ 0) :
    ∃ x, PureHalves x ∧ dot (k + 1) a x = 0 ∧ dot (k + 1) a (turn x) = 0 ∧ a * x ≠ 0 := by
  by_contra hno
  push Not at hno
  let F : Tower ℝ (k + 1) →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ :=
    (dotWith 1).prod ((dotWith (adj k)).prod ((dotWith a).prod (dotWith (turn a))))
  have hle : LinearMap.ker F ≤ LinearMap.ker (mulLeft ℝ (k + 1) a) := by
    intro x hx
    have hF : (dotWith 1 x, dotWith (adj k) x, dotWith a x, dotWith (turn a) x) =
      ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) := hx
    simp only [Prod.mk.injEq] at hF
    obtain ⟨h1, h2, h3, h4⟩ := hF
    rw [LinearMap.mem_ker, mulLeft_apply]
    refine hno x ⟨by rw [← dotWith_one, h1], ?_⟩ h3 ?_
    · rw [re_turn, dot_comm, ← dotWith_apply, h2, neg_zero]
    · rw [dotWith_apply, dot_turn_left] at h4
      exact neg_eq_zero.1 h4
  have hker := Submodule.finrank_mono hle
  have hrank := LinearMap.finrank_range_add_finrank_ker F
  have hrange := Submodule.finrank_le (LinearMap.range F)
  have hfour : finrank ℝ (ℝ × ℝ × ℝ × ℝ) = 4 := by simp
  have hbound := finrank_ker_mulLeft_add_le (by omega : 2 ≤ k + 1) a h0
  rw [finrank_eq] at hrank
  omega

theorem eq_re_smul_one {z : Tower ℝ k} (h : star z = z) : z = re k z • (1 : Tower ℝ k) := by
  have hs := star_add_self k z
  rw [h, mul_smul, two_smul, ← two_smul ℝ z, ← two_smul ℝ (re k z • (1 : Tower ℝ k))] at hs
  exact smul_right_injective _ (two_ne_zero' ℝ) hs

/-- The associator `(a, (0, 1), b)` of doubly pure elements vanishes only when `a b` lies in
the plane of `1` and `(0, 1)` (Proposition 1.4 of Moreno). -/
theorem mul_eq_of_turn_mul {a b : Tower ℝ (k + 1)} (ha : PureHalves a) (hb : PureHalves b)
    (h : turn (a * b) = a * turn b) :
    ∃ r s : ℝ, a * b = r • (1 : Tower ℝ (k + 1)) + s • adj k := by
  have hstar : star (turn (a * b)) = -turn (star (a * b)) := by
    rw [h, star_mul, star_mul, star_eq_neg hb.turn.1, star_eq_neg ha.1, star_eq_neg hb.1, neg_mul,
      mul_neg, neg_neg, neg_mul, mul_neg, neg_neg, turn_mul b ha]
  generalize a * b = z at hstar ⊢
  obtain ⟨z1, z2⟩ := z
  change star (turn (mk z1 z2)) = -turn (star (mk z1 z2)) at hstar
  rw [turn_mk, star_mk, star_mk, turn_mk, neg_mk, mk_inj, star_neg, neg_neg, neg_inj,
    neg_inj] at hstar
  refine ⟨re k z1, re k z2, ?_⟩
  change mk z1 z2 = _
  rw [one_eq_mk, adj, smul_mk, smul_mk, smul_zero, smul_zero, add_mk, add_zero, zero_add, mk_inj]
  exact ⟨eq_re_smul_one hstar.2.symm, eq_re_smul_one hstar.1⟩

theorem turn_add (x y : Tower ℝ (k + 1)) : turn (x + y) = turn x + turn y := add_mul _ _ _

theorem turn_smul (r : ℝ) (x : Tower ℝ (k + 1)) : turn (r • x) = r • turn x :=
  smul_mul_assoc' r x _

/-- Two pure elements `a + σ (0, 1)` and `b + τ (0, 1)` whose left and right multiplications
commute, with `a ≠ 0`: the second is a multiple of the first. -/
theorem dependent_aux (hk : 2 ≤ k) {a b : Tower ℝ (k + 1)} (ha : PureHalves a)
    (hb : PureHalves b) (h0 : a ≠ 0) (σ τ : ℝ)
    (h : ∀ x, (a + σ • adj k) * x * (b + τ • adj k) = (a + σ • adj k) * (x * (b + τ • adj k))) :
    ∃ u : ℝ, b + τ • adj k = u • (a + σ • adj k) := by
  have hN : dot (k + 1) a a ≠ 0 := dot_self_ne_zero sq_nonneg' h0
  -- the unit `(0, 1)` puts `a b` in the plane of `1` and `(0, 1)`
  have e1 : turn (a * b) = a * turn b := by
    have hx := h (adj k)
    simp only [add_mul, mul_add, smul_mul_assoc', mul_smul_comm', turn_adj, adj_mul hb, mul_neg,
      neg_mul, one_mul, mul_one, mul_adj, turn_mul a hb, turn_turn, adj_mul hb.turn,
      smul_neg] at hx
    have : turn (a * b) - a * turn b = 0 := by linear_combination (norm := module) -hx
    exact sub_eq_zero.1 this
  obtain ⟨r, s, hz⟩ := mul_eq_of_turn_mul ha hb e1
  -- the element `a` puts `b` in the plane of `a` and `turn a`
  have e2 : -(dot (k + 1) a a • b) = r • a + s • turn a := by
    have hx := h a
    have hzt : adj k * (a * b) = turn (a * b) := by
      rw [hz, mul_add, mul_smul_comm', mul_smul_comm', mul_one, adj_mul_adj, turn_add, turn_smul,
        turn_smul, turn_one, turn, adj_mul_adj]
    have hza : a * (a * b) = r • a + s • turn a := by
      rw [hz, mul_add, mul_smul_comm', mul_smul_comm', mul_one, mul_adj]
    simp only [add_mul, mul_add, smul_mul_assoc', mul_smul_comm', mul_self_of_pure ha.1, neg_mul,
      one_mul, adj_mul ha, mul_adj, turn_mul a hb, turn_turn, mul_turn_self ha, adj_mul ha.turn,
      hzt, hza, smul_neg] at hx
    linear_combination (norm := module) hx
  obtain ⟨u, v, hbuv⟩ : ∃ u v : ℝ, b = u • a + v • turn a := by
    refine ⟨-(r / dot (k + 1) a a), -(s / dot (k + 1) a a), ?_⟩
    have hb' : b = -(dot (k + 1) a a)⁻¹ • -(dot (k + 1) a a • b) := by
      rw [neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [hb', e2]
    module
  -- a test vector separates the three remaining coefficients
  obtain ⟨x, hx, hax, hatx, hy0⟩ := exists_test hk h0
  set y := a * x with hy
  have htax : dot (k + 1) (turn a) x = 0 := by rw [dot_turn_left, hatx, neg_zero]
  have hy1 : re (k + 1) y = 0 := by
    rw [← dot_one_right, hy, dot_mul_left_pure ha.1, mul_one, dot_comm, hax, neg_zero]
  have hy2 : re (k + 1) (turn y) = 0 := by
    rw [re_turn, hy, dot_mul_left_pure ha.1, mul_adj, dot_comm, htax, neg_zero, neg_zero]
  have hyd : PureHalves y := ⟨hy1, hy2⟩
  have hay : dot (k + 1) a y = 0 := by
    rw [dot_comm, hy, dot_mul_left_pure ha.1, mul_self_of_pure ha.1, dot_neg_right, dot_smul_right,
      dot_one_right, hx.1, mul_zero, neg_zero, neg_zero]
  have htay : dot (k + 1) (turn a) y = 0 := by
    have hxadj : dot (k + 1) x (adj k) = 0 := by
      have := hx.2
      rwa [re_turn, neg_eq_zero] at this
    rw [dot_comm, hy, dot_mul_left_pure ha.1, mul_turn_self ha, dot_neg_right, dot_smul_right,
      hxadj, mul_zero, neg_zero, neg_zero]
  have haty : dot (k + 1) a (turn y) = 0 := by
    have := dot_turn_left a y
    rw [htay] at this
    linarith
  have m1 : x * a = -y := by
    rw [mul_eq_neg_mul hx.1 ha.1 (by rw [dot_comm, hax])]
  have m2 : x * turn a = turn y := by
    rw [mul_eq_neg_mul hx.1 ha.turn.1 (by rw [dot_comm, htax]), turn_mul a hx, neg_neg]
  have m3 : turn x * a = turn y := by rw [turn_mul x ha, m1, turn_neg, neg_neg]
  have m4 : turn x * turn a = y := by rw [turn_mul x ha.turn, m2, turn_turn, neg_neg]
  have m5 : y * a = -(a * y) := mul_eq_neg_mul hy1 ha.1 (by rw [dot_comm, hay])
  have m6 : y * turn a = turn (a * y) := by
    rw [mul_eq_neg_mul hy1 ha.turn.1 (by rw [dot_comm, htay]), turn_mul a hyd, neg_neg]
  have m7 : a * turn x = -turn y := mul_turn ha hx hax hatx
  have m8 : a * turn y = -turn (a * y) := mul_turn ha hyd hay haty
  have key : v • turn (a * y) + (τ - σ * u) • turn y - (σ * v) • y = 0 := by
    have hxx := h x
    rw [hbuv] at hxx
    simp only [add_mul, mul_add, smul_mul_assoc', mul_smul_comm', adj_mul hx, neg_mul, mul_neg,
      ← hy, m1, m2, m3, m4, m5, m6, m7, m8, mul_adj, turn_turn, adj_mul hyd, adj_mul hyd.turn,
      adj_mul hx.turn, smul_neg, neg_neg] at hxx
    have two : (2 : ℝ) • (v • turn (a * y) + (τ - σ * u) • turn y - (σ * v) • y) = 0 := by
      linear_combination (norm := module) hxx
    exact (smul_eq_zero.1 two).resolve_left two_ne_zero
  have hyy : dot (k + 1) y y ≠ 0 := dot_self_ne_zero sq_nonneg' hy0
  have hτ : τ - σ * u = 0 := by
    have hd := congrArg (fun z => dot (k + 1) z (turn y)) key
    simp only [dot_sub_left, dot_add_left, dot_smul_left, dot_turn_turn, dot_mul_self_pure ha.1,
      dot_zero_left] at hd
    rw [dot_comm _ y (turn y), dot_turn_self, mul_zero, mul_zero, zero_add, sub_zero] at hd
    exact (mul_eq_zero.1 hd).resolve_right hyy
  have hv : v = 0 := by
    have hD : dot (k + 1) y (turn x) = 0 := by
      have h1 : dot (k + 1) y (turn x) = dot (k + 1) x (turn y) := by
        rw [hy, dot_mul_left_pure ha.1, ← hy, m7, dot_neg_right, neg_neg]
      have h2 := dot_turn_left x y
      rw [dot_comm _ (turn x) y] at h2
      linarith
    have hd := congrArg (fun z => dot (k + 1) z (turn x)) key
    simp only [hτ, zero_smul, add_zero, dot_sub_left, dot_smul_left, dot_turn_turn, hD, mul_zero,
      sub_zero, dot_zero_left, dot_mul_left_pure ha.1 y x, ← hy, mul_neg, neg_eq_zero] at hd
    exact (mul_eq_zero.1 hd).resolve_right hyy
  refine ⟨u, ?_⟩
  rw [hbuv, hv, sub_eq_zero.1 hτ]
  module

/-- A pure element is a doubly pure one plus a multiple of the adjoined unit. -/
theorem exists_pureHalves_add {p : Tower ℝ (k + 1)} (hp : re (k + 1) p = 0) :
    ∃ a : Tower ℝ (k + 1), ∃ σ : ℝ, PureHalves a ∧ p = a + σ • adj k := by
  obtain ⟨p1, p2⟩ := p
  refine ⟨mk p1 (p2 - re k p2 • 1), re k p2, pureHalves_mk.2 ⟨hp, ?_⟩, ?_⟩
  · rw [re_sub, ← dot_one_right k (re k p2 • (1 : Tower ℝ k)), dot_smul_left, dot_one_right,
      re_one, mul_one, sub_self]
  · change mk p1 p2 = _
    rw [adj, smul_mk, add_mk, smul_zero, add_zero, sub_add_cancel]

/-- Pure elements `p`, `q` of level at least 3 with `(p x) q = p (x q)` for every `x` are
linearly dependent (Moreno, Theorem 2.3, stated there from level 4 on). -/
theorem dependent_of_commuting {n : ℕ} (hn : 3 ≤ n) {p q : Tower ℝ n} (hp : re n p = 0)
    (hq : re n q = 0) (h : ∀ x, p * x * q = p * (x * q)) :
    (∃ c : ℝ, q = c • p) ∨ ∃ c : ℝ, p = c • q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, σ, ha, rfl⟩ := exists_pureHalves_add hp
  obtain ⟨b, τ, hb, rfl⟩ := exists_pureHalves_add hq
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · subst ha0 hb0
      by_cases hσ : σ = 0
      · exact Or.inr ⟨0, by rw [hσ, zero_smul, zero_smul, add_zero]⟩
      · refine Or.inl ⟨τ / σ, ?_⟩
        rw [zero_add, zero_add, smul_smul, div_mul_cancel₀ _ hσ]
    · refine Or.inr (dependent_aux (by omega) hb ha hb0 τ σ fun x => ?_)
      have hs := congrArg star (h (star x))
      rw [star_mul, star_mul, star_mul, star_mul, star_star, star_eq_neg hp, star_eq_neg hq] at hs
      simpa only [neg_mul, mul_neg, neg_neg] using hs.symm
  · exact Or.inl (dependent_aux (by omega) ha hb ha0 σ τ h)

end Dependence

section Recursion

variable {k : ℕ}

theorem NormMul.smul {a : Tower ℝ k} (h : NormMul a) (r : ℝ) : NormMul (r • a) := by
  intro x
  rw [smul_mul_assoc', dot_smul_left, dot_smul_right, h x, dot_smul_left, dot_smul_right]
  ring

/-- A pure norm-multiplicative element of level `n + 1`, `n ≥ 3`, is `(r u, t u + s 1)` with `u`
pure and norm-multiplicative (Moreno, Theorem 3.3, with the `1` coordinate of the second half). -/
theorem NormMul.exists_eq {n : ℕ} (hn : 3 ≤ n) {p q : Tower ℝ n} (hp : re n p = 0)
    (h : NormMul (mk p q)) :
    ∃ u : Tower ℝ n, ∃ r t s : ℝ,
      re n u = 0 ∧ NormMul u ∧ p = r • u ∧ q = t • u + s • (1 : Tower ℝ n) := by
  rw [normMul_iff_of_pure (by rw [re_mk, hp])] at h
  obtain ⟨q', s, hq', rfl⟩ : ∃ q' : Tower ℝ n, ∃ s : ℝ, re n q' = 0 ∧ q = q' + s • 1 := by
    refine ⟨q - re n q • 1, re n q, ?_, by rw [sub_add_cancel]⟩
    rw [re_sub, ← dot_one_right n (re n q • (1 : Tower ℝ n)), dot_smul_left, dot_one_right,
      re_one, mul_one, sub_self]
  have hdot : dot n (q' + s • 1) (q' + s • 1) = dot n q' q' + s * s := by
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_one_right, hq',
      dot_comm n 1 q', re_smul_one, re_add]
    ring
  have both : ∀ c, p * (p * c) + c * q' * q' = -((dot n p p + dot n q' q') • c) ∧
      q' * star c * p = q' * (star c * p) := by
    intro c
    have hc := h (mk c 0)
    rw [dot_mk, hdot, smul_mk, neg_mk, mk_mul_mk, mk_mul_mk, mk_inj] at hc
    obtain ⟨h1, h2⟩ := hc
    simp only [star_zero, zero_mul, sub_zero, zero_add, star_mul, star_star, star_add, star_smul',
      star_eq_neg hp, star_eq_neg hq', add_mul, mul_add, smul_mul_assoc', mul_smul_comm',
      one_mul, mul_one, mul_neg, neg_mul, smul_zero, neg_zero] at h1 h2
    constructor
    · linear_combination (norm := module) h1
    · have : q' * star c * p - q' * (star c * p) = 0 := by linear_combination (norm := module) h2
      exact sub_eq_zero.1 this
  have hcomm : ∀ x, q' * x * p = q' * (x * p) := fun x => by
    have := (both (star x)).2
    rwa [star_star] at this
  -- a common direction `u` with coefficients `r`, `t` satisfies the same square law
  have finish : ∀ (u : Tower ℝ n) (r t : ℝ), re n u = 0 → r * r + t * t ≠ 0 → p = r • u →
      q' = t • u → NormMul u := by
    intro u r t hu hrt hpu hqu
    rw [normMul_iff_of_pure hu]
    intro c
    have hc := (both c).1
    rw [hpu, hqu] at hc
    simp only [smul_mul_assoc', mul_smul_comm', dot_smul_left, dot_smul_right,
      ← mul_mul_eq_mul_mul_of_star_eq_neg (star_eq_neg hu) c] at hc
    have h0 : (r * r + t * t) • (u * (u * c) + dot n u u • c) = 0 := by
      linear_combination (norm := module) hc
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h0).resolve_left hrt)
  rcases dependent_of_commuting hn hq' hp hcomm with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨q', c, 1, s, hq', finish q' c 1 hq' (by nlinarith [mul_self_nonneg c]) hc
      (one_smul ℝ q').symm, hc,
      by rw [one_smul]⟩
  · exact ⟨p, 1, c, s, hp, finish p 1 c hp (by nlinarith [mul_self_nonneg c])
      (one_smul ℝ p).symm hc,
      (one_smul ℝ p).symm, by rw [hc]⟩

/-- Adjoining a real multiple of `(0, 1)` keeps the norm law, at every level. -/
theorem NormMul.mk_smul_one {w : Tower ℝ k} (h : NormMul w) (s : ℝ) :
    NormMul (mk w (s • (1 : Tower ℝ k))) := by
  rw [normMul_iff] at h ⊢
  have hr : ∀ d, d * w * star w = dot k w w • d := by
    intro d
    have hs := h (star d)
    rw [← mul_star_mul_left] at hs
    have := congrArg star hs
    rwa [star_mul, star_mul, star_star, star_star, star_smul', star_star] at this
  rintro ⟨c, d⟩
  change star (mk w (s • 1)) * (mk w (s • 1) * mk c d) = _ • mk c d
  rw [star_mk, mk_mul_mk, mk_mul_mk, dot_mk, smul_mk, mk_inj]
  simp only [star_add, star_sub, star_mul, star_smul', star_star, mul_sub, add_mul,
    smul_mul_assoc', mul_smul_comm', one_mul, mul_one, neg_mul, mul_neg, h c, hr d,
    dot_smul_right, dot_one_right, re_smul_one]
  constructor <;> module

/-- The mirror statement: a real multiple of `1` in the first half keeps the norm law. -/
theorem NormMul.smul_one_mk {w : Tower ℝ k} (h : NormMul w) (s : ℝ) :
    NormMul (mk (s • (1 : Tower ℝ k)) w) := by
  rw [normMul_iff] at h ⊢
  have hw : star w = (2 * re k w) • (1 : Tower ℝ k) - w := star_eq_smul_one_sub w
  have h' : ∀ x, w * (star w * x) = dot k w w • x := fun x => by
    rw [← h x, hw, sub_mul, sub_mul, mul_sub, smul_mul_assoc', smul_mul_assoc', one_mul, one_mul,
      mul_smul_comm']
  have hr : ∀ d, d * star w * w = dot k w w • d := by
    intro d
    have := congrArg star (h (star d))
    rwa [star_mul, star_mul, star_star, star_star, star_smul', star_star] at this
  rintro ⟨c, d⟩
  change star (mk (s • 1) w) * (mk (s • 1) w * mk c d) = _ • mk c d
  rw [star_mk, mk_mul_mk, mk_mul_mk, dot_mk, smul_mk, mk_inj]
  simp only [star_add, star_sub, star_mul, star_smul', star_star, star_one, mul_sub,
    add_mul, smul_mul_assoc', mul_smul_comm', one_mul, mul_one, neg_mul, mul_neg, h' d, hr c,
    dot_smul_right, dot_one_right, re_smul_one]
  constructor <;> module

end Recursion

section Bound

/-- A linear space of pairs, each of the form `(r u, t u)`, has a common column `(r, t)` or a
common row `u`: a linear space of matrices of rank at most one with two rows. -/
theorem common_column_or_row {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M : Submodule K (V × V)) (h : ∀ m ∈ M, ∃ u : V, ∃ r t : K, m = (r • u, t • u)) :
    (∃ r t : K, (r ≠ 0 ∨ t ≠ 0) ∧ ∀ m ∈ M, t • m.1 = r • m.2) ∨
      ∃ u : V, ∀ m ∈ M, ∃ r t : K, m = (r • u, t • u) := by
  by_cases hzero : ∀ m ∈ M, m = 0
  · exact Or.inr ⟨0, fun m hm => ⟨0, 0, by rw [hzero m hm, smul_zero, Prod.mk_zero_zero]⟩⟩
  push Not at hzero
  obtain ⟨m₀, hm₀, hne⟩ := hzero
  obtain ⟨u₀, r₀, t₀, rfl⟩ := h m₀ hm₀
  have hu₀ : u₀ ≠ 0 := by
    rintro rfl
    exact hne (by rw [smul_zero, smul_zero, Prod.mk_zero_zero])
  have hrt : r₀ ≠ 0 ∨ t₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (by rw [hc.1, hc.2, zero_smul, Prod.mk_zero_zero])
  -- two members with independent columns share their row
  have share : ∀ (u v : V) (a b c d : K), (a • u, b • u) ∈ M → (c • v, d • v) ∈ M →
      a * d - b * c ≠ 0 → u ≠ 0 → ∃ e : K, v = e • u := by
    intro u v a b c d hu hv hdet hu0
    obtain ⟨w, ρ, θ, hw⟩ := h _ (M.add_mem hu hv)
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hw
    obtain ⟨h1, h2⟩ := hw
    have hu' : (a * d - b * c) • u = (d * ρ - c * θ) • w := by
      linear_combination (norm := module) d • h1 - c • h2
    have hv' : (a * d - b * c) • v = (a * θ - b * ρ) • w := by
      linear_combination (norm := module) a • h2 - b • h1
    have hcoef : d * ρ - c * θ ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hu'
      exact hu0 ((smul_eq_zero.1 hu').resolve_left hdet)
    refine ⟨(a * d - b * c)⁻¹ * (a * θ - b * ρ) * ((d * ρ - c * θ)⁻¹ * (a * d - b * c)), ?_⟩
    rw [mul_smul, mul_smul (d * ρ - c * θ)⁻¹, hu', smul_smul (d * ρ - c * θ)⁻¹,
      inv_mul_cancel₀ hcoef, one_smul, mul_smul, ← hv', smul_smul, inv_mul_cancel₀ hdet, one_smul]
  by_cases hcol : ∀ m ∈ M, t₀ • m.1 = r₀ • m.2
  · exact Or.inl ⟨r₀, t₀, hrt, hcol⟩
  push Not at hcol
  obtain ⟨m₁, hm₁, hne₁⟩ := hcol
  obtain ⟨u₁, r₁, t₁, rfl⟩ := h m₁ hm₁
  have hdet : r₀ * t₁ - t₀ * r₁ ≠ 0 := by
    intro hz
    apply hne₁
    change t₀ • r₁ • u₁ = r₀ • t₁ • u₁
    rw [smul_smul, smul_smul, sub_eq_zero.1 hz]
  have hu₁ : u₁ ≠ 0 := by
    rintro rfl
    exact hne₁ (by simp only [smul_zero])
  obtain ⟨e, he⟩ := share u₀ u₁ r₀ t₀ r₁ t₁ hm₀ hm₁ hdet hu₀
  refine Or.inr ⟨u₀, fun m hm => ?_⟩
  obtain ⟨v, r, t, rfl⟩ := h m hm
  suffices hv : (∃ f : K, v = f • u₀) ∨ (r = 0 ∧ t = 0) by
    rcases hv with ⟨f, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r * f, t * f, by rw [smul_smul, smul_smul]⟩
    · exact ⟨0, 0, by simp only [zero_smul]⟩
  by_cases hd₀ : r₀ * t - t₀ * r = 0
  · by_cases hd₁ : r₁ * t - t₁ * r = 0
    · right
      have hr : (r₀ * t₁ - t₀ * r₁) * r = 0 := by linear_combination r₁ * hd₀ - r₀ * hd₁
      have ht : (r₀ * t₁ - t₀ * r₁) * t = 0 := by linear_combination t₁ * hd₀ - t₀ * hd₁
      exact ⟨(mul_eq_zero.1 hr).resolve_left hdet, (mul_eq_zero.1 ht).resolve_left hdet⟩
    · left
      obtain ⟨f, hf⟩ := share u₁ v r₁ t₁ r t hm₁ hm hd₁ hu₁
      exact ⟨f * e, by rw [hf, he, smul_smul]⟩
  · exact Or.inl (share u₀ v r₀ t₀ r t hm₀ hm hd₀ hu₀)

/-- A subspace loses at most the dimension of the kernel part under a linear map. -/
private theorem finrank_le_map_add {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℝ V'] (U L : Submodule ℝ V) (f : V →ₗ[ℝ] V')
    (h : ∀ x ∈ U, f x = 0 → x ∈ L) :
    finrank ℝ U ≤ finrank ℝ (U.map f) + finrank ℝ L := by
  have hr := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict] at hr
  have hk : (LinearMap.ker (f.domRestrict U)).map U.subtype ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x x.2 hx
  have := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at this
  omega

/-- The pure part of an element, as a linear map. -/
def purePart {k : ℕ} : Tower ℝ k →ₗ[ℝ] Tower ℝ k :=
  LinearMap.id - (dotWith (1 : Tower ℝ k)).smulRight 1

theorem purePart_apply {k : ℕ} (x : Tower ℝ k) : purePart x = x - re k x • 1 := by
  rw [purePart, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, dotWith_one]

/-- A linear space of pure norm-multiplicative elements of `Tower ℝ n`, `n ≥ 3`, has dimension at
most `n + 4`. -/
theorem finrank_le_of_forall_pure_normMul {n : ℕ} (hn : 3 ≤ n) (U : Submodule ℝ (Tower ℝ n))
    (hU : ∀ u ∈ U, re n u = 0 ∧ NormMul u) : finrank ℝ U ≤ n + 4 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hlt : finrank ℝ U < finrank ℝ (Tower ℝ 3) := Submodule.finrank_lt fun htop => by
      have h1 := (hU 1 (by rw [htop]; exact Submodule.mem_top)).1
      rw [re_one] at h1
      exact one_ne_zero h1
    rw [finrank_eq] at hlt
    omega
  | succ n hn ih =>
    let P : Tower ℝ (n + 1) →ₗ[ℝ] Tower ℝ n × Tower ℝ n :=
      (reHalf ℝ n).prod (purePart ∘ₗ imHalf ℝ n)
    have hP : ∀ p q : Tower ℝ n, P (mk p q) = (p, q - re n q • 1) := fun p q => by
      change (p, purePart q) = _
      rw [purePart_apply]
    have hker : finrank ℝ U ≤ finrank ℝ (U.map P) + finrank ℝ (ℝ ∙ adj n) := by
      refine finrank_le_map_add U _ P ?_
      rintro ⟨p, q⟩ - hx
      change P (mk p q) = 0 at hx
      rw [hP, Prod.mk_eq_zero, sub_eq_zero] at hx
      refine Submodule.mem_span_singleton.2 ⟨re n q, ?_⟩
      change _ = mk p q
      rw [adj, smul_mk, smul_zero, hx.1, ← hx.2]
    have hone : finrank ℝ (ℝ ∙ adj n) ≤ 1 :=
      (finrank_span_le_card ({adj n} : Set (Tower ℝ (n + 1)))).trans (by simp)
    have hM : ∀ m ∈ U.map P, ∃ u : Tower ℝ n, ∃ r t : ℝ,
        (re n u = 0 ∧ NormMul u) ∧ m = (r • u, t • u) := by
      rintro _ ⟨⟨p, q⟩, hx, rfl⟩
      change mk p q ∈ U at hx
      obtain ⟨hre, hnm⟩ := hU _ hx
      rw [re_mk] at hre
      obtain ⟨u, r, t, s, hu, hun, rfl, rfl⟩ := hnm.exists_eq hn hre
      refine ⟨u, r, t, ⟨hu, hun⟩, ?_⟩
      change P (mk _ _) = _
      rw [hP, re_add, ← dot_one_right n (t • u), ← dot_one_right n (s • (1 : Tower ℝ n)),
        dot_smul_left, dot_smul_left, dot_one_right, dot_one_right, hu, re_one, mul_zero, zero_add,
        mul_one, add_sub_cancel_right]
    suffices hbound : finrank ℝ (U.map P) ≤ n + 4 by omega
    rcases common_column_or_row (U.map P) fun m hm => by
        obtain ⟨u, r, t, -, h⟩ := hM m hm
        exact ⟨u, r, t, h⟩ with ⟨r, t, hrt, hcol⟩ | ⟨u, hrow⟩
    · -- common column: read the row off with `r x + t y`
      let c : Tower ℝ n × Tower ℝ n →ₗ[ℝ] Tower ℝ n :=
        r • LinearMap.fst ℝ _ _ + t • LinearMap.snd ℝ _ _
      have hc : ∀ m, c m = r • m.1 + t • m.2 := fun _ => rfl
      have hpos : r * r + t * t ≠ 0 := by
        rcases hrt with h | h
        · have := mul_self_pos.2 h
          nlinarith [mul_self_nonneg t]
        · have := mul_self_pos.2 h
          nlinarith [mul_self_nonneg r]
      have h1 : finrank ℝ (U.map P) ≤
          finrank ℝ ((U.map P).map c) + finrank ℝ (⊥ : Submodule ℝ (Tower ℝ n × Tower ℝ n)) := by
        refine finrank_le_map_add _ _ c fun m hm h0 => ?_
        rw [hc] at h0
        have hm' := hcol m hm
        have hx : (r * r + t * t) • m.1 = 0 := by
          linear_combination (norm := module) r • h0 + t • hm'
        have hy : (r * r + t * t) • m.2 = 0 := by
          linear_combination (norm := module) t • h0 - r • hm'
        exact (Submodule.mem_bot ℝ).2 (Prod.ext ((smul_eq_zero.1 hx).resolve_left hpos)
          ((smul_eq_zero.1 hy).resolve_left hpos))
      rw [finrank_bot, add_zero] at h1
      refine h1.trans (ih _ ?_)
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨u, r', t', ⟨hu, hun⟩, rfl⟩ := hM m hm
      have e : c (r' • u, t' • u) = (r * r' + t * t') • u := by
        rw [hc]
        module
      rw [e]
      refine ⟨?_, hun.smul _⟩
      rw [← dot_one_right, dot_smul_left, dot_one_right, hu, mul_zero]
    · -- common row: two coefficients describe every pair
      let g : ℝ × ℝ →ₗ[ℝ] Tower ℝ n × Tower ℝ n :=
        (LinearMap.fst ℝ ℝ ℝ |>.smulRight u).prod (LinearMap.snd ℝ ℝ ℝ |>.smulRight u)
      have hle : U.map P ≤ LinearMap.range g := fun m hm => by
        obtain ⟨r, t, rfl⟩ := hrow m hm
        exact ⟨(r, t), rfl⟩
      have h1 := Submodule.finrank_mono hle
      have h2 := LinearMap.finrank_range_le g
      have h3 : finrank ℝ (ℝ × ℝ) = 2 := by simp
      omega

/-- **The bound.** A linear space of norm-multiplicative elements of `Tower ℝ n`, `n ≥ 3`, has
dimension at most `n + 5`. -/
theorem finrank_le_of_forall_normMul {n : ℕ} (hn : 3 ≤ n) (W : Submodule ℝ (Tower ℝ n))
    (hW : ∀ w ∈ W, NormMul w) : finrank ℝ W ≤ n + 5 := by
  have h1 := finrank_le_map_add W (W ⊓ LinearMap.ker (dotWith 1)) (dotWith (1 : Tower ℝ n))
    fun x hx h0 => ⟨hx, h0⟩
  have h2 := Submodule.finrank_le (W.map (dotWith (1 : Tower ℝ n)))
  rw [finrank_self] at h2
  have h3 := finrank_le_of_forall_pure_normMul hn (W ⊓ LinearMap.ker (dotWith 1)) fun u hu =>
    ⟨by rw [← dotWith_one]; exact hu.2, hW u hu.1⟩
  omega

/-- The bound is attained: `Tower ℝ 3` itself, then one real multiple of the adjoined unit at each
doubling. -/
theorem exists_finrank_eq_normMul {n : ℕ} (hn : 3 ≤ n) :
    ∃ W : Submodule ℝ (Tower ℝ n), finrank ℝ W = n + 5 ∧ ∀ w ∈ W, NormMul w := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨⊤, ?_, fun w _ x => dot_mul_self_of_le_three le_rfl w x⟩
    rw [finrank_top, finrank_eq]
    norm_num
  | succ n hn ih =>
    obtain ⟨W, hdim, hW⟩ := ih
    let J : W × ℝ →ₗ[ℝ] Tower ℝ (n + 1) :=
      { toFun := fun z => mk z.1 (z.2 • 1)
        map_add' := fun y z => by
          rw [add_mk, ← add_smul]
          rfl
        map_smul' := fun r z => by
          rw [RingHom.id_apply, smul_mk, smul_smul]
          rfl }
    have hJ : Function.Injective J := by
      rintro ⟨w, s⟩ ⟨w', s'⟩ h
      obtain ⟨h1, h2⟩ := mk_inj.1 (show mk (w : Tower ℝ n) (s • 1) = mk (w' : Tower ℝ n) (s' • 1)
        from h)
      have h3 := congrArg (re n) h2
      rw [← dot_one_right, ← dot_one_right, dot_smul_left, dot_smul_left, dot_one_right, re_one,
        mul_one, mul_one] at h3
      exact Prod.ext (Subtype.ext h1) h3
    refine ⟨LinearMap.range J, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hJ, finrank_prod, finrank_self, hdim]
    · rintro _ ⟨⟨w, s⟩, rfl⟩
      exact (hW w w.2).mk_smul_one s

/-- The largest dimension of a linear space of norm-multiplicative elements is `n + 5`. -/
theorem isGreatest_finrank_normMul {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {d | ∃ W : Submodule ℝ (Tower ℝ n), finrank ℝ W = d ∧ ∀ w ∈ W, NormMul w}
      (n + 5) := by
  refine ⟨exists_finrank_eq_normMul hn, ?_⟩
  rintro _ ⟨W, rfl, hW⟩
  exact finrank_le_of_forall_normMul hn W hW

/-- The value `n + 5` stays within the Hurwitz-Radon number of `2 ^ n`. -/
theorem add_five_le_hurwitzRadon {n : ℕ} (hn : 3 ≤ n) : n + 5 ≤ hurwitzRadon (2 ^ n) := by
  rw [hurwitzRadon_two_pow]
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 4 <;> omega

/-- The Hurwitz-Radon number of `2 ^ n` is reached exactly at `n = 3, 4, 5`. -/
theorem hurwitzRadon_eq_add_five_iff {n : ℕ} (hn : 3 ≤ n) :
    hurwitzRadon (2 ^ n) = n + 5 ↔ n ≤ 5 := by
  rw [hurwitzRadon_two_pow]
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 4 <;> omega

end Bound

end Tower

end CayleyDickson
