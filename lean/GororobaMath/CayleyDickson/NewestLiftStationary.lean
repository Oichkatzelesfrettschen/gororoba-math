/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import GororobaMath.CayleyDickson.GramEigenspaceQuaternion
public import GororobaMath.CayleyDickson.GramExtremum
public import GororobaMath.CayleyDickson.NewestLiftOperator
public import GororobaMath.CayleyDickson.TwistInvariantForm

/-!
# The stationary lift of the normalized Gram moment

Convention: the product of `Tower ℝ (k + 1)` is `(a, b) (c, d) = (a c - star d b, d a + b star c)`
(`Tower.mk_mul_mk`), `dot` is the trace form, `J = mk 0 1` is the newest unit acting on the left,
and `gramEnd x = (L_x)ᵀ L_x`. The ratio is `R x = trace ((gramEnd x) ^ 2) / |x| ^ 4`
(`NewestLift.ratio`, with `GramExtremum.moment` the trace), and `Perp x` says that `x` is
orthogonal to `1` and `J`.

This module proves row A5-757 of the findings ledger of gororoba-quantum
(`docs/evidence/cd-lift-frames/README.md`) for every `k`:

* `Perp.ratio_lift`: `R (x, J x) = 4 R x - 8` for nonzero `x` orthogonal to `1` and `J`;
* `Stationary.perp`: a stationary point with `R x > 2 ^ (k + 1)` is orthogonal to `1` and `J`;
* `Perp.stationary_lift`: the lift of such a stationary point is stationary;
* `lift_stationary`, `lift_saddle`: the lift curves downward along `1`, and a direction of positive
  curvature at `x` lifts, so a stationary point with both curvature signs keeps both;
* `exists_stationary`: a stationary point with `R` above the dimension exists in every dimension
  from 16 on;
* `Perp.stationary_double`, `Perp.curvature_double`, `exists_saddle`: over a stationary `x` the
  point `(x, 0)` is stationary with ratio `2 R x` and has second derivative `16 R x - 64` along
  `(0, J x)`, so a stationary point with both curvature signs exists in every dimension from 32 on.

Range. A nonzero `x` orthogonal to `1` and `J` exists from dimension 4 on. Dimensions 2, 4 and 8 are
alternative, so `R` is the dimension there and no point satisfies `R x > 2 ^ (k + 1)`. In dimension
16 the polynomial form of `R` has the stationary values 16 and 24 alone, its least and its greatest
(`Sedenion.stationary_values`).

Mechanism. A pure pair has moment
`2 ∑ |(G p + G q) e| ^ 2 + 2 ∑ |(p, e, q)| ^ 2` over the basis (`moment_pair`). At `(x, J x)` the
two Gram operators agree, and the associator is
`(x, e, J x) = 2 J (x (x e) + |x|² P e)` with `P` the projection on `span (1, J, x, J x)`
(`Perp.assoc_lift`), which gives the value. The associator vanishes on that span
(`Perp.associator_span`) and takes its values in the complement. Along `(v, -J v)` its first
variation is a sum of terms `⟨e, h⟩ y` with `h` in the span and terms with values in the span
(`Perp.assoc_transverse`), so its pairing with the associator sums to zero over the basis. Along
`J` in either half the pairing vanishes for each `e`.
`GramExtremum.lowerLift` is the inequality `≥` of the value identity for unit `x`.

`Stationary` asks that the derivative along every line through `x` vanish, and `curvature x v` is
the second derivative along the line in the direction `v`.

Prior work: Corollary 6.5 of Biss, Christensen, Dugger and Isaksen (arXiv 0905.2987v1) gives the
spectrum of the normalized Gram operator at `(α a, β a)` for `α` and `β` orthogonal of equal norm
in `span (1, J)`. The quaternion subalgebra of `a` and `J` carries the eigenvalue `1` four times
for `a` and eight times for the pair, and each eigenvector of `a` off it, of eigenvalue `λ`, gives
the pair the eigenvalues `0` and `2 λ`. The sum of squares is `8 + 4 (R a - 4)`, so the value
identity follows from that corollary; the proof here goes through the associator. The corollary
leaves the derivatives of `R` aside.
-/

@[expose] public section

namespace CayleyDickson.Tower.NewestLift

open GramExtremum

variable {k : ℕ}

/-- Orthogonality to `1` and to the newest unit `J`. -/
structure Perp (x : Tower ℝ (k + 1)) : Prop where
  intro ::
  one : dot _ x 1 = 0
  unit : dot _ x (J k) = 0

theorem star_J : star (J k) = -J k := star_mk_of_pure (by simp) _

theorem Perp.halves {x : Tower ℝ (k + 1)} (hx : Perp x) :
    ∃ p q : Tower ℝ k, x = mk p q ∧ re k p = 0 ∧ re k q = 0 := by
  obtain ⟨p, q, he⟩ : ∃ p q : Tower ℝ k, x = mk p q := ⟨_, _, rfl⟩
  have h1 := hx.one
  have h2 := hx.unit
  rw [he, dot_one_right, re_mk] at h1
  rw [he, dot_mk, dot_zero_right, zero_add, dot_one_right] at h2
  exact ⟨p, q, he, h1, h2⟩

theorem Perp.star_eq {x : Tower ℝ (k + 1)} (hx : Perp x) : star x = -x :=
  star_eq_neg_of_re_eq_zero (by rw [← dot_one_right]; exact hx.one)

theorem Perp.anti {x : Tower ℝ (k + 1)} (hx : Perp x) (y : Tower ℝ (k + 1)) :
    x * (J k * y) = -(J k * (x * y)) := by
  obtain ⟨p, q, rfl, hp, hq⟩ := hx.halves
  exact mul_iota_mul_of_pure (star_eq_neg_of_re_eq_zero hp) (star_eq_neg_of_re_eq_zero hq) y

theorem Perp.mul_J {x : Tower ℝ (k + 1)} (hx : Perp x) : x * J k = -(J k * x) := by
  simpa only [mul_one] using hx.anti 1

theorem Perp.mul_self {x : Tower ℝ (k + 1)} (hx : Perp x) :
    x * x = -(dot _ x x • (1 : Tower ℝ (k + 1))) := by
  rw [mul_self_of_star_eq_neg hx.star_eq, neg_smul]

theorem J_mul_J_mul (z : Tower ℝ (k + 1)) : J k * (J k * z) = -z := iota_mul_iota_mul z

theorem J_mul_J : J k * J k = -(1 : Tower ℝ (k + 1)) := by
  simpa only [mul_one] using J_mul_J_mul (k := k) 1

theorem dot_J_mul_left (y z : Tower ℝ (k + 1)) : dot _ (J k * y) z = -dot _ y (J k * z) :=
  dot_mul_left_of_star_eq_neg star_J y z

theorem Perp.dot_left {x : Tower ℝ (k + 1)} (hx : Perp x) (y z : Tower ℝ (k + 1)) :
    dot _ (x * y) z = -dot _ y (x * z) :=
  dot_mul_left_of_star_eq_neg hx.star_eq y z

theorem dot_J_J : dot _ (J k) (J k) = 1 := by
  simpa only [mul_one, dot_one_one] using jdot (k := k) 1 1

theorem dot_one_J : dot _ (1 : Tower ℝ (k + 1)) (J k) = 0 := by
  rw [dot_comm, dot_one_right, re_mk, re_zero]

theorem Perp.add {x y : Tower ℝ (k + 1)} (hx : Perp x) (hy : Perp y) : Perp (x + y) :=
  ⟨by rw [dot_add_left, hx.one, hy.one, add_zero],
    by rw [dot_add_left, hx.unit, hy.unit, add_zero]⟩

theorem Perp.smul {x : Tower ℝ (k + 1)} (hx : Perp x) (r : ℝ) : Perp (r • x) :=
  ⟨by rw [dot_smul_left, hx.one, mul_zero], by rw [dot_smul_left, hx.unit, mul_zero]⟩

theorem Perp.neg {x : Tower ℝ (k + 1)} (hx : Perp x) : Perp (-x) :=
  ⟨by rw [dot_neg_left, hx.one, neg_zero], by rw [dot_neg_left, hx.unit, neg_zero]⟩

theorem Perp.lift {x : Tower ℝ (k + 1)} (hx : Perp x) : Perp (J k * x) :=
  ⟨by rw [dot_J_mul_left, mul_one, hx.unit, neg_zero],
    by rw [dot_J_mul_left, J_mul_J, dot_neg_right, hx.one, neg_zero, neg_zero]⟩

/-- Right multiplication by a pure element in terms of left multiplication. -/
theorem mul_right_eq {q : Tower ℝ k} (hq : re k q = 0) (y : Tower ℝ k) :
    y * q = -(q * y) + (2 * dot k y 1) • q - (2 * dot k y q) • (1 : Tower ℝ k) := by
  have h := mul_add_mul_of_re_eq_zero hq y
  rw [dot_comm k q y, ← dot_one_right] at h
  linear_combination (norm := module) h

theorem re_J : re (k + 1) (J k) = 0 := by rw [re_mk, re_zero]

/-- The operator identity of the lift, solved for `(J x) y`. -/
theorem Perp.lift_mul {x : Tower ℝ (k + 1)} (hx : Perp x) (y : Tower ℝ (k + 1)) :
    J k * x * y = -(J k * (x * y)) + (2 : ℝ) • (dot _ y 1 • (J k * x) + dot _ y (J k) • x -
      dot _ y (J k * x) • (1 : Tower ℝ (k + 1)) - dot _ y x • J k) := by
  obtain ⟨p, q, rfl, hp, hq⟩ := hx.halves
  obtain ⟨c, e, rfl⟩ : ∃ c e : Tower ℝ k, y = mk c e := ⟨_, _, rfl⟩
  have h := newest_lift_operator hp hq c e
  rw [← dot_one_right, dot_comm _ (mk (0 : Tower ℝ k) 1) (mk c e),
    dot_comm _ (mk (0 : Tower ℝ k) 1 * mk p q) (mk c e), dot_comm _ (mk p q) (mk c e)] at h
  linear_combination (norm := module) h

/-- Right multiplication by the lift. -/
theorem Perp.mul_lift {x : Tower ℝ (k + 1)} (hx : Perp x) (y : Tower ℝ (k + 1)) :
    y * (J k * x) = J k * (x * y) - (2 * dot _ y (J k)) • x + (2 * dot _ y x) • J k := by
  have h := mul_right_eq (by rw [← dot_one_right]; exact hx.lift.one) y
  rw [hx.lift_mul y] at h
  linear_combination (norm := module) h

/-! ### The associator of the lifted pair -/

/-- The associator `(x, e, J x)` in terms of `J (x (x e))` and the four directions
`1, J, x, J x`. -/
theorem Perp.assoc_lift {x : Tower ℝ (k + 1)} (hx : Perp x) (e : Tower ℝ (k + 1)) :
    associator x e (J k * x) = (2 : ℝ) • (J k * (x * (x * e)) + (dot _ x x * dot _ e 1) • J k -
      (dot _ x x * dot _ e (J k)) • (1 : Tower ℝ (k + 1)) - dot _ e (J k * x) • x +
      dot _ e x • (J k * x)) := by
  have h1 : dot _ (x * e) (J k) = dot _ e (J k * x) := by
    rw [hx.dot_left, hx.mul_J, dot_neg_right, neg_neg]
  have h2 : dot _ (x * e) x = dot _ x x * dot _ e 1 := by
    rw [hx.dot_left, hx.mul_self, dot_neg_right, dot_smul_right, neg_neg]
  rw [associator, hx.mul_lift (x * e), hx.mul_lift e, h1, h2]
  simp only [mul_add, mul_sub, mul_smul_comm', hx.anti, hx.mul_J, hx.mul_self]
  module

section Products
variable {x : Tower ℝ (k + 1)} (hx : Perp x) (y : Tower ℝ (k + 1))
include hx

theorem Perp.sq_one : dot _ (x * (x * y)) 1 = -(dot _ x x * dot _ y 1) := by
  rw [hx.dot_left, hx.dot_left, neg_neg, mul_one, hx.mul_self, dot_neg_right, dot_smul_right]

theorem Perp.sq_J : dot _ (x * (x * y)) (J k) = -(dot _ x x * dot _ y (J k)) := by
  rw [hx.dot_left, hx.dot_left, neg_neg, hx.mul_J, mul_neg, hx.anti, neg_neg, hx.mul_self,
    mul_neg, mul_smul_comm', mul_one, dot_neg_right, dot_smul_right]

theorem Perp.sq_self : dot _ (x * (x * y)) x = -(dot _ x x * dot _ y x) := by
  rw [hx.dot_left, hx.dot_left, neg_neg, hx.mul_self, mul_neg, mul_smul_comm', mul_one,
    dot_neg_right, dot_smul_right]

theorem Perp.sq_lift : dot _ (x * (x * y)) (J k * x) = -(dot _ x x * dot _ y (J k * x)) := by
  rw [hx.dot_left, hx.dot_left, neg_neg, hx.anti, mul_neg, hx.anti, neg_neg, hx.mul_self,
    mul_neg, mul_smul_comm', mul_one, mul_neg, mul_smul_comm', dot_neg_right, dot_smul_right]

omit hx in
theorem dot_self_lift : dot _ x (J k * x) = 0 := by
  have h := dot_J_mul_left x x
  rw [dot_comm] at h
  linarith

theorem Perp.assoc_lift_one : dot _ (associator x y (J k * x)) 1 = 0 := by
  rw [hx.assoc_lift]
  simp only [dot_add_left, dot_sub_left, dot_smul_left, dot_J_mul_left, mul_one, hx.sq_J,
    dot_comm _ (J k) 1, dot_one_J, dot_one_one, hx.one, hx.unit]
  ring

theorem Perp.assoc_lift_J : dot _ (associator x y (J k * x)) (J k) = 0 := by
  rw [hx.assoc_lift]
  simp only [dot_add_left, dot_sub_left, dot_smul_left, dot_J_mul_left, J_mul_J, dot_neg_right,
    hx.sq_one, dot_J_J, dot_one_J, hx.one, hx.unit]
  ring

theorem Perp.assoc_lift_self : dot _ (associator x y (J k * x)) x = 0 := by
  rw [hx.assoc_lift]
  simp only [dot_add_left, dot_sub_left, dot_smul_left, dot_J_mul_left, hx.sq_lift,
    dot_comm _ (J k) x, dot_comm _ 1 x, hx.one, hx.unit, dot_self_lift]
  ring

theorem Perp.assoc_lift_lift : dot _ (associator x y (J k * x)) (J k * x) = 0 := by
  rw [hx.assoc_lift]
  simp only [dot_add_left, dot_sub_left, dot_smul_left, jdot, hx.sq_self,
    dot_comm _ (J k) (J k * x), dot_comm _ 1 (J k * x), hx.lift.one, hx.lift.unit, dot_self_lift]
  ring

theorem Perp.assoc_lift_mul : dot _ (associator x y (J k * x)) (x * y) = 0 := by
  have h : dot _ (J k * (x * (x * y))) (x * y) = 0 := by
    have h := hx.dot_left (x * y) (J k * (x * y))
    rw [hx.anti, dot_neg_right, neg_neg, dot_comm _ (x * y) (J k * _)] at h
    have h' := dot_J_mul_left (x * (x * y)) (x * y)
    linarith
  have h1 : dot _ (J k) (x * y) = dot _ y (J k * x) := by
    rw [dot_comm, hx.dot_left, hx.mul_J, dot_neg_right, neg_neg]
  have h2 : dot _ 1 (x * y) = -dot _ y x := by rw [dot_comm, hx.dot_left, mul_one]
  have h3 : dot _ x (x * y) = dot _ x x * dot _ y 1 := by
    rw [dot_comm, hx.dot_left, hx.mul_self, dot_neg_right, dot_smul_right, neg_neg]
  have h4 : dot _ (J k * x) (x * y) = -(dot _ x x * dot _ y (J k)) := by
    rw [dot_comm, hx.dot_left, hx.anti, hx.mul_self, mul_neg, mul_smul_comm', mul_one, neg_neg,
      dot_smul_right]
  rw [hx.assoc_lift]
  simp only [dot_add_left, dot_sub_left, dot_smul_left, h, h1, h2, h3, h4]
  ring

theorem Perp.assoc_lift_J_mul : dot _ (associator x y (J k * x)) (J k * (x * y)) = 0 := by
  have h : dot _ (x * (x * y)) (x * y) = 0 := by
    have h := hx.dot_left (x * y) (x * y)
    rw [dot_comm _ (x * y) (x * _)] at h
    linarith
  have h1 : dot _ (J k) (J k * (x * y)) = -dot _ y x := by
    rw [dot_comm, dot_J_mul_left, J_mul_J, dot_neg_right, neg_neg, hx.dot_left, mul_one]
  have h2 : dot _ 1 (J k * (x * y)) = -dot _ y (J k * x) := by
    rw [dot_comm, dot_J_mul_left, mul_one, hx.dot_left, hx.mul_J, dot_neg_right, neg_neg]
  have h3 : dot _ x (J k * (x * y)) = dot _ x x * dot _ y (J k) := by
    rw [dot_comm, dot_J_mul_left, hx.dot_left, hx.anti, hx.mul_self, mul_neg, mul_smul_comm',
      mul_one]
    simp only [neg_neg, dot_smul_right]
  have h4 : dot _ (J k * x) (J k * (x * y)) = dot _ x x * dot _ y 1 := by
    rw [jdot, dot_comm, hx.dot_left, hx.mul_self, dot_neg_right, dot_smul_right, neg_neg]
  rw [hx.assoc_lift]
  simp only [dot_add_left, dot_sub_left, dot_smul_left, jdot, h, h1, h2, h3, h4]
  ring

/-- The squared length of `(x, y, J x)`. -/
theorem Perp.assoc_lift_normSq :
    dot _ (associator x y (J k * x)) (associator x y (J k * x)) =
      4 * (dot _ (gramEnd x y) (gramEnd x y) - dot _ x x ^ 2 * dot _ y 1 ^ 2 -
        dot _ x x ^ 2 * dot _ y (J k) ^ 2 - dot _ x x * dot _ y x ^ 2 -
        dot _ x x * dot _ y (J k * x) ^ 2) := by
  have hg : dot _ (gramEnd x y) (gramEnd x y) = dot _ (x * (x * y)) (x * (x * y)) := by
    rw [gramEnd_apply, hx.star_eq, neg_mul, dot_neg_left, dot_neg_right, neg_neg]
  have key : dot _ (associator x y (J k * x)) (associator x y (J k * x)) =
      2 * dot _ (associator x y (J k * x)) (J k * (x * (x * y))) := by
    refine (congrArg (dot _ (associator x y (J k * x))) (hx.assoc_lift y)).trans ?_
    rw [dot_smul_right]
    simp only [dot_add_right, dot_sub_right, dot_smul_right, hx.assoc_lift_one, hx.assoc_lift_J,
      hx.assoc_lift_self, hx.assoc_lift_lift]
    ring
  have h1 : dot _ (J k) (J k * (x * (x * y))) = -(dot _ x x * dot _ y 1) := by
    rw [dot_comm, dot_J_mul_left, J_mul_J, dot_neg_right, neg_neg, hx.sq_one]
  have h2 : dot _ 1 (J k * (x * (x * y))) = dot _ x x * dot _ y (J k) := by
    rw [dot_comm, dot_J_mul_left, mul_one, hx.sq_J, neg_neg]
  have h3 : dot _ x (J k * (x * (x * y))) = dot _ x x * dot _ y (J k * x) := by
    rw [dot_comm, dot_J_mul_left, hx.sq_lift, neg_neg]
  have h4 : dot _ (J k * x) (J k * (x * (x * y))) = -(dot _ x x * dot _ y x) := by
    rw [jdot, dot_comm, hx.sq_self]
  rw [key, hx.assoc_lift, hg]
  simp only [dot_add_left, dot_sub_left, dot_smul_left, jdot, h1, h2, h3, h4]
  ring

end Products

/-! ### The moment of a pair -/

/-- The Gram operator of a pure pair on the lower half. -/
theorem gramEnd_mk_low {p q : Tower ℝ k} (hp : star p = -p) (hq : star q = -q) (y : Tower ℝ k) :
    gramEnd (mk p q) (mk y 0) = mk (gramEnd p y + gramEnd q y) (-associator q (star y) p) := by
  have h := mul_mul_eq_mul_mul_of_star_eq_neg hq y
  rw [gramEnd_apply, star_mk_of_pure hp, gramEnd_apply, gramEnd_apply, hp, hq, neg_mul, neg_mul,
    neg_mul, h, mk_mul_mk, mk_mul_mk, neg_mk, mk_inj, associator]
  simp only [star_mul, star_star, hp, hq, star_zero, zero_mul, sub_zero, zero_add, mul_neg,
    neg_mul]
  constructor <;> abel

theorem assoc_normSq_star {p q : Tower ℝ k} (hp : star p = -p) (hq : star q = -q)
    (y : Tower ℝ k) :
    dot k (associator q (star y) p) (associator q (star y) p) =
      dot k (associator p y q) (associator p y q) := by
  have h : star (associator q (star y) p) = -associator p y q := by
    simp only [associator, star_sub, star_mul, star_star, hp, hq, mul_neg, neg_mul, neg_neg]
    abel
  rw [← dot_star_star, h, dot_neg_left, dot_neg_right, neg_neg]

/-- The moment of a pure pair: the Gram operators add and the associator couples the halves. -/
theorem moment_pair {p q : Tower ℝ k} (hp : star p = -p) (hq : star q = -q) :
    moment (mk p q) = 2 * (∑ i, dot k (gramEnd p (e ℝ k i) + gramEnd q (e ℝ k i))
        (gramEnd p (e ℝ k i) + gramEnd q (e ℝ k i)) +
      ∑ i, dot k (associator p (e ℝ k i) q) (associator p (e ℝ k i) q)) := by
  rw [moment_low, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gramEnd_mk_low hp hq, dot_mk, dot_neg_left, dot_neg_right, neg_neg,
    assoc_normSq_star hp hq]

theorem Perp.gramEnd_lift {x : Tower ℝ (k + 1)} (hx : Perp x) :
    gramEnd (J k * x) = gramEnd x := by
  obtain ⟨p, q, rfl, hp, hq⟩ := hx.halves
  rw [iota_mul_mk_of_star_eq_neg (star_eq_neg_of_re_eq_zero hp) (star_eq_neg_of_re_eq_zero hq),
    spin (star_eq_neg_of_re_eq_zero hp) (star_eq_neg_of_re_eq_zero hq)]

/-- The lift multiplies the moment by sixteen, less the four directions `1, J, x, J x`. -/
theorem Perp.moment_lift {x : Tower ℝ (k + 1)} (hx : Perp x) :
    moment (mk x (J k * x)) = 16 * moment x - 32 * dot _ x x ^ 2 := by
  have h (i : BitVec (k + 1)) :
      dot _ (gramEnd x (e ℝ (k + 1) i) + gramEnd (J k * x) (e ℝ (k + 1) i))
          (gramEnd x (e ℝ (k + 1) i) + gramEnd (J k * x) (e ℝ (k + 1) i)) +
        dot _ (associator x (e ℝ (k + 1) i) (J k * x)) (associator x (e ℝ (k + 1) i) (J k * x)) =
      8 * dot _ (gramEnd x (e ℝ (k + 1) i)) (gramEnd x (e ℝ (k + 1) i)) -
        4 * (dot _ x x ^ 2 * dot _ (e ℝ (k + 1) i) 1 ^ 2 +
          dot _ x x ^ 2 * dot _ (e ℝ (k + 1) i) (J k) ^ 2 +
          dot _ x x * dot _ (e ℝ (k + 1) i) x ^ 2 +
          dot _ x x * dot _ (e ℝ (k + 1) i) (J k * x) ^ 2) := by
    rw [hx.gramEnd_lift, hx.assoc_lift_normSq, dot_add_left, dot_add_right]
    ring
  rw [moment_pair hx.star_eq hx.lift.star_eq, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, parseval, parseval,
    parseval, parseval, jdot, dot_J_J, dot_one_one, moment_eq]
  ring

/-! ### First variation of the moment -/

/-- The polarization of the Gram operator. -/
def gramPolar (w v y : Tower ℝ k) : Tower ℝ k := star w * (v * y) + star v * (w * y)

theorem gramEnd_line (w v y : Tower ℝ k) (t : ℝ) :
    gramEnd (w + t • v) y = gramEnd w y + t • gramPolar w v y + t ^ 2 • gramEnd v y := by
  simp only [gramEnd_apply, gramPolar, star_add, star_smul', add_mul, mul_add, smul_mul_assoc',
    mul_smul_comm']
  module

/-- A finite sum of squared lengths along a quadratic curve is a quartic polynomial with the stated
constant and linear coefficients. -/
theorem sum_normSq_line {ι : Type*} [Fintype ι] (A B C : ι → Tower ℝ k) :
    ∃ c d f : ℝ, ∀ t : ℝ, ∑ i, dot k (A i + t • B i + t ^ 2 • C i) (A i + t • B i + t ^ 2 • C i) =
      ∑ i, dot k (A i) (A i) + t * (2 * ∑ i, dot k (A i) (B i)) + t ^ 2 * c + t ^ 3 * d +
        t ^ 4 * f := by
  refine ⟨∑ i, (dot k (B i) (B i) + 2 * dot k (A i) (C i)), ∑ i, 2 * dot k (B i) (C i),
    ∑ i, dot k (C i) (C i), fun t => ?_⟩
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_comm k (B i) (A i),
    dot_comm k (C i) (A i), dot_comm k (C i) (B i)]
  ring

/-- Two quartic polynomials that agree everywhere have the same linear coefficient. -/
theorem linear_coeff_unique {a b c d f a' b' c' d' f' : ℝ}
    (h : ∀ t : ℝ, a + t * b + t ^ 2 * c + t ^ 3 * d + t ^ 4 * f =
      a' + t * b' + t ^ 2 * c' + t ^ 3 * d' + t ^ 4 * f') : b = b' := by
  linarith [h 1, h (-1), h 2, h (-2)]

/-- The first variation of the moment at `w` along `v`. -/
noncomputable def variation (w v : Tower ℝ k) : ℝ :=
  2 * ∑ i, dot k (gramEnd w (e ℝ k i)) (gramPolar w v (e ℝ k i))

theorem moment_line (w v : Tower ℝ k) :
    ∃ c d f : ℝ, ∀ t : ℝ, moment (w + t • v) =
      moment w + t * variation w v + t ^ 2 * c + t ^ 3 * d + t ^ 4 * f := by
  obtain ⟨c, d, f, h⟩ := sum_normSq_line (fun i => gramEnd w (e ℝ k i))
    (fun i => gramPolar w v (e ℝ k i)) (fun i => gramEnd v (e ℝ k i))
  refine ⟨c, d, f, fun t => ?_⟩
  rw [moment_eq, moment_eq, variation, ← h t]
  simp only [gramEnd_line]

theorem variation_add (w u v : Tower ℝ k) :
    variation w (u + v) = variation w u + variation w v := by
  simp only [variation, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dot_add_right]
  congr 1
  simp only [gramPolar, star_add, add_mul, mul_add]
  abel

theorem variation_eq_of_line {w v : Tower ℝ k} {b : ℝ}
    (h : ∃ c d f : ℝ, ∀ t : ℝ, moment (w + t • v) =
      moment w + t * b + t ^ 2 * c + t ^ 3 * d + t ^ 4 * f) : variation w v = b := by
  obtain ⟨c, d, f, h⟩ := h
  obtain ⟨c', d', f', h'⟩ := moment_line w v
  exact linear_coeff_unique fun t => (h' t).symm.trans (h t)

/-- The first variation of a pure pair along a pure pair. -/
theorem variation_pair {p q a b : Tower ℝ k} (hp : star p = -p) (hq : star q = -q)
    (ha : star a = -a) (hb : star b = -b) :
    variation (mk p q) (mk a b) =
      4 * (∑ i, dot k (gramEnd p (e ℝ k i) + gramEnd q (e ℝ k i))
          (gramPolar p a (e ℝ k i) + gramPolar q b (e ℝ k i)) +
        ∑ i, dot k (associator p (e ℝ k i) q)
          (associator a (e ℝ k i) q + associator p (e ℝ k i) b)) := by
  apply variation_eq_of_line
  obtain ⟨c, d, f, h⟩ := sum_normSq_line (fun i => gramEnd p (e ℝ k i) + gramEnd q (e ℝ k i))
    (fun i => gramPolar p a (e ℝ k i) + gramPolar q b (e ℝ k i))
    (fun i => gramEnd a (e ℝ k i) + gramEnd b (e ℝ k i))
  obtain ⟨c', d', f', h'⟩ := sum_normSq_line (fun i => associator p (e ℝ k i) q)
    (fun i => associator a (e ℝ k i) q + associator p (e ℝ k i) b)
    (fun i => associator a (e ℝ k i) b)
  refine ⟨2 * (c + c'), 2 * (d + d'), 2 * (f + f'), fun t => ?_⟩
  have hs {u v : Tower ℝ k} (hu : star u = -u) (hv : star v = -v) :
      star (u + t • v) = -(u + t • v) := by
    rw [star_add, star_smul', hu, hv, smul_neg, neg_add]
  have g (i : BitVec k) : gramEnd (p + t • a) (e ℝ k i) + gramEnd (q + t • b) (e ℝ k i) =
      gramEnd p (e ℝ k i) + gramEnd q (e ℝ k i) +
        t • (gramPolar p a (e ℝ k i) + gramPolar q b (e ℝ k i)) +
        t ^ 2 • (gramEnd a (e ℝ k i) + gramEnd b (e ℝ k i)) := by
    rw [gramEnd_line, gramEnd_line]
    module
  have g' (i : BitVec k) : associator (p + t • a) (e ℝ k i) (q + t • b) =
      associator p (e ℝ k i) q + t • (associator a (e ℝ k i) q + associator p (e ℝ k i) b) +
        t ^ 2 • associator a (e ℝ k i) b := by
    simp only [associator, add_mul, mul_add, smul_mul_assoc', mul_smul_comm']
    module
  rw [smul_mk, add_mk, moment_pair (hs hp ha) (hs hq hb), moment_pair hp hq]
  simp only [g, g']
  rw [h t, h' t]
  ring

/-- Expansion of a vector in the orthonormal basis, paired through the associator. -/
theorem sum_dot_mul_dot_assoc (p q z y : Tower ℝ k) :
    ∑ i, dot k (e ℝ k i) z * dot k (associator p (e ℝ k i) q) y = dot k (associator p z q) y := by
  let T : Tower ℝ k →ₗ[ℝ] Tower ℝ k :=
    { toFun := fun u => associator p u q
      map_add' := fun u v => by simp only [associator, add_mul, mul_add]; abel
      map_smul' := fun r u => by
        simp only [associator, smul_mul_assoc', mul_smul_comm', RingHom.id_apply, smul_sub] }
  have hs (s : Finset (BitVec k)) (g : BitVec k → Tower ℝ k) :
      dot k (∑ i ∈ s, g i) y = ∑ i ∈ s, dot k (g i) y := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, dot_zero_left]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dot_add_left, ih]
  change _ = dot k (T z) y
  rw [map_eq_sum_dot_e_smul T z, hs]
  exact Finset.sum_congr rfl fun i _ => by rw [dot_smul_left, dot_comm k z]; rfl

/-! ### The transverse directions -/

theorem Perp.gramPolar_J {x : Tower ℝ (k + 1)} (hx : Perp x) (y : Tower ℝ (k + 1)) :
    gramPolar x (J k) y = 0 := by
  rw [gramPolar, hx.star_eq, star_J, neg_mul, neg_mul, hx.anti]
  abel

theorem Perp.gramPolar_lift {x v : Tower ℝ (k + 1)} (hx : Perp x) (hv : Perp v)
    (y : Tower ℝ (k + 1)) : gramPolar (J k * x) (J k * v) y = gramPolar x v y := by
  have h1 := gramEnd_line x v y 1
  have h2 := gramEnd_line (J k * x) (J k * v) y 1
  rw [one_smul, ← mul_add, (hx.add hv).gramEnd_lift, hx.gramEnd_lift, hv.gramEnd_lift] at h2
  rw [one_smul] at h1
  simp only [one_smul, one_pow] at h1 h2
  exact (add_left_cancel (add_right_cancel (h1.symm.trans h2))).symm

theorem gramPolar_smul (w v y : Tower ℝ k) (r : ℝ) :
    gramPolar w (r • v) y = r • gramPolar w v y := by
  simp only [gramPolar, star_smul', smul_mul_assoc', mul_smul_comm', smul_add]

theorem gramPolar_neg (w v y : Tower ℝ k) : gramPolar w (-v) y = -gramPolar w v y := by
  simp only [gramPolar, star_neg, neg_mul, mul_neg]
  abel

theorem Perp.assoc_J_lift {x : Tower ℝ (k + 1)} (hx : Perp x) (y : Tower ℝ (k + 1)) :
    associator (J k) y (J k * x) = (2 : ℝ) • (x * y - dot _ y 1 • x + dot _ y (J k) • (J k * x) +
      dot _ y x • (1 : Tower ℝ (k + 1)) - dot _ y (J k * x) • J k) := by
  have h1 : dot _ (J k * y) (J k) = dot _ y 1 := by
    rw [dot_J_mul_left, J_mul_J, dot_neg_right, neg_neg]
  rw [associator, hx.mul_lift (J k * y), hx.mul_lift y, h1, dot_J_mul_left y x, hx.anti]
  simp only [mul_add, mul_sub, mul_smul_comm', J_mul_J, J_mul_J_mul, mul_neg]
  module

theorem Perp.assoc_mid_J {x : Tower ℝ (k + 1)} (hx : Perp x) (y : Tower ℝ (k + 1)) :
    associator x y (J k) = (2 : ℝ) • (-(J k * (x * y)) + dot _ (x * y) 1 • J k -
      dot _ (x * y) (J k) • (1 : Tower ℝ (k + 1)) + dot _ y 1 • (J k * x) +
      dot _ y (J k) • x) := by
  rw [associator, mul_right_eq re_J (x * y), mul_right_eq re_J y]
  simp only [mul_add, mul_sub, mul_smul_comm', mul_neg, hx.anti, hx.mul_J, mul_one]
  module

/-- The first variation of the associator along `(v, -J v)` has finite rank. -/
theorem Perp.assoc_transverse {x v : Tower ℝ (k + 1)} (hx : Perp x) (hv : Perp v)
    (y : Tower ℝ (k + 1)) :
    associator v y (J k * x) + associator x y (-(J k * v)) =
      (2 : ℝ) • (dot _ (x * y) (J k) • v - dot _ (v * y) (J k) • x +
        (dot _ (v * y) x - dot _ (x * y) v) • J k + dot _ y (J k) • (v * x - x * v) +
        dot _ y x • (J k * v) - dot _ y v • (J k * x)) := by
  have h : associator x y (-(J k * v)) = -associator x y (J k * v) := by
    simp only [associator, mul_neg]
    abel
  rw [h, associator, associator, hx.mul_lift (v * y), hx.mul_lift y, hv.mul_lift (x * y),
    hv.mul_lift y]
  simp only [mul_add, mul_sub, mul_smul_comm', hx.anti, hv.anti, hx.mul_J, hv.mul_J]
  module

/-- The associator `(x, e, J x)` vanishes for `e` in `span (1, J, x, J x)`. -/
theorem Perp.associator_span {x : Tower ℝ (k + 1)} (hx : Perp x) :
    associator x 1 (J k * x) = 0 ∧ associator x (J k) (J k * x) = 0 ∧
      associator x x (J k * x) = 0 ∧ associator x (J k * x) (J k * x) = 0 := by
  refine ⟨associator_one_mid _ _, ?_, ?_, ?_⟩
  · rw [hx.assoc_lift, hx.mul_J, dot_comm _ (J k) 1, dot_one_J, dot_J_J, dot_comm _ (J k) x,
      hx.unit, dot_comm _ (J k) (J k * x), hx.lift.unit]
    simp only [mul_neg, hx.anti, hx.mul_self, mul_smul_comm', mul_one, J_mul_J, smul_neg, neg_neg]
    module
  · rw [hx.assoc_lift, hx.mul_self, hx.one, hx.unit, dot_self_lift]
    simp only [mul_neg, mul_smul_comm', mul_one]
    module
  · rw [hx.assoc_lift, hx.anti x, hx.mul_self]
    simp only [mul_neg, mul_smul_comm', mul_one, hx.lift.one, hx.lift.unit, jdot,
      dot_comm _ (J k * x) x, dot_self_lift, hx.mul_J, J_mul_J_mul]
    module

/-- The variation of the moment at the lift vanishes along `(v, -J v)`. -/
theorem Perp.variation_transverse {x v : Tower ℝ (k + 1)} (hx : Perp x) (hv : Perp v) :
    variation (mk x (J k * x)) (mk v (-(J k * v))) = 0 := by
  rw [variation_pair hx.star_eq hx.lift.star_eq hv.star_eq hv.lift.neg.star_eq]
  have h1 (i : BitVec (k + 1)) : gramPolar x v (e ℝ (k + 1) i) +
      gramPolar (J k * x) (-(J k * v)) (e ℝ (k + 1) i) = 0 := by
    rw [gramPolar_neg, hx.gramPolar_lift hv, add_neg_cancel]
  have h2 (i : BitVec (k + 1)) :
      dot _ (associator x (e ℝ (k + 1) i) (J k * x)) (associator v (e ℝ (k + 1) i) (J k * x) +
        associator x (e ℝ (k + 1) i) (-(J k * v))) =
      2 * (dot _ (e ℝ (k + 1) i) (J k * x) *
          dot _ (associator x (e ℝ (k + 1) i) (J k * x)) v +
        dot _ (e ℝ (k + 1) i) (J k) *
          dot _ (associator x (e ℝ (k + 1) i) (J k * x)) (v * x - x * v) +
        dot _ (e ℝ (k + 1) i) x * dot _ (associator x (e ℝ (k + 1) i) (J k * x)) (J k * v)) := by
    have h3 : dot _ (x * e ℝ (k + 1) i) (J k) = dot _ (e ℝ (k + 1) i) (J k * x) := by
      rw [hx.dot_left, hx.mul_J, dot_neg_right, neg_neg]
    rw [hx.assoc_transverse hv, h3]
    simp only [dot_add_right, dot_sub_right, dot_smul_right, hx.assoc_lift_J,
      hx.assoc_lift_self, hx.assoc_lift_lift]
    ring
  obtain ⟨-, z2, z3, z1⟩ := hx.associator_span
  simp only [h1, h2, dot_zero_right, Finset.sum_const_zero, zero_add]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dot_mul_dot_assoc,
    sum_dot_mul_dot_assoc, sum_dot_mul_dot_assoc, z1, z2, z3]
  simp only [dot_zero_left, add_zero, mul_zero]

/-- The variation of the moment at the lift vanishes along `J` in either half. -/
theorem Perp.variation_J {x : Tower ℝ (k + 1)} (hx : Perp x) (r s : ℝ) :
    variation (mk x (J k * x)) (mk (r • J k) (s • J k)) = 0 := by
  have hJ (r : ℝ) : star (r • J k) = -(r • J k) := by rw [star_smul', star_J, smul_neg]
  rw [variation_pair hx.star_eq hx.lift.star_eq (hJ r) (hJ s)]
  have h2 (i : BitVec (k + 1)) :
      dot _ (associator x (e ℝ (k + 1) i) (J k * x))
        (associator (r • J k) (e ℝ (k + 1) i) (J k * x) +
        associator x (e ℝ (k + 1) i) (s • J k)) = 0 := by
    have h3 : associator (r • J k) (e ℝ (k + 1) i) (J k * x) =
        r • associator (J k) (e ℝ (k + 1) i) (J k * x) := by
      simp only [associator, smul_mul_assoc', smul_sub]
    have h4 : associator x (e ℝ (k + 1) i) (s • J k) = s • associator x (e ℝ (k + 1) i) (J k) := by
      simp only [associator, mul_smul_comm', smul_sub]
    rw [h3, h4, hx.assoc_J_lift, hx.assoc_mid_J]
    simp only [dot_add_right, dot_sub_right, dot_smul_right, dot_neg_right, hx.assoc_lift_J,
      hx.assoc_lift_self, hx.assoc_lift_lift, hx.assoc_lift_one, hx.assoc_lift_mul,
      hx.assoc_lift_J_mul]
    ring
  simp only [gramPolar_smul, hx.gramPolar_J, hx.lift.gramPolar_J, h2, smul_zero, add_zero,
    dot_zero_right, Finset.sum_const_zero, mul_zero]

/-! ### The normalized moment, its stationary points and its curvature -/

/-- The degree-zero ratio `moment x / |x| ^ 4`. -/
noncomputable def ratio (x : Tower ℝ k) : ℝ := moment x / dot k x x ^ 2

/-- Every directional derivative of the ratio vanishes. -/
def Stationary (x : Tower ℝ k) : Prop :=
  ∀ v : Tower ℝ k, HasDerivAt (fun t : ℝ => ratio (x + t • v)) 0 0

/-- The second derivative of the ratio at `x` along the line in the direction `v`. -/
noncomputable def curvature (x v : Tower ℝ k) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => ratio (x + t • v)) 0

theorem normSq_nonneg (x : Tower ℝ k) : 0 ≤ dot k x x :=
  dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) k x

theorem normSq_line (w v : Tower ℝ k) (t : ℝ) :
    dot k (w + t • v) (w + t • v) = dot k w w + t * (2 * dot k w v) + t ^ 2 * dot k v v := by
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_comm k v w]
  ring

theorem hasDerivAt_quartic (a b c d f : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c + t ^ 3 * d + t ^ 4 * f) b 0 := by
  have h := (((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const c)).add
    (((hasDerivAt_id' (0 : ℝ)).pow 3).mul_const d)).add
    (((hasDerivAt_id' (0 : ℝ)).pow 4).mul_const f)
  convert! h using 1
  norm_num

/-- The ratio along a line as a quotient of polynomials. -/
theorem ratio_line (w v : Tower ℝ k) : ∃ c d f : ℝ, ∀ t : ℝ, ratio (w + t • v) =
    (moment w + t * variation w v + t ^ 2 * c + t ^ 3 * d + t ^ 4 * f) /
      (dot k w w + t * (2 * dot k w v) + t ^ 2 * dot k v v) ^ 2 := by
  obtain ⟨c, d, f, h⟩ := moment_line w v
  exact ⟨c, d, f, fun t => by rw [ratio, h, normSq_line]⟩

theorem hasDerivAt_ratio {w : Tower ℝ k} (hw : dot k w w ≠ 0) (v : Tower ℝ k) :
    HasDerivAt (fun t : ℝ => ratio (w + t • v))
      ((dot k w w * variation w v - 4 * moment w * dot k w v) / dot k w w ^ 3) 0 := by
  obtain ⟨c, d, f, h⟩ := ratio_line w v
  have hn := hasDerivAt_quartic (moment w) (variation w v) c d f
  have hd : HasDerivAt (fun t : ℝ => dot k w w + t * (2 * dot k w v) + t ^ 2 * dot k v v)
      (2 * dot k w v) 0 := by
    simpa only [mul_zero, add_zero] using
      hasDerivAt_quartic (dot k w w) (2 * dot k w v) (dot k v v) 0 0
  have hq := hn.div (hd.pow 2) (by simpa using hw)
  simp only [h]
  convert! hq using 1
  simp only [Pi.pow_apply, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  field_simp
  push_cast
  ring

theorem stationary_iff {w : Tower ℝ k} (hw : dot k w w ≠ 0) :
    Stationary w ↔ ∀ v, dot k w w * variation w v = 4 * moment w * dot k w v := by
  refine forall_congr' fun v => ?_
  constructor
  · intro h
    have h0 := (hasDerivAt_ratio hw v).unique h
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 3 hw)] at h0
    linarith
  · intro h
    have h0 := hasDerivAt_ratio hw v
    rwa [h, sub_self, zero_div] at h0

theorem contDiffAt_ratio {w : Tower ℝ k} (hw : dot k w w ≠ 0) (v : Tower ℝ k) :
    ContDiffAt ℝ 2 (fun t : ℝ => ratio (w + t • v)) 0 := by
  obtain ⟨c, d, f, h⟩ := ratio_line w v
  simp only [h]
  refine ContDiffAt.div (by fun_prop) (by fun_prop) ?_
  simpa using hw

/-! ### The complex line -/

/-- The trace of the Gram operator. -/
theorem sum_dot_gramEnd (x : Tower ℝ k) :
    ∑ i, dot k (gramEnd x (e ℝ k i)) (e ℝ k i) = 2 ^ k * dot k x x := by
  rw [← trace_transpose_mul_toMatrix_mulLeft x]
  exact Finset.sum_congr rfl fun i _ => (ge x i i).symm

theorem sum_dot_basis (k : ℕ) : ∑ i, dot k (e ℝ k i) (e ℝ k i) = 2 ^ k := by
  simp only [dot_e_e, ↓reduceIte, Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-- The ratio is at least the dimension. -/
theorem moment_ge (x : Tower ℝ k) : 2 ^ k * dot k x x ^ 2 ≤ moment x := by
  have h : 0 ≤ ∑ i, dot k (gramEnd x (e ℝ k i) - dot k x x • e ℝ k i)
      (gramEnd x (e ℝ k i) - dot k x x • e ℝ k i) :=
    Finset.sum_nonneg fun i _ => normSq_nonneg _
  have h' (i : BitVec k) : dot k (gramEnd x (e ℝ k i) - dot k x x • e ℝ k i)
      (gramEnd x (e ℝ k i) - dot k x x • e ℝ k i) =
      dot k (gramEnd x (e ℝ k i)) (gramEnd x (e ℝ k i)) -
        2 * dot k x x * dot k (gramEnd x (e ℝ k i)) (e ℝ k i) +
        dot k x x ^ 2 * dot k (e ℝ k i) (e ℝ k i) := by
    simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
      dot_comm k (e ℝ k i) (gramEnd x (e ℝ k i))]
    ring
  simp only [h', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_dot_gramEnd, sum_dot_basis, ← moment_eq] at h
  linarith

theorem Perp.moment_add_cs {x : Tower ℝ (k + 1)} (hx : Perp x) (r s : ℝ) :
    moment (x + cs r s) = moment x + 2 * 2 ^ (k + 1) * dot _ x x * (r ^ 2 + s ^ 2) +
      2 ^ (k + 1) * (r ^ 2 + s ^ 2) ^ 2 := by
  obtain ⟨p, q, rfl, hp, hq⟩ := hx.halves
  have h (i : BitVec (k + 1)) : dot _ (gramEnd (mk p q + cs r s) (e ℝ (k + 1) i))
      (gramEnd (mk p q + cs r s) (e ℝ (k + 1) i)) =
      dot _ (gramEnd (mk p q) (e ℝ (k + 1) i)) (gramEnd (mk p q) (e ℝ (k + 1) i)) +
        2 * (r ^ 2 + s ^ 2) * dot _ (gramEnd (mk p q) (e ℝ (k + 1) i)) (e ℝ (k + 1) i) +
        (r ^ 2 + s ^ 2) ^ 2 * dot _ (e ℝ (k + 1) i) (e ℝ (k + 1) i) := by
    rw [gramEnd_add_cs (star_eq_neg_of_re_eq_zero hp) (star_eq_neg_of_re_eq_zero hq)]
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
      dot_comm _ (e ℝ (k + 1) i) (gramEnd (mk p q) (e ℝ (k + 1) i))]
    ring
  rw [moment_eq, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_dot_gramEnd, sum_dot_basis,
    ← moment_eq]
  ring

theorem Perp.dot_cs {x : Tower ℝ (k + 1)} (hx : Perp x) (r s : ℝ) : dot _ x (cs r s) = 0 := by
  rw [cs, dot_add_right, dot_smul_right, dot_smul_right, hx.one, hx.unit, mul_zero, mul_zero,
    add_zero]

theorem dot_cs_cs (r s : ℝ) :
    dot (k + 1) (cs r s) (cs r s) = r ^ 2 + s ^ 2 := by
  simp only [cs, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_one_one,
    dot_one_J, dot_comm _ (J k) 1, dot_J_J]
  ring

theorem Perp.normSq_add_cs {x : Tower ℝ (k + 1)} (hx : Perp x) (r s : ℝ) :
    dot _ (x + cs r s) (x + cs r s) = dot _ x x + (r ^ 2 + s ^ 2) := by
  rw [dot_add_right, dot_add_left, dot_add_left, dot_comm _ (cs r s) x, hx.dot_cs, dot_cs_cs]
  ring

theorem smul_cs (t r s : ℝ) : t • (cs r s : Tower ℝ (k + 1)) = cs (t * r) (t * s) := by
  simp only [cs, smul_add, smul_smul]

/-- Every element splits into a vector orthogonal to the complex line and one on it. -/
theorem exists_perp_add_cs (v : Tower ℝ (k + 1)) :
    ∃ (x : Tower ℝ (k + 1)) (r s : ℝ), Perp x ∧ v = x + cs r s := by
  refine ⟨v - cs (dot _ v 1) (dot _ v (J k)), dot _ v 1, dot _ v (J k), ⟨?_, ?_⟩, by abel⟩
  · simp only [cs, dot_sub_left, dot_add_left, dot_smul_left, dot_one_one, dot_comm _ (J k) 1,
      dot_one_J]
    ring
  · simp only [cs, dot_sub_left, dot_add_left, dot_smul_left, dot_one_J, dot_J_J]
    ring

/-- A stationary point whose ratio exceeds the dimension is orthogonal to `1` and `J`. -/
theorem Stationary.perp {w : Tower ℝ (k + 1)} (hs : Stationary w)
    (hd : (2 : ℝ) ^ (k + 1) < ratio w) : Perp w := by
  have hw : dot _ w w ≠ 0 := by
    intro h
    rw [ratio, h, zero_pow two_ne_zero, div_zero] at hd
    exact absurd hd (not_lt.mpr (by positivity))
  obtain ⟨x, r, s, hx, rfl⟩ := exists_perp_add_cs w
  have hdot : dot _ (x + cs r s) (cs r s) = r ^ 2 + s ^ 2 := by
    rw [dot_add_left, hx.dot_cs, dot_cs_cs, zero_add]
  have hnorm := hx.normSq_add_cs r s
  have hv : variation (x + cs r s) (cs r s) =
      4 * 2 ^ (k + 1) * (r ^ 2 + s ^ 2) * (dot _ x x + (r ^ 2 + s ^ 2)) := by
    apply variation_eq_of_line
    refine ⟨2 * 2 ^ (k + 1) * dot _ x x * (r ^ 2 + s ^ 2) + 6 * 2 ^ (k + 1) * (r ^ 2 + s ^ 2) ^ 2,
      4 * 2 ^ (k + 1) * (r ^ 2 + s ^ 2) ^ 2, 2 ^ (k + 1) * (r ^ 2 + s ^ 2) ^ 2, fun t => ?_⟩
    rw [add_assoc, smul_cs, show (cs r s + cs (t * r) (t * s) : Tower ℝ (k + 1)) =
      cs (r + t * r) (s + t * s) by simp only [cs]; module, hx.moment_add_cs, hx.moment_add_cs]
    ring
  have h := (stationary_iff hw).mp hs (cs r s)
  rw [hv, hdot] at h
  have hz : r ^ 2 + s ^ 2 = 0 := by
    by_contra hne
    have h1 : moment (x + cs r s) =
        2 ^ (k + 1) * dot _ (x + cs r s) (x + cs r s) ^ 2 := by
      apply mul_right_cancel₀ hne
      rw [hnorm] at h ⊢
      linarith
    rw [ratio, h1, mul_div_assoc, div_self (pow_ne_zero 2 hw), mul_one] at hd
    exact lt_irrefl _ hd
  have hr : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
  have hs' : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
  rw [hr, hs', cs, zero_smul, zero_smul, add_zero, add_zero]
  exact hx

/-! ### The lift of a stationary point -/

/-- The value identity `R (x, J x) = 4 R x - 8`. -/
theorem Perp.ratio_lift {x : Tower ℝ (k + 1)} (hx : Perp x) (h0 : x ≠ 0) :
    ratio (mk x (J k * x)) = 4 * ratio x - 8 := by
  have hu : dot _ x x ≠ 0 := fun h =>
    h0 (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) h)
  rw [ratio, ratio, hx.moment_lift, dot_mk, jdot]
  field_simp
  ring

theorem Perp.perp_mk {x y : Tower ℝ (k + 1)} (hx : Perp x) (hy : Perp y) :
    Perp (mk x y) :=
  ⟨by rw [one_eq_mk, dot_mk, hx.one, dot_zero_right, add_zero],
    by rw [dot_mk, hy.one, dot_zero_right, add_zero]⟩

theorem Perp.variation_cs {x : Tower ℝ (k + 1)} (hx : Perp x) (r s : ℝ) :
    variation x (cs r s) = 0 := by
  apply variation_eq_of_line
  refine ⟨2 * 2 ^ (k + 1) * dot _ x x * (r ^ 2 + s ^ 2), 0, 2 ^ (k + 1) * (r ^ 2 + s ^ 2) ^ 2,
    fun t => ?_⟩
  rw [smul_cs, hx.moment_add_cs]
  ring

theorem lift_line (x v : Tower ℝ (k + 1)) (t : ℝ) :
    mk x (J k * x) + t • mk v (J k * v) = mk (x + t • v) (J k * (x + t • v)) := by
  rw [smul_mk, add_mk, mul_add, mul_smul_comm']

theorem Perp.variation_lift {x v : Tower ℝ (k + 1)} (hx : Perp x) (hv : Perp v) :
    variation (mk x (J k * x)) (mk v (J k * v)) =
      16 * variation x v - 128 * dot _ x x * dot _ x v := by
  apply variation_eq_of_line
  obtain ⟨c, d, f, h⟩ := moment_line x v
  refine ⟨16 * c - 32 * (4 * dot _ x v ^ 2 + 2 * dot _ x x * dot _ v v),
    16 * d - 32 * (4 * dot _ x v * dot _ v v), 16 * f - 32 * dot _ v v ^ 2, fun t => ?_⟩
  rw [lift_line, (hx.add (hv.smul t)).moment_lift, h, normSq_line, hx.moment_lift]
  ring

/-- The lift of a stationary point orthogonal to the complex line is stationary. -/
theorem Perp.stationary_lift {x : Tower ℝ (k + 1)} (hx : Perp x) (h0 : x ≠ 0)
    (hs : Stationary x) : Stationary (mk x (J k * x)) := by
  have hu : dot _ x x ≠ 0 := fun h =>
    h0 (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) h)
  have hU : dot _ (mk x (J k * x)) (mk x (J k * x)) = 2 * dot _ x x := by
    rw [dot_mk, jdot]
    ring
  rw [stationary_iff (by rw [hU]; exact mul_ne_zero two_ne_zero hu)]
  intro v
  obtain ⟨a, b, rfl⟩ : ∃ a b : Tower ℝ (k + 1), v = mk a b := ⟨_, _, rfl⟩
  obtain ⟨a, r, r', ha, rfl⟩ := exists_perp_add_cs a
  obtain ⟨b, s, s', hb, rfl⟩ := exists_perp_add_cs b
  let m := (1 / 2 : ℝ) • (a - J k * b)
  let n := (1 / 2 : ℝ) • (a + J k * b)
  have hm : Perp m := by
    simpa only [m, sub_eq_add_neg] using (ha.add hb.lift.neg).smul (1 / 2)
  have hn : Perp n := (ha.add hb.lift).smul (1 / 2)
  have hsplit : mk (a + cs r r') (b + cs s s') = cs r s + mk (r' • J k) (s' • J k) +
      mk m (J k * m) + mk n (-(J k * n)) := by
    simp only [cs, m, n, one_eq_mk (k := k + 1), smul_mk, add_mk, smul_zero, add_zero, zero_add,
      mk_inj, mul_smul_comm', mul_add, mul_sub, J_mul_J_mul]
    constructor <;> module
  have hdot : dot _ (mk x (J k * x)) (mk (a + cs r r') (b + cs s s')) = 2 * dot _ x m := by
    simp only [dot_mk, dot_add_right, hx.dot_cs, hx.lift.dot_cs, m, dot_smul_right,
      dot_sub_right, dot_J_mul_left]
    ring
  have hst := (stationary_iff hu).mp hs m
  rw [hdot, hsplit, variation_add, variation_add, variation_add,
    (hx.perp_mk hx.lift).variation_cs, hx.variation_J, hx.variation_lift hm,
    hx.variation_transverse hn, hU, hx.moment_lift]
  linear_combination 32 * hst

/-! ### The curvature signs -/

/-- Two functions that touch at `0` with one below the other have ordered second derivatives. -/
theorem iteratedDeriv_two_le {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (h0 : f 0 = g 0) (h : ∀ᶠ t in nhds 0, f t ≤ g t) :
    iteratedDeriv 2 f 0 ≤ iteratedDeriv 2 g 0 := by
  by_contra hlt
  have hsub : iteratedDeriv 2 (fun t => g t - f t) 0 < 0 := by
    rw [iteratedDeriv_fun_sub hg hf]
    linarith
  have hmin : IsLocalMin (fun t => g t - f t) 0 := by
    filter_upwards [h] with t ht
    linarith
  have hd := hmin.deriv_eq_zero
  have hdd : deriv (deriv fun t => g t - f t) 0 < 0 := by
    simpa only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq] using hsub
  have hmax := isLocalMax_of_deriv_deriv_neg hdd hd (hg.sub hf).continuousAt
  have hc : (fun t => g t - f t) =ᶠ[nhds 0] fun _ => g 0 - f 0 := by
    filter_upwards [hmin, hmax] with t h1 h2
    exact le_antisymm h2 h1
  rw [hc.iteratedDeriv_eq 2] at hsub
  simp only [iteratedDeriv_const, OfNat.ofNat_ne_zero, ↓reduceIte, lt_self_iff_false] at hsub

theorem eventually_normSq_ne {x : Tower ℝ k} (h0 : dot k x x ≠ 0) (v : Tower ℝ k) :
    ∀ᶠ t in nhds (0 : ℝ), dot k (x + t • v) (x + t • v) ≠ 0 := by
  have hc : ContinuousAt (fun t : ℝ => dot k (x + t • v) (x + t • v)) 0 := by
    simp only [normSq_line]
    fun_prop
  exact hc.eventually_ne (by simpa using h0)

/-- Adding a component on the complex line does not raise the ratio. -/
theorem Perp.ratio_add_cs_le {x : Tower ℝ (k + 1)} (hx : Perp x) (h0 : dot _ x x ≠ 0) (r s : ℝ) :
    ratio (x + cs r s) ≤ ratio x := by
  have hn := hx.normSq_add_cs r s
  have hu : 0 < dot _ x x := lt_of_le_of_ne (normSq_nonneg x) h0.symm
  have hσ : 0 ≤ r ^ 2 + s ^ 2 := by positivity
  have hm := moment_ge x
  rw [ratio, ratio, hn, hx.moment_add_cs, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ 2 * dot _ x x * (r ^ 2 + s ^ 2) + (r ^ 2 + s ^ 2) ^ 2)]

/-- Projection off the complex line does not lower the curvature. -/
theorem Perp.curvature_add_cs_le {x v : Tower ℝ (k + 1)} (hx : Perp x) (h0 : dot _ x x ≠ 0)
    (hv : Perp v) (r s : ℝ) : curvature x (v + cs r s) ≤ curvature x v := by
  refine iteratedDeriv_two_le (contDiffAt_ratio h0 _) (contDiffAt_ratio h0 _) (by simp) ?_
  filter_upwards [eventually_normSq_ne h0 v] with t ht
  rw [smul_add, smul_cs, ← add_assoc]
  exact (hx.add (hv.smul t)).ratio_add_cs_le ht _ _

/-- The lift multiplies the curvature by four along lifted directions. -/
theorem Perp.curvature_lift {x v : Tower ℝ (k + 1)} (hx : Perp x) (h0 : dot _ x x ≠ 0)
    (hv : Perp v) :
    curvature (mk x (J k * x)) (mk v (J k * v)) = 4 * curvature x v := by
  have h : (fun t : ℝ => ratio (mk x (J k * x) + t • mk v (J k * v))) =ᶠ[nhds 0]
      fun t => 4 * ratio (x + t • v) - 8 := by
    filter_upwards [eventually_normSq_ne h0 v] with t ht
    rw [lift_line, (hx.add (hv.smul t)).ratio_lift]
    intro hz
    exact ht (by rw [hz, dot_zero_left])
  rw [curvature, h.iteratedDeriv_eq 2, curvature]
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq, deriv_sub_const_fun, deriv_const_mul_field']

/-- Above the dimension the ratio curves downward along `1`. -/
theorem Perp.curvature_one {x : Tower ℝ (k + 1)} (hx : Perp x) (h0 : dot _ x x ≠ 0) :
    curvature x 1 = -4 * (moment x - 2 ^ (k + 1) * dot _ x x ^ 2) / dot _ x x ^ 3 := by
  have hu : 0 < dot _ x x := lt_of_le_of_ne (normSq_nonneg x) h0.symm
  set u := dot _ x x with hudef
  set K := moment x - 2 ^ (k + 1) * u ^ 2 with hK
  have hf (t : ℝ) : ratio (x + t • (1 : Tower ℝ (k + 1))) =
      2 ^ (k + 1) + K / (u + t ^ 2) ^ 2 := by
    have h1 : t • (1 : Tower ℝ (k + 1)) = cs t 0 := by rw [cs, zero_smul, add_zero]
    have hn : dot _ (x + cs t 0) (x + cs t 0) = u + t ^ 2 := by
      rw [hx.normSq_add_cs, ← hudef]
      ring
    have hne : u + t ^ 2 ≠ 0 := by positivity
    rw [h1, ratio, hn, hx.moment_add_cs, hK, ← hudef]
    field_simp
    ring
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => u + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).const_add u
  have h1 : deriv (fun t : ℝ => ratio (x + t • (1 : Tower ℝ (k + 1)))) =
      fun t => -4 * K * t / (u + t ^ 2) ^ 3 := by
    funext t
    have hne : u + t ^ 2 ≠ 0 := by positivity
    have h := ((hasDerivAt_const t K).div ((hd t).pow 2) (pow_ne_zero 2 hne)).const_add
      ((2 : ℝ) ^ (k + 1))
    simp only [hf]
    refine (h.congr_deriv ?_).deriv
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h2 : HasDerivAt (fun t : ℝ => -4 * K * t / (u + t ^ 2) ^ 3) (-4 * K / u ^ 3) 0 := by
    have hne : u + (0 : ℝ) ^ 2 ≠ 0 := by positivity
    have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (-4 * K)).div ((hd 0).pow 3)
      (pow_ne_zero 3 hne)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [curvature, iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1]
  exact h2.deriv

/-- A direction of negative curvature puts the ratio above the dimension. -/
theorem lt_ratio_of_curvature_neg {x v : Tower ℝ k} (h0 : dot k x x ≠ 0)
    (hv : curvature x v < 0) : (2 : ℝ) ^ k < ratio x := by
  have hge {y : Tower ℝ k} (hy : dot k y y ≠ 0) : (2 : ℝ) ^ k ≤ ratio y := by
    have hu : 0 < dot k y y ^ 2 := by positivity
    rw [ratio, le_div_iff₀ hu]
    exact moment_ge y
  refine lt_of_le_of_ne (hge h0) fun he => absurd hv (not_lt.mpr ?_)
  have h := iteratedDeriv_two_le (f := fun _ => ratio x) contDiffAt_const (contDiffAt_ratio h0 v)
    (by simp) (by
      filter_upwards [eventually_normSq_ne h0 v] with t ht
      rw [← he]
      exact hge ht)
  rw [curvature]
  simpa only [iteratedDeriv_const, OfNat.ofNat_ne_zero, ↓reduceIte] using h

/-- Row A5-757 of the findings ledger of gororoba-quantum: a stationary point whose ratio exceeds
the dimension `2 ^ (k + 1)` is orthogonal to `1` and to the newest unit `J`, its lift `(x, J x)`
has ratio `4 R - 8` and is stationary, the lift curves downward along `1`, and a direction of
positive curvature at `x` gives one at the lift. -/
theorem lift_stationary {x : Tower ℝ (k + 1)} (hs : Stationary x)
    (hd : (2 : ℝ) ^ (k + 1) < ratio x) :
    Perp x ∧ ratio (mk x (J k * x)) = 4 * ratio x - 8 ∧ Stationary (mk x (J k * x)) ∧
      curvature (mk x (J k * x)) 1 < 0 ∧
      ((∃ v, 0 < curvature x v) → ∃ v, 0 < curvature (mk x (J k * x)) v) := by
  have hx := hs.perp hd
  have hu : dot _ x x ≠ 0 := by
    intro h
    rw [ratio, h, zero_pow two_ne_zero, div_zero] at hd
    exact absurd hd (not_lt.mpr (by positivity))
  have h0 : x ≠ 0 := fun h => hu (by rw [h, dot_zero_left])
  have hpos : 0 < dot _ x x := lt_of_le_of_ne (normSq_nonneg x) hu.symm
  have hU : dot _ (mk x (J k * x)) (mk x (J k * x)) = 2 * dot _ x x := by
    rw [dot_mk, jdot]
    ring
  have hU0 : dot _ (mk x (J k * x)) (mk x (J k * x)) ≠ 0 := by
    rw [hU]
    exact mul_ne_zero two_ne_zero hu
  refine ⟨hx, hx.ratio_lift h0, hx.stationary_lift h0 hs, ?_, ?_⟩
  · have hk : (4 : ℝ) ≤ 2 ^ (k + 1) := by
      cases k with
      | zero =>
        obtain ⟨p, q, rfl, hp, hq⟩ := hx.halves
        have hp0 : p = 0 := hp
        have hq0 : q = 0 := hq
        exact absurd (by rw [hp0, hq0]; rfl) h0
      | succ j =>
        have h : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        rw [pow_succ, pow_succ]
        linarith
    rw [(hx.perp_mk hx.lift).curvature_one hU0, hU, hx.moment_lift]
    rw [ratio, lt_div_iff₀ (by positivity)] at hd
    apply div_neg_of_neg_of_pos _ (by positivity)
    rw [pow_succ (2 : ℝ) (k + 1)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (dot _ x x))]
  · rintro ⟨v, hv⟩
    obtain ⟨w, r, s, hw, rfl⟩ := exists_perp_add_cs v
    refine ⟨mk w (J k * w), ?_⟩
    rw [hx.curvature_lift hu hw]
    linarith [hx.curvature_add_cs_le hu hw r s]

/-- A stationary point with directions of both curvature signs lifts to one with both signs. -/
theorem lift_saddle {x : Tower ℝ (k + 1)} (h0 : x ≠ 0) (hs : Stationary x)
    (hn : ∃ v, curvature x v < 0) (hp : ∃ v, 0 < curvature x v) :
    Stationary (mk x (J k * x)) ∧ (∃ v, curvature (mk x (J k * x)) v < 0) ∧
      ∃ v, 0 < curvature (mk x (J k * x)) v := by
  have hu : dot _ x x ≠ 0 := fun h =>
    h0 (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) h)
  obtain ⟨v, hv⟩ := hn
  obtain ⟨-, -, h1, h2, h3⟩ := lift_stationary hs (lt_ratio_of_curvature_neg hu hv)
  exact ⟨h1, ⟨1, h2⟩, h3 hp⟩

/-- The hypotheses of `lift_stationary` hold from dimension 16 on: a point of largest ratio is
stationary, and its ratio `(d ^ 2 + 32) / 12` exceeds the dimension `d`. -/
theorem exists_stationary (n : ℕ) :
    ∃ x : Tower ℝ (n + 4), Stationary x ∧ (2 : ℝ) ^ (n + 4) < ratio x := by
  obtain ⟨a, ha, -, -, he⟩ := exists_witness (n + 1)
  have hr : ratio a = moment a := by rw [ratio, ha, one_pow, div_one]
  have h4 {u : ℝ} (hu : 0 ≤ u) : (√u)⁻¹ ^ 4 = (u ^ 2)⁻¹ := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, inv_pow, Real.sq_sqrt hu, inv_pow]
  have hle (y : Tower ℝ (n + 4)) : ratio y ≤ ratio a := by
    rcases eq_or_ne (dot _ y y) 0 with h | h
    · rw [ratio, h, zero_pow two_ne_zero, div_zero, hr]
      nlinarith [sq_nonneg ((2 : ℝ) ^ (n + 4))]
    · have hu : 0 < dot _ y y := lt_of_le_of_ne (normSq_nonneg y) h.symm
      have hs : (√(dot _ y y))⁻¹ ^ 2 * dot _ y y = 1 := by
        rw [inv_pow, Real.sq_sqrt hu.le, inv_mul_cancel₀ h]
      have hq := (GramClip.quartic (n + 1) ((√(dot _ y y))⁻¹ • y) (by
        rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, hs])).1
      change 12 * moment _ ≤ _ at hq
      rw [scale_moment, h4 hu.le] at hq
      rw [ratio, hr, div_eq_inv_mul]
      linarith
  refine ⟨a, fun v => ?_, ?_⟩
  · have hd := hasDerivAt_ratio (by rw [ha]; exact one_ne_zero) v
    have hm : IsLocalMax (fun t : ℝ => ratio (a + t • v)) 0 :=
      Filter.Eventually.of_forall fun t => by simpa only [zero_smul, add_zero] using hle _
    rwa [hm.hasDerivAt_eq_zero hd] at hd
  · have h16 : (16 : ℝ) ≤ 2 ^ (n + 4) := by
      rw [pow_add]
      nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)]
    rw [hr]
    nlinarith

/-! ### Saddles from the first half -/

theorem perp_mk_zero {p : Tower ℝ k} (hp : re k p = 0) : Perp (mk p 0) :=
  ⟨by rw [one_eq_mk, dot_mk, dot_one_right, hp, dot_zero_right, add_zero],
    by rw [dot_mk, dot_zero_right, dot_zero_left, add_zero]⟩

theorem moment_mk_smul {p q : Tower ℝ k} (hp : star p = -p) (hq : star q = -q)
    (hg : gramEnd q = gramEnd p) (t : ℝ) :
    moment (mk p (t • q)) = 2 * ((1 + t ^ 2) ^ 2 * moment p +
      t ^ 2 * ∑ i, dot k (associator p (e ℝ k i) q) (associator p (e ℝ k i) q)) := by
  have ht : star (t • q) = -(t • q) := by rw [star_smul', hq, smul_neg]
  have h (y : Tower ℝ k) : gramEnd (t • q) y = t ^ 2 • gramEnd p y := by
    rw [← hg]
    simp only [gramEnd_apply, star_smul', smul_mul_assoc', mul_smul_comm', smul_smul, sq]
  have h' (y : Tower ℝ k) : associator p y (t • q) = t • associator p y q := by
    simp only [associator, mul_smul_comm', smul_sub]
  rw [moment_pair hp ht, moment_eq, Finset.mul_sum, Finset.mul_sum]
  refine congrArg (2 * ·) (congrArg₂ (· + ·) ?_ ?_) <;>
    refine Finset.sum_congr rfl fun i _ => ?_
  · rw [h]
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
    ring
  · rw [h', dot_smul_left, dot_smul_right]
    ring

/-- The squared associators of `(x, e, J x)` sum to `4 trace ((gramEnd x) ^ 2) - 16 |x| ^ 4`. -/
theorem Perp.sum_associator_lift {x : Tower ℝ (k + 1)} (hx : Perp x) :
    ∑ i, dot _ (associator x (e ℝ (k + 1) i) (J k * x)) (associator x (e ℝ (k + 1) i) (J k * x)) =
      4 * moment x - 16 * dot _ x x ^ 2 := by
  have h := moment_mk_smul hx.star_eq hx.lift.star_eq hx.gramEnd_lift 1
  rw [one_smul, hx.moment_lift] at h
  linarith

/-- Along `(0, J x)` the ratio at `(x, 0)` is a function of the squared parameter. -/
theorem Perp.ratio_double_line {x : Tower ℝ (k + 1)} (hx : Perp x) (h0 : dot _ x x ≠ 0) (t : ℝ) :
    ratio (mk x 0 + t • mk 0 (J k * x)) =
      2 * ratio x + (8 * ratio x - 32) * (t ^ 2 / (1 + t ^ 2) ^ 2) := by
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hd : dot _ x x * (1 + t ^ 2) ≠ 0 := mul_ne_zero h0 ht
  rw [smul_mk, add_mk, smul_zero, add_zero, zero_add, ratio, ratio,
    moment_mk_smul hx.star_eq hx.lift.star_eq hx.gramEnd_lift, hx.sum_associator_lift, dot_mk,
    dot_smul_left, dot_smul_right, jdot,
    show dot _ x x + t * (t * dot _ x x) = dot _ x x * (1 + t ^ 2) by ring]
  field_simp
  ring

/-- The ratio doubles from `x` to `(x, 0)`. -/
theorem Perp.ratio_double {x : Tower ℝ (k + 1)} (hx : Perp x) (h0 : dot _ x x ≠ 0) :
    ratio (mk x 0) = 2 * ratio x := by
  have h := hx.ratio_double_line h0 0
  rwa [zero_smul, add_zero, zero_pow two_ne_zero, zero_div, mul_zero, add_zero] at h

/-- The curvature at `(x, 0)` along `(0, J x)`. -/
theorem Perp.curvature_double {x : Tower ℝ (k + 1)} (hx : Perp x) (h0 : dot _ x x ≠ 0) :
    curvature (mk x 0) (mk 0 (J k * x)) = 16 * ratio x - 64 := by
  set c := 8 * ratio x - 32 with hc
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).const_add 1
  have h1 : deriv (fun t : ℝ => ratio (mk x 0 + t • mk 0 (J k * x))) =
      fun t => c * (2 * t - 2 * t ^ 3) / (1 + t ^ 2) ^ 3 := by
    funext t
    have hne : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h := ((((hasDerivAt_id' t).pow 2).div ((hd t).pow 2) (pow_ne_zero 2 hne)).const_mul
      c).const_add (2 * ratio x)
    simp only [hx.ratio_double_line h0]
    refine (h.congr_deriv ?_).deriv
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h2 : HasDerivAt (fun t : ℝ => c * (2 * t - 2 * t ^ 3) / (1 + t ^ 2) ^ 3) (2 * c) 0 := by
    have hne : (1 + (0 : ℝ) ^ 2) ≠ 0 := by positivity
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).sub
      (((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul 2)).const_mul c).div ((hd 0).pow 3)
      (pow_ne_zero 3 hne)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply]
    norm_num
    ring
  rw [curvature, iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1]
  rw [h2.deriv, hc]
  ring

/-- The point `(x, 0)` over a stationary `x` is stationary. -/
theorem Perp.stationary_double {x : Tower ℝ (k + 1)} (hx : Perp x) (h0 : dot _ x x ≠ 0)
    (hs : Stationary x) : Stationary (mk x 0) := by
  have hp := perp_mk_zero (p := x) (by rw [← dot_one_right]; exact hx.one)
  have hz : star (0 : Tower ℝ (k + 1)) = -0 := by rw [star_zero, neg_zero]
  have hg (y : Tower ℝ (k + 1)) : gramEnd (0 : Tower ℝ (k + 1)) y = 0 := by
    rw [gramEnd_apply, zero_mul, mul_zero]
  have hU : dot _ (mk x 0) (mk x 0) = dot _ x x := by rw [dot_mk, dot_zero_left, add_zero]
  have hm : moment (mk x 0) = 2 * moment x := by
    have h := hx.ratio_double h0
    rw [ratio, ratio, hU, ← mul_div_assoc] at h
    exact (div_left_inj' (pow_ne_zero 2 h0)).mp h
  rw [stationary_iff (by rwa [hU])]
  intro v
  obtain ⟨w, r, s, hw, rfl⟩ := exists_perp_add_cs v
  obtain ⟨a, b, rfl, ha, hb⟩ := hw.halves
  have hv : variation (mk x 0) (mk a b) = 2 * variation x a := by
    rw [variation_pair hx.star_eq hz (star_eq_neg_of_re_eq_zero ha)
      (star_eq_neg_of_re_eq_zero hb), variation]
    simp only [hg, gramPolar, associator, star_zero, zero_mul, mul_zero, add_zero, sub_zero,
      dot_zero_left, Finset.sum_const_zero]
    ring
  rw [variation_add, hp.variation_cs, add_zero, hv, hU, hm, dot_add_right, hp.dot_cs, add_zero,
    dot_mk, dot_zero_left, add_zero]
  linear_combination 2 * (stationary_iff h0).mp hs a

/-- The hypotheses of `lift_saddle` hold from dimension 32 on: over a stationary `x` with ratio
above the dimension, `(x, 0)` has ratio `2 R x` and curves downward along `1` and upward along
`(0, J x)`. -/
theorem exists_saddle (n : ℕ) :
    ∃ x : Tower ℝ (n + 5), x ≠ 0 ∧ Stationary x ∧ (∃ v, curvature x v < 0) ∧
      ∃ v, 0 < curvature x v := by
  obtain ⟨x, hs, hd⟩ := exists_stationary n
  have hx : Perp x := hs.perp hd
  have hu : dot _ x x ≠ 0 := by
    intro h
    rw [ratio, h, zero_pow two_ne_zero, div_zero] at hd
    exact absurd hd (not_lt.mpr (by positivity))
  have hU : dot _ (mk x 0) (mk x 0) = dot _ x x := by rw [dot_mk, dot_zero_left, add_zero]
  have hpos : 0 < dot _ x x := lt_of_le_of_ne (normSq_nonneg x) hu.symm
  have hp := perp_mk_zero (p := x) (by rw [← dot_one_right]; exact hx.one)
  have h16 : (16 : ℝ) ≤ 2 ^ (n + 4) := by
    rw [pow_add]
    nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)]
  refine ⟨mk x 0, fun h => hu (by rw [← hU, h, dot_zero_left]), hx.stationary_double hu hs,
    ⟨1, ?_⟩, ⟨mk 0 (J (n + 3) * x), ?_⟩⟩
  · have hr := hx.ratio_double hu
    rw [ratio, hU, div_eq_iff (pow_ne_zero 2 hu)] at hr
    rw [hp.curvature_one (by rwa [hU]), hU, hr]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have hq : 0 < (ratio x - 2 ^ (n + 4)) * dot _ x x ^ 2 :=
      mul_pos (sub_pos.mpr hd) (by positivity)
    rw [pow_succ (2 : ℝ) (n + 4)]
    linarith
  · rw [hx.curvature_double hu]
    linarith

end CayleyDickson.Tower.NewestLift
