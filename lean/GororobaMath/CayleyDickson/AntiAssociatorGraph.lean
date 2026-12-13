/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AntiAssociator
public import GororobaMath.CayleyDickson.AnnihilatorBound

/-!
# The annihilator as an anti-associator graph

Biss, Dugger and Isaksen, arXiv:math/0511691v1, Proposition 11.1.
The graph argument uses the square of left multiplication by a and
right multiplication by b. For imaginary alternative unit vectors
both squares are minus the identity. Left alternativity of a and right
alternativity of b suffice for the dimension equality. Orthogonality between a and b
plays no role. In the reverse direction the two bracketings of each
triple have equal real parts. Their opposite signs force purity of
both graph coordinates.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {k : ℕ} {a b x y : Tower ℝ k}

private theorem re_graph_zero (h : a * x * b + a * (x * b) = 0) :
    re k (a * x * b) = 0 := by
  have e := congrArg (re k) h
  have rz : re k (0 : Tower ℝ k) = 0 := by rw [← dot_one_right, dot_zero_left]
  rw [re_add, re_mul_assoc, rz] at e
  rw [re_mul_assoc]
  linarith

private theorem graph_second (ha : star a = -a) (hb : star b = -b)
    (hx : star x = -x) (hy : star y = -y) : y * a = b * x ↔ a * y = x * b := by
  constructor <;> intro h <;> have e := congrArg star h <;>
    simpa only [star_mul, ha, hb, hx, hy, neg_mul, mul_neg, neg_neg] using e

theorem mk_mul_eq_zero_iff_anti_graph (ha : star a = -a) (hb : star b = -b)
    (la : ∀ z, a * (a * z) = -z) (rb : ∀ z, z * b * b = -z) :
    mk a b * mk x y = 0 ↔ x ∈ antiAssocSpace ℝ k a b ∧ y = a * x * b := by
  rw [mem_antiAssocSpace]
  constructor
  · intro h
    by_cases hw : mk x y = 0
    · rw [zero_eq_mk, mk_inj] at hw
      simp [hw.1, hw.2]
    have hu : mk a b ≠ 0 := by
      intro e
      rw [zero_eq_mk, mk_inj] at e
      have t := la x
      have u := la y
      rw [e.1, zero_mul] at t u
      exact hw (by rw [zero_eq_mk, mk_inj]; exact ⟨neg_eq_zero.mp t.symm, neg_eq_zero.mp u.symm⟩)
    obtain ⟨-, -, rx, ry⟩ := re_halves_eq_zero_of_mk_mul_eq_zero
      (fun z : ℝ => mul_self_nonneg z) h hu hw
    have hx := star_eq_neg_of_re_eq_zero rx
    have hy := star_eq_neg_of_re_eq_zero ry
    rw [mk_mul_mk, zero_eq_mk, mk_inj, hy, hx, neg_mul, mul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg, sub_eq_zero, graph_second ha hb hx hy] at h
    have ey : a * x * b = y := by
      rw [eq_neg_of_add_eq_zero_left h.1, neg_mul, rb, neg_neg]
    exact ⟨by rw [ey, ← h.2, la, add_neg_cancel], ey.symm⟩
  · rintro ⟨h, rfl⟩
    have ay : a * (a * x * b) = x * b := by
      rw [eq_neg_of_add_eq_zero_left h, mul_neg, la, neg_neg]
    have hy := star_eq_neg_of_re_eq_zero (re_graph_zero h)
    have h' : a * (a * x * b) * b + a * (a * x * b * b) = 0 := by
      rw [ay, rb, rb, mul_neg, la, neg_neg, neg_add_cancel]
    have rx := re_graph_zero h'
    rw [ay, rb] at rx
    have hx : star x = -x := by
      have t := star_eq_neg_of_re_eq_zero rx
      simpa using congrArg Neg.neg t
    rw [mk_mul_mk, zero_eq_mk, mk_inj, hy, hx, neg_mul, mul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg, sub_eq_zero, graph_second ha hb hx hy, rb]
    exact ⟨add_neg_cancel _, ay⟩

/-- Projection to the first coordinate inverts the graph parametrization. -/
noncomputable def antiGraphEquiv (ha : star a = -a) (hb : star b = -b)
    (la : ∀ z, a * (a * z) = -z) (rb : ∀ z, z * b * b = -z) :
    antiAssocSpace ℝ k a b ≃ₗ[ℝ] LinearMap.ker (mulLeft ℝ (k + 1) (mk a b)) where
  toFun u := ⟨mk u.val (a * u.val * b),
    (mk_mul_eq_zero_iff_anti_graph ha hb la rb).mpr ⟨u.property, rfl⟩⟩
  invFun v := ⟨CayleyDickson.re v.val, ((mk_mul_eq_zero_iff_anti_graph ha hb la rb
    (x := CayleyDickson.re v.val) (y := CayleyDickson.im v.val)).mp v.property).1⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    obtain ⟨⟨p, q⟩, h⟩ := v
    change mk p (a * p * b) = mk p q
    rw [((mk_mul_eq_zero_iff_anti_graph ha hb la rb (x := p) (y := q)).mp h).2]
  map_add' u v := by
    apply Subtype.ext
    change mk (u.val + v.val) (a * (u.val + v.val) * b) =
      mk u.val (a * u.val * b) + mk v.val (a * v.val * b)
    rw [mul_add, add_mul, add_mk]
  map_smul' r u := by
    apply Subtype.ext
    change mk (r • u.val) (a * (r • u.val) * b) = r • mk u.val (a * u.val * b)
    rw [mul_smul_comm', smul_mul_assoc', smul_mk]

theorem finrank_ker_mk_eq_antiAssocSpace (ha : star a = -a) (hb : star b = -b)
    (na : dot k a a = 1) (nb : dot k b b = 1)
    (la : ∀ z, associator a a z = 0) (rb : ∀ z, associator z b b = 0) :
    Module.finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk a b))) =
      Module.finrank ℝ (antiAssocSpace ℝ k a b) := by
  have sa : a * a = -1 := by rw [mul_self_of_star_eq_neg ha, na, neg_smul, one_smul]
  have sb : b * b = -1 := by rw [mul_self_of_star_eq_neg hb, nb, neg_smul, one_smul]
  have h1 (z) : a * (a * z) = -z := by
    have e := sub_eq_zero.mp (la z : a * a * z - a * (a * z) = 0)
    rw [← e, sa, neg_mul, one_mul]
  have h2 (z) : z * b * b = -z := by
    have e := sub_eq_zero.mp (rb z : z * b * b - z * (b * b) = 0)
    rw [e, sb, mul_neg, mul_one]
  exact (antiGraphEquiv ha hb h1 h2).finrank_eq.symm

end CayleyDickson.Tower
