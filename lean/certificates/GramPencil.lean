/- SPDX-License-Identifier: Apache-2.0 -/
import GramExactMoments

open MeasureTheory Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.AllOrders

/-- Gram matrix of the monomials through degree three. -/
noncomputable def hankel (k : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => moments (i.val + j.val + k)

private theorem triangular (v : Fin 4 → ℝ) (hv : v ≠ 0)
    (a b c d e f g h : ℝ) (hg : 0 < g) (hh : 0 < h) :
    0 < (v 0 + a*v 1 + b*v 2 + c*v 3)^2 + (v 1 + d*v 2 + e*v 3)^2 +
      g * (v 2 + f*v 3)^2 + h * (v 3)^2 := by
  by_cases h3 : v 3 = 0
  · rw [h3]
    by_cases h2 : v 2 = 0
    · rw [h2]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := by
          intro h
          apply hv
          funext i
          fin_cases i <;> assumption
        rw [h1]
        simpa using sq_pos_of_ne_zero h0
      · simp only [mul_zero, add_zero]
        positivity
    · simp only [mul_zero, add_zero]
      positivity
  · positivity

theorem hankel_posDef : (hankel 0).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [hankel, Nat.add_comm]
  intro v hv
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,_⟩ := exact_moments
  have factor : star v ⬝ᵥ (hankel 0).mulVec v =
      (v 0 + 1 * v 1 + 2 * v 2 + 5 * v 3)^2 +
      (v 1 + 3 * v 2 + 1441 / 155 * v 3)^2 +
      201 / 155 * (v 2 + 69851 / 12663 * v 3)^2 +
      5637793722697 / 2434132828575 * (v 3)^2 := by
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hankel, m0,m1,m2,m3,m4,m5,m6]
    ring
  rw [factor]
  apply triangular v hv <;> norm_num

theorem shifted_hankel_posDef : (hankel 1).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [hankel, Nat.add_comm]
  intro v hv
  obtain ⟨_,m1,m2,m3,m4,m5,m6,m7⟩ := exact_moments
  have factor : star v ⬝ᵥ (hankel 1).mulVec v =
      (v 0 + 2 * v 1 + 5 * v 2 + 2216 / 155 * v 3)^2 +
      (v 1 + 666 / 155 * v 2 + 160634 / 9765 * v 3)^2 +
      2393347 / 1513575 * (v 2 + 2121879432 / 303955069 * v 3)^2 +
      218874063640345953241 / 62575816923878348475 * (v 3)^2 := by
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hankel, m1,m2,m3,m4,m5,m6,m7]
    ring
  rw [factor]
  apply triangular v hv <;> norm_num

noncomputable def pencil (x : ℝ) := (x • hankel 0 - hankel 1).det

noncomputable def shifted (y : ℝ) : ℝ :=
  5637793722697 / 1877067604125 * y^4 +
  310876833968150231 / 11396481882187500 * y^3 +
  6721772111774719397269289 / 86841191942268750000000 * y^2 +
  4275145127826134440913177435713 / 63828276077567531250000000000 * y -
  168871115780918187835219373489 / 8794118037353748750000000000000000

theorem pencil_shift (x : ℝ) : pencil x = shifted (x - 43933 / 10000) := by
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7⟩ := exact_moments
  unfold pencil shifted
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, hankel,
    Fin.lt_def, m0,m1,m2,m3,m4,m5,m6,m7]
  ring

/-- All nonconstant coefficients in the translated determinant are positive. -/
theorem pencil_strict : StrictMonoOn pencil (Set.Ici (43933 / 10000)) := by
  intro a ha b _ hab
  rw [pencil_shift, pencil_shift]
  have h := sub_nonneg.mpr (Set.mem_Ici.mp ha)
  have h' : a - 43933 / 10000 < b - 43933 / 10000 := by linarith
  unfold shifted
  gcongr

theorem largest_root :
    ∃ r ∈ Set.Ioo (4393300 / 1000000 : ℝ) (4393301 / 1000000),
      IsGreatest {x | pencil x = 0} r ∧
      ∀ x ≥ 43933 / 10000, pencil x = 0 → x = r := by
  have hc : Continuous pencil := by
    simp_rw [show pencil = fun x => shifted (x - 43933 / 10000) from funext pencil_shift]
    unfold shifted
    fun_prop
  obtain ⟨r, hr, eq⟩ := intermediate_value_Ioo
    (show (4393300 / 1000000 : ℝ) ≤ 4393301 / 1000000 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ _ from
      ⟨by rw [pencil_shift]; norm_num [shifted], by rw [pencil_shift]; norm_num [shifted]⟩)
  have h : r ∈ Set.Ici (43933 / 10000 : ℝ) := Set.mem_Ici.mpr (by linarith [hr.1])
  refine ⟨r, hr, ⟨eq, ?_⟩, fun x hx hz => pencil_strict.injOn hx h (hz.trans eq.symm)⟩
  intro x hx
  change pencil x = 0 at hx
  by_contra! hlt
  have lt := pencil_strict h (Set.mem_Ici.mpr ((Set.mem_Ici.mp h).trans hlt.le)) hlt
  exact (ne_of_lt lt) (eq.trans hx.symm)

theorem generalized_root (x : ℝ) :
    pencil x = 0 ↔ ∃ v : Fin 4 → ℝ, v ≠ 0 ∧
      (hankel 1).mulVec v = x • (hankel 0).mulVec v := by
  unfold pencil
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero, eq_comm]

#print axioms hankel_posDef
#print axioms shifted_hankel_posDef
#print axioms generalized_root
#print axioms largest_root

end CayleyDickson.Tower.Projection.AllOrders
