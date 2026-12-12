/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramUniform
public import GororobaMath.CayleyDickson.DefectSphereAverage

/-!
# Second trace limit from the aligned pair count

Reindex the real coordinate basis and cancel the total surface area.
The normalized quartic formula then depends only on the reciprocal dimension.
-/

@[expose] public section

open GramLimit MeasureTheory Module SphereMoment Filter Topology
open scoped Finset
open scoped RealInnerProductSpace

namespace CayleyDickson.Tower

theorem second_identity (n : ℕ) :
    (2 ^ n : ℝ) ^ 2 * (2 ^ n + 2) * target 2 n =
      ((2 : ℝ) ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 + 4 * (alignedPairTotal n : ℝ) := by
  let E := EuclideanSpace ℝ (BitVec n)
  let b := (EuclideanSpace.basisFun (BitVec n) ℝ).reindex (labels n)
  have he (x : Surface E) : operand b (labels n) x = ofEuclidean (x : E) := by
    apply (basis ℝ n).equivFun.injective
    funext p
    rw [Basis.equivFun_apply, Basis.equivFun_apply, repr_ofEuclidean]
    change coefficient _ _ = _
    rw [operand_coeff, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply,
      EuclideanSpace.basisFun_inner]
  have ht := trace_integral b (labels n) 2
  simp only [he, sq, integral_div] at ht
  have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_eq_iff hd] at ht
  have hi := integral_sphere_trace_gram_mul_gram n
  rw [ht] at hi
  apply mul_left_cancel₀ (sphereMeasure_real_univ_pos (E := E)).ne'
  rw [← hi]
  unfold target meanSum
  ring

theorem second_limit : Tendsto (target 2) atTop (𝓝 2) := by
  let f := fun t : ℝ => (8 + 8*t + 8*(1-t)*(1-2*t)*(1-4*t)) / (8*(1+t))
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have h := hc.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
  rw [show f 0 = 2 by norm_num [f]] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine h.congr fun n => ?_
  have hi := second_identity (n + 1)
  rw [alignedPairTotal_succ_real, pow_succ (2 : ℝ) n] at hi
  simp only [Function.comp_apply, f, one_div, inv_pow]
  field_simp
  linarith only [hi]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (u : ∀ n : ℕ, Ω → Surface (Ambient n))
  (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n)))

include law
theorem tail_of_five_limits
    (h3 : Tendsto (target 3) atTop (𝓝 (5)))
    (h4 : Tendsto (target 4) atTop (𝓝 (2216 / 155)))
    (h5 : Tendsto (target 5) atTop (𝓝 (87970 / 1953)))
    (h6 : Tendsto (target 6) atTop (𝓝 (63332348 / 413385)))
    (h7 : Tendsto (target 7) atTop (𝓝 (5019681961 / 9035415))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (#{i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n := by
  exact tail_of_six_limits u law second_limit h3 h4 h5 h6 h7

end CayleyDickson.Tower
