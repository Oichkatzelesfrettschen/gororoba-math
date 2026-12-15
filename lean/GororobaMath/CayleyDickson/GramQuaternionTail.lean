/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramReflection
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Complex quaternion block and radial integration -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Matrix
open scoped Topology ComplexConjugate
namespace GramLimit.Reflection

def block (z : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -z 2, z 1; z 2, 0, -z 0; -z 1, z 0, 0]

theorem block_gram (z : Fin 3 → ℂ) :
    (block z)ᴴ * block z =
      (∑ i, z i * conj (z i)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        Matrix.vecMulVec z (fun i => conj (z i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMulVec] <;> ring

def primitive (x : ℝ) := -(1 + x+x ^ 2/2) * Real.exp (-x)

theorem radial (x : ℝ) :
    (∫ y in Ioi (4 * x), y ^ 2 * Real.exp (-y) / 2) / 4 = lower x := by
  have hd (y : ℝ) : HasDerivAt primitive (y ^ 2 * Real.exp (-y) / 2) y := by
    have h := hasDerivAt_id' y
    convert ((h.const_add 1 |>.add ((h.pow 2).div_const 2)).neg.mul h.neg.exp) using 1
    all_goals first | rfl | (simp; ring)
  have lim : Tendsto primitive atTop (𝓝 0) := by
    have t := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
    have h := ((t 0).add (t 1) |>.add ((t 2).div_const 2)).neg
    norm_num at h
    exact h.congr fun y => by simp [primitive]; ring
  have e := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 4 * x)
    (fun y _ => hd y) (fun y _ => by positivity) lim
  rw [e, lower, primitive, neg_mul, zero_sub, neg_mul, neg_neg]
  ring

end GramLimit.Reflection
