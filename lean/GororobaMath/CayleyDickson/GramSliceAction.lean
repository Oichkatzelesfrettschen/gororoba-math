/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSlice
public import GororobaMath.CayleyDickson.GramRetained

/-! # The three nonzero low labels in the phased Walsh basis -/

@[expose] public section
noncomputable section
open Matrix Finset CayleyDickson CayleyDickson.Tower
namespace GramLimit.High

variable {h : ℕ}

def lowLabel : Fin 3 → BitVec 2 := ![1#2, 2#2, 3#2]

def amplitudes (f : BitVec 2 → Bits h → ℂ) (t : Bits h) : Reflection.Triple :=
  WithLp.toLp 2 (fun i => amplitude f (lowLabel i) t)

def inputs (g : BitVec 2 → Bits h → ℂ) (t : Bits h) : Reflection.Triple :=
  WithLp.toLp 2 (fun i => walsh (fun v => phaseI h v * g (lowLabel i) v) t)

private theorem sum_two (f : BitVec 2 → ℂ) :
    ∑ b, f b = f 0#2 + (f 1#2 + (f 2#2 + f 3#2)) := by
  rw [show (univ : Finset (BitVec 2)) = {0#2,1#2,2#2,3#2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]

theorem slice_action (f g : BitVec 2 → Bits h → ℂ) (t : Bits h) (i : Fin 3) :
    walsh (fun x => slice f g (lowLabel i) x / phaseI h x) t =
      Reflection.cross (amplitudes f t) (inputs g t) i := by
  have hn : ∀ j, lowLabel j ≠ 0#2 := by decide
  rw [block_action _ _ _ (hn i), sum_two]
  change _ = (Reflection.block (amplitudes f t).ofLp *ᵥ (inputs g t).ofLp) i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;>
    norm_num [lowLabel, Reflection.block, amplitudes, inputs,
      show sign 2 1#2 2#2 = 1 by decide, show sign 2 2#2 1#2 = -1 by decide,
      show sign 2 2#2 3#2 = 1 by decide, show sign 2 3#2 2#2 = -1 by decide,
      show sign 2 3#2 1#2 = 1 by decide, show sign 2 1#2 3#2 = -1 by decide]

/-- Removing the low-zero row of coefficients deletes exactly the diagonal term. -/
theorem retained_action (a : Tower ℝ (2 + h)) (g : BitVec 2 → Bits h → ℂ)
    (ha : ∀ u : Bits h, coeff a 0#2 u = 0) (t : Bits h) (i : Fin 3) :
    walsh (fun x => retained a g (lowLabel i) x / phaseI h x) t =
      Reflection.cross (amplitudes (coeff a) t) (inputs g t) i := by
  have hn : ∀ j, lowLabel j ≠ 0#2 := by decide
  rw [← slice_action]
  simp only [retained_eq a g _ (hn i), ha, mul_zero, zero_mul, sum_const_zero, add_zero]

end GramLimit.High
