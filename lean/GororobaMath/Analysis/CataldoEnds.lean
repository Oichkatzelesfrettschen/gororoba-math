/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoFrobenius

/-!
# Endpoint solutions in compact coordinates

The throat and tail use the same Frobenius equation. The change
of orientation at the tail reverses the first derivative twice
in the second-order equation.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
noncomputable section

private theorem left_indicial_complex (C : ℝ) :
    (((-1 / 4) * (-1 / 4 - 1) : ℝ) : ℂ) = regularPart C + (leftP C 0 : ℂ) := by
  unfold regularPart leftP poleCoefficient
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, ofReal_add, ofReal_mul, ofReal_sub,
    ofReal_div, ofReal_pow, ofReal_neg, ofReal_ofNat, ofReal_one]
  ring

private theorem right_indicial_complex (C : ℝ) :
    ((tailIndex C * (tailIndex C - 1) : ℝ) : ℂ) = regularPart C + (rightP C 0 : ℂ) := by
  have hsq : (Real.sqrt (6 + (C - 4) ^ 2 / 64)) ^ 2 = 6 + (C - 4) ^ 2 / 64 :=
    Real.sq_sqrt (by positivity)
  have hreal : tailIndex C * (tailIndex C - 1) = C ^ 2 / 64 - C / 8 + 6 := by
    unfold tailIndex
    nlinarith [hsq]
  rw [hreal]
  unfold regularPart rightP poleCoefficient
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, ofReal_add, ofReal_mul, ofReal_sub,
    ofReal_div, ofReal_pow, ofReal_ofNat]
  ring

theorem exists_majorant_on_window {s : ℝ} {p : ℕ → ℝ} (hs : -1 / 4 ≤ s)
    (hp : ∀ k : ℕ, |p k| ≤ 32 * ((k : ℝ) + 1)) (rec : CompactRecurrence s p (compactCoeff s p)) :
    ∃ K : ℝ, ∀ n : ℕ, |compactCoeff s p n| * (3 / 4 : ℝ) ^ n ≤ K := by
  refine ⟨∑ n ∈ Finset.range 24, |compactCoeff s p n| * (3 / 4 : ℝ) ^ n,
    compact_majorant hs hp rec fun n hn => ?_⟩
  exact Finset.single_le_sum (f := fun k => |compactCoeff s p k| * (3 / 4 : ℝ) ^ k)
    (fun _ _ => by positivity) (Finset.mem_range.mpr hn)

/-- Explicit real endpoint columns lifted to `ℂ`. -/
def nearValue (C u : ℝ) : ℂ := (frobValue (-1 / 4) (nearCoeffs C) u : ℂ)
def nearSlope (C u : ℝ) : ℂ := (frobSlope (-1 / 4) (nearCoeffs C) u : ℂ)
def farValue (C u : ℝ) : ℂ := (frobValue (tailIndex C) (farCoeffs C) (1 - u) : ℂ)
def farSlope (C u : ℝ) : ℂ := -(frobSlope (tailIndex C) (farCoeffs C) (1 - u) : ℂ)


private theorem endpoint_ode {s t : ℝ} {C P Z : ℂ} {p : ℕ → ℝ}
    (hs : s = -1 / 4 ∨ 2 < s) (ht : 0 < t) (hr : t < 3 / 4)
    (hp : ∀ k : ℕ, |p k| ≤ 32 * ((k : ℝ) + 1))
    (hind : ((s*(s-1) : ℝ) : ℂ) = regularPart C + (p 0 : ℂ))
    (hseries : HasSum (fun n : ℕ => (p n : ℂ) * (t : ℂ)^n) Z)
    (hpot : (t : ℂ)^2 * P = regularPart C + Z) :
    let a := compactCoeff s p
    HasDerivAt (frobValue s a) (frobSlope s a t) t ∧
    HasDerivAt (fun x => (frobSlope s a x : ℂ)) (P * frobValue s a t) t := by
  intro a
  have rc := compact_recurrence hs p
  obtain ⟨K, hK⟩ := exists_majorant_on_window
    (by rcases hs with h|h <;> linarith) hp rc
  obtain ⟨hv, hw⟩ := frob_derivatives (s := s) hK ht hr
  refine ⟨hv, hw.ofReal_comp.congr_deriv ?_⟩
  rw [recurrence_cauchy_product hp hK rc ht hr]
  have hsum := hseries.tsum_eq
  rw [hseries.summable.tsum_eq_zero_add] at hsum
  simp only [pow_zero, mul_one] at hsum
  have e : ((∑' k : ℕ, p (k+1) * t^(k+1) : ℝ) : ℂ) = Z - (p 0 : ℂ) := by
    simp only [ofReal_tsum, ofReal_mul, ofReal_pow]
    exact eq_sub_of_add_eq' hsum
  have hpow : ((t^(s-2) : ℝ) : ℂ) * (t : ℂ)^2 = ((t^s : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← ofReal_mul, ← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    norm_num
  change _ = P * (↑(t^s * regSeries (compactCoeff s p) t : ℝ) : ℂ)
  rw [ofReal_mul, ofReal_add, ofReal_mul, hind, ofReal_mul, e,
    ofReal_mul, ← hpow, show Z = (t : ℂ)^2 * P - regularPart C by rw [hpot]; ring]
  ring

theorem near_compact_equation {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    CompactEquation C (nearValue C) (nearSlope C) u := by
  have hu0 := hu.1
  have hlt : u < 3 / 4 := by linarith [hu.2]
  have hpot := compact_left_poles (C := (C : ℂ)) (t := (u : ℂ))
    (ofReal_ne_zero.mpr hu0.ne')
    (by exact_mod_cast (show 1 - u ≠ 0 by linarith))
    (by exact_mod_cast (show 4 - u ≠ 0 by linarith))
  have eq := endpoint_ode (Or.inl rfl) hu0 hlt
    (fun k => (compact_coefficients hc k).1) (left_indicial_complex C)
    (pole_series _ _ _ _ _
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]; linarith)
      (by rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hu0]; norm_num; linarith))
    (P := compactPotential C u) (by
      rw [hpot]
      unfold indicialBase
      push_cast
      rfl)
  exact ⟨eq.1.ofReal_comp, eq.2⟩

theorem far_compact_equation {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi)
    {u : ℝ} (hu : u ∈ Ico (1 / 2 : ℝ) 1) :
    CompactEquation C (farValue C) (farSlope C) u := by
  let t := 1-u
  have ht : 0 < t := sub_pos.mpr hu.2
  have hr : t < 3 / 4 := by unfold t; linarith [hu.1]
  have hpot := compact_right_poles (C := (C : ℂ)) (t := (t : ℂ))
    (ofReal_ne_zero.mpr ht.ne')
    (by exact_mod_cast (show 1 - t ≠ 0 by linarith))
    (by exact_mod_cast (show 3 + t ≠ 0 by positivity))
  rw [show 1 - (t : ℂ) = u by simp [t]] at hpot
  have eq := endpoint_ode (Or.inr (tail_index_gt C)) ht hr
    (fun k => (compact_coefficients hc k).2) (right_indicial_complex C)
    (pole_series _ _ _ _ _
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; linarith)
      (by rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ht]; norm_num; linarith))
    (P := compactPotential C u) (by rw [hpot]; push_cast; rfl)
  have rev : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id' u).const_sub 1
  constructor
  · have e := eq.1.ofReal_comp.scomp u rev
    rw [neg_smul, one_smul] at e
    exact e
  · have e := (eq.2.scomp u rev).neg
    rw [neg_smul, one_smul, neg_neg] at e
    exact e

private theorem moment_half (a : ℕ → ℝ) : regMoment a (1 / 2) = midpointMoment a := by
  exact tsum_congr fun n => mul_assoc _ _ _

/-- The explicit real endpoint columns satisfy `MidpointJets`. -/
theorem midpoint_jets (C : ℝ) :
    MidpointJets C (nearValue C) (nearSlope C) (farValue C) (farSlope C) := by
  refine ⟨(1 / 2 : ℝ) ^ (-1 / 4 : ℝ), (1 / 2 : ℝ) ^ (tailIndex C), by positivity, by positivity,
    ?_, ?_, ?_, ?_⟩
  · unfold nearValue frobValue regSeries midpointValue
    simp only [ofReal_mul]
  · unfold nearSlope frobSlope regSeries midpointValue
    have hpow : (1 / 2 : ℝ) ^ (-1 / 4 - 1 : ℝ) = 2 * (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [Real.rpow_sub_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      ring
    rw [hpow, moment_half]
    push_cast
    ring
  · unfold farValue frobValue regSeries midpointValue
    norm_num
  · unfold farSlope frobSlope regSeries midpointValue
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hpow : (1 / 2 : ℝ) ^ (tailIndex C - 1) = 2 * (1 / 2 : ℝ) ^ (tailIndex C) := by
      rw [Real.rpow_sub_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      ring
    rw [h1, hpow, moment_half]
    push_cast
    ring

end
end GororobaMath.Cataldo
