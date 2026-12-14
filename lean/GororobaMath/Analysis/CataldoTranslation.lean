/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoPotential

/-!
# Translation of the static coefficients

Keep a continuous cubic remainder while multiplying the three pole
factors. The expansion applies in a complex neighborhood of zero.
-/

@[expose] public section

open Filter Topology

namespace GororobaMath.Cataldo

/-- A quadratic expansion with an exact continuous remainder near zero. -/
def QuadraticTail (f : ℂ → ℂ) (a b c : ℂ) : Prop :=
  ∃ R : ℂ → ℂ, ContinuousAt R 0 ∧
    ∀ᶠ t in 𝓝 0, f t = a + b * t + c * t ^ 2 + t ^ 3 * R t

private theorem QuadraticTail.mul {f g : ℂ → ℂ} {a b c d e k : ℂ}
    (hf : QuadraticTail f a b c) (hg : QuadraticTail g d e k) :
    QuadraticTail (fun t => f t * g t) (a * d) (a * e + b * d) (a * k + b * e + c * d) := by
  obtain ⟨R, hr, h⟩ := hf
  obtain ⟨S, hs, j⟩ := hg
  refine ⟨fun t => b * k + c * e + c * k * t + R t * (d + e * t + k * t ^ 2) +
    (a + b * t + c * t ^ 2 + t ^ 3 * R t) * S t, by fun_prop, ?_⟩
  filter_upwards [h, j] with t ht jt
  rw [ht, jt]
  ring

private theorem pole_square (d : ℂ) :
    QuadraticTail (fun t => pole d t ^ 2) 1 (-2 * d) (3 * d ^ 2) := by
  have hc : ContinuousAt (fun t : ℂ => 1 + d * t) 0 := by fun_prop
  have hn : ∀ᶠ t : ℂ in 𝓝 0, 1 + d * t ≠ 0 := hc.eventually_ne (by simp)
  refine ⟨fun t => -(4 * d ^ 3 + 3 * d ^ 4 * t) / (1 + d * t) ^ 2,
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp), ?_⟩
  filter_upwards [hn] with t ht
  unfold pole
  field_simp
  ring

private theorem numerator_tail (a b c d e h : ℂ) :
    QuadraticTail (fun t => a * t ^ 4 + b * t ^ 3 * (1 + h * t) +
      c * t ^ 2 * (1 + h * t) ^ 2 + d * t * (1 + h * t) ^ 3 + e * (1 + h * t) ^ 4)
      e (d + 4 * e * h) (c + 3 * d * h + 6 * e * h ^ 2) := by
  refine ⟨fun t => b + 2 * c * h + 3 * d * h ^ 2 + 4 * e * h ^ 3 +
    t * (a + b * h + c * h ^ 2 + d * h ^ 3 + e * h ^ 4), by fun_prop, ?_⟩
  filter_upwards with t
  ring

/-- The inverse cube of the unshifted potential. -/
noncomputable def inverseCube (C : ℂ) := -121 / 9 + 2 * C / 9 - C ^ 2 / 32

/-- The inverse quartic of the unshifted potential. -/
noncomputable def inverseQuartic (C : ℂ) := 2014 / 81 - 43 * C / 216 + 3 * C ^ 2 / 64

private theorem static_numerator (C h : ℂ) :
    QuadraticTail (fun t => exteriorNumerator C t (1 + h * t))
      (81 * C ^ 2 - 648 * C + 31104)
      ((216 * C ^ 2 - 1872 * C + 75456) + 4 * (81 * C ^ 2 - 648 * C + 31104) * h)
      ((144 * C ^ 2 - 912 * C + 55936) + 3 * (216 * C ^ 2 - 1872 * C + 75456) * h +
        6 * (81 * C ^ 2 - 648 * C + 31104) * h ^ 2) := by
  unfold exteriorNumerator
  exact numerator_tail _ _ _ _ _ _

/-- Translation changes the inverse cube by −2Bh and the quartic by
−3bh + 3Bh². The constant subtraction is part of the potential. -/
theorem translated_coefficients (C h : ℂ) :
    QuadraticTail (fun t => translatedTail C h t 0) 0
      (inverseCube C - 2 * indicialBase C * h)
      (inverseQuartic C - 3 * inverseCube C * h + 3 * indicialBase C * h ^ 2) := by
  have hc : QuadraticTail (fun _ => (1 / 5184 : ℂ)) (1 / 5184) 0 0 := by
    exact ⟨fun _ => 0, continuousAt_const, by simp⟩
  have ha := (((hc.mul (static_numerator C h)).mul (pole_square h)).mul
    (pole_square (h + 1))).mul (pole_square (h + 4 / 3))
  obtain ⟨R, hr, he⟩ := ha
  refine ⟨R, hr, ?_⟩
  filter_upwards [he] with t ht
  unfold translatedTail
  rw [ht]
  unfold indicialBase inverseCube inverseQuartic
  ring

/-- At h = b/(2B), the linear static term vanishes and the quartic
reduces to c − 3bh/2. The first equality is the shift equation. -/
theorem translated_shift (C h : ℂ) (hb : indicialBase C ≠ 0)
    (hh : h = inverseCube C / (2 * indicialBase C)) :
    (4 * (indicialBase C + 1 / 4) - 1) * h = 2 * inverseCube C ∧
    QuadraticTail (fun t => translatedTail C h t 0) 0 0
      (inverseQuartic C - 3 * inverseCube C * h / 2) := by
  have hs : 2 * indicialBase C * h = inverseCube C := by rw [hh]; field_simp
  constructor
  · linear_combination 2 * hs
  · have he := translated_coefficients C h
    rw [show inverseCube C - 2 * indicialBase C * h = 0 by rw [hs, sub_self],
      show inverseQuartic C - 3 * inverseCube C * h + 3 * indicialBase C * h ^ 2 =
        inverseQuartic C - 3 * inverseCube C * h / 2 by linear_combination (3 * h / 2) * hs] at he
    exact he

/-- At any regular center the physical shift depends analytically on
the closure parameter. -/
noncomputable def physicalShift (C : ℂ) := inverseCube C / (2 * indicialBase C)

theorem shift_analytic {C : ℂ} (hb : indicialBase C ≠ 0) :
    AnalyticAt ℂ physicalShift C := by
  change AnalyticAt ℂ (fun z => inverseCube z / (2 * indicialBase z)) C
  apply AnalyticAt.div
  · unfold inverseCube
    fun_prop
  · unfold indicialBase
    fun_prop
  · exact mul_ne_zero (by norm_num) hb

/-- Joint analyticity of the translated input in C, t and y at
a regular center. The column response requires a separate argument. -/
theorem input_analytic {C : ℂ} (hb : indicialBase C ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ =>
      translatedTail p.1 (physicalShift p.1) p.2.1 p.2.2) (C, 0, 0) := by
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) (C, 0, 0) := analyticAt_fst
  have ht : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) (C, 0, 0) :=
    analyticAt_fst.comp analyticAt_snd
  have hy : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) (C, 0, 0) :=
    analyticAt_snd.comp analyticAt_snd
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => physicalShift p.1) (C, 0, 0) :=
    AnalyticAt.comp (g := physicalShift) (shift_analytic hb) hf
  unfold translatedTail exteriorNumerator indicialBase pole
  fun_prop (disch := simp)

/-- Choose the parameter neighborhood before the coefficient radius.
Every physical translation on that neighborhood admits the same scales. -/
theorem physical_bidisk {C : ℂ} (hb : indicialBase C ≠ 0) :
    ∃ U ∈ 𝓝 C, ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ z ∈ U, indicialBase z ≠ 0 ∧
      ∃ u : Bidisk, u (0, 0) = 0 ∧
        ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
          HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2))
            (translatedTail z (physicalShift z) (ρ * t) (ρ * y)) := by
  have hc : ContinuousAt indicialBase C := by unfold indicialBase; fun_prop
  have small : ∀ᶠ z in 𝓝 C, ‖physicalShift z‖ < ‖physicalShift C‖ + 1 :=
    (shift_analytic hb).continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  refine ⟨{z | indicialBase z ≠ 0 ∧ ‖physicalShift z‖ < ‖physicalShift C‖ + 1},
    (hc.eventually_ne hb).and small, ?_⟩
  filter_upwards [common_bidisk (‖physicalShift C‖ + 1)] with ρ hr
  exact fun z hz => ⟨hz.1, hr z (physicalShift z) hz.2.le⟩

end GororobaMath.Cataldo
