/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramInterlace

/-! # Signed Lipschitz tests for the two windows of a symmetric dilation -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace GramLimit

def windowBump (c r δ x : ℝ) :=
  min 1 (max 0 ((δ - |x - c|) / (δ - r)))

private theorem bump_range (c r δ x : ℝ) : 0 ≤ windowBump c r δ x ∧ windowBump c r δ x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem bump_off {c r δ x : ℝ} (h : r < δ) (hx : δ ≤ |x - c|) :
    windowBump c r δ x = 0 := by
  unfold windowBump
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    min_eq_right zero_le_one]

private theorem bump_lip (c : ℝ) {r δ : ℝ} (h : r < δ) (x y : ℝ) :
    |windowBump c r δ y - windowBump c r δ x| ≤ |y - x| / (δ - r) := by
  have hm (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
    rw [abs_le]
    have h₁ := le_abs_self (a - b)
    have h₂ := neg_le_abs (a - b)
    have h₃ := abs_nonneg (a - b)
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> linarith
  refine (hm _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.mpr h)]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr h.le)
  have ha := abs_sub_abs_le_abs_sub (x - c) (y - c)
  have hb := abs_sub_abs_le_abs_sub (y - c) (x - c)
  rw [sub_sub_sub_cancel_right, abs_sub_comm x y] at ha
  rw [sub_sub_sub_cancel_right] at hb
  rw [abs_le]
  constructor <;> linarith

private theorem bump_mass (c : ℝ) {r δ : ℝ} (hr : 0 ≤ r) (h : r < δ) :
    Integrable (windowBump c r δ) ∧ ∫ x, |windowBump c r δ x| ≤ 2 * δ := by
  have hc : Continuous (windowBump c r δ) := by unfold windowBump; fun_prop
  let I := Icc (c - δ) (c + δ)
  have hs : I.indicator (windowBump c r δ) = windowBump c r δ := by
    ext x
    by_cases hx : x ∈ I
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx, bump_off h]
    by_contra! ha
    exact hx (by unfold I; rw [mem_Icc]; rw [abs_lt] at ha; constructor <;> linarith)
  have hi : Integrable (windowBump c r δ) := by
    rw [← hs, integrable_indicator_iff measurableSet_Icc]
    exact hc.integrableOn_Icc
  refine ⟨hi, ?_⟩
  have he : I.indicator (fun x => |windowBump c r δ x|) = fun x => |windowBump c r δ x| := by
    ext x
    simpa [indicator, apply_ite abs] using congrArg abs (congrFun hs x)
  rw [← he, integral_indicator measurableSet_Icc]
  refine (setIntegral_mono_on hi.abs.integrableOn (integrableOn_const
    (measure_Icc_lt_top.ne)) measurableSet_Icc
    (fun x _ => show |windowBump c r δ x| ≤ 1 by
      rw [abs_of_nonneg (bump_range _ _ _ _).1]; exact (bump_range _ _ _ _).2)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
  ring

def signedWindow (r δ x : ℝ) := windowBump 2 r δ x - windowBump (-2) r δ x

/-- The two flat regions include their endpoints. The outer support is open. -/
theorem window_test {r δ : ℝ} (hr : 0 ≤ r) (h : r < δ) (hu : δ ≤ 1 / 2) :
    let f := signedWindow r δ
    Integrable f ∧ (∫ t, |f t|) ≤ 4 * δ ∧
    (∀ x y, |f y - f x| ≤ (2 / (δ - r)) * |y - x|) ∧
    (∀ x, |f x| ≤ 1) ∧ (∀ x, 3 / 2 * |f x| ≤ x * f x) ∧
    ∀ x, |2 - (|x|)| ≤ r → |f x| = 1 := by
  have p := bump_mass 2 hr h
  have q := bump_mass (-2) hr h
  have on' (x c : ℝ) (hx : |x - c| ≤ r) : windowBump c r δ x = 1 := by
    unfold windowBump
    exact min_eq_left (le_max_of_le_right ((one_le_div (by linarith)).mpr (by linarith)))
  have lo (x : ℝ) (hx : 0 ≤ x) : signedWindow r δ x = windowBump 2 r δ x := by
    have off : δ ≤ |x - -2| := by linarith [le_abs_self (x - -2)]
    rw [signedWindow, bump_off h off, sub_zero]
  have hi (x : ℝ) (hx : x ≤ 0) : signedWindow r δ x = -windowBump (-2) r δ x := by
    have off : δ ≤ |x - 2| := by linarith [neg_le_abs (x - 2)]
    rw [signedWindow, bump_off h off, zero_sub]
  have hf : Integrable (signedWindow r δ) := p.1.sub q.1
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
  · refine (integral_mono hf.abs (p.1.abs.add q.1.abs) (fun x =>
      abs_sub _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add p.1.abs q.1.abs]
    linarith [p.2, q.2]
  · intro x y
    have eq : signedWindow r δ y - signedWindow r δ x =
        (windowBump 2 r δ y - windowBump 2 r δ x) -
          (windowBump (-2) r δ y - windowBump (-2) r δ x) := by
      unfold signedWindow
      ring
    rw [eq]
    exact (abs_sub _ _).trans ((add_le_add (bump_lip 2 h x y)
      (bump_lip (-2) h x y)).trans_eq (by ring))
  · intro x
    rw [abs_le, signedWindow]
    constructor <;> linarith [(bump_range 2 r δ x).1, (bump_range 2 r δ x).2,
      (bump_range (-2) r δ x).1, (bump_range (-2) r δ x).2]
  · intro x
    rcases le_total 0 x with hx | hx
    · rw [lo x hx, abs_of_nonneg (bump_range _ _ _ _).1]
      rcases le_or_gt (3/2) x with hx' | hx'
      · exact mul_le_mul_of_nonneg_right hx' (bump_range _ _ _ _).1
      rw [bump_off h (by linarith [neg_le_abs (x - 2)] : δ ≤ |x - 2|)]
      simp
    · rw [hi x hx, abs_neg, abs_of_nonneg (bump_range _ _ _ _).1, mul_neg, ← neg_mul]
      rcases le_or_gt (3/2) (-x) with hx' | hx'
      · exact mul_le_mul_of_nonneg_right hx' (bump_range _ _ _ _).1
      rw [bump_off h (by linarith [le_abs_self (x - -2)] : δ ≤ |x - -2|)]
      simp
  · intro x hx
    rcases le_total 0 x with he | he
    · rw [abs_of_nonneg he, abs_sub_comm] at hx
      rw [lo x he, on' x 2 hx, abs_one]
    · rw [abs_of_nonpos he, show 2 - -x = x - -2 by ring] at hx
      rw [hi x he, on' x (-2) hx, abs_neg, abs_one]

end GramLimit
