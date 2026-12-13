/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramPrefix
public import GororobaMath.CayleyDickson.GramClip

/-! # Supporting slopes for ordered Gram spectra

The prefix gap pays for each drop in supporting slope. Equal total mass
cancels the final slope, which may have either sign. -/

@[expose] public section
namespace GramPrefix
noncomputable section

/-- Summation by parts with a separate remainder at each support point. -/
theorem supporting_gap (x b s r : ℕ → ℝ) (f : ℝ → ℝ)
    (major : ∀ j, pref x j ≤ pref b j) (desc : Antitone s)
    (support : ∀ i, f (x i) + s i * (b i - x i) + r i ≤ f (b i)) (k : ℕ) :
    pref (fun i => f (x i)) k + pref r k + s k * (pref b k - pref x k) ≤
      pref (fun i => f (b i)) k := by
  unfold pref at *
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_nonneg (sub_nonneg.mpr (desc (Nat.le_succ k)))
      (sub_nonneg.mpr (major (k + 1)))
    simp only [Finset.sum_range_succ] at h ⊢
    linarith only [h, ih, support k]

/-- A monotone choice of supporting slopes on the nonnegative axis suffices. -/
theorem convex_sum (x b : ℕ → ℝ) (f g : ℝ → ℝ) (k : ℕ)
    (desc : Antitone x) (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, 0 ≤ b i)
    (major : ∀ j, pref x j ≤ pref b j) (mass_eq : pref x k = pref b k)
    (mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → g u ≤ g v)
    (support : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + g u * (v - u) ≤ f v) :
    pref (fun i => f (x i)) k ≤ pref (fun i => f (b i)) k := by
  have hs : Antitone (fun i => g (x i)) := fun _ j h => mono _ _ (hx j) (desc h)
  have h := supporting_gap x b _ (fun _ => 0) f major hs
    (fun i => by simpa using support _ _ (hx i) (hb i)) k
  rw [mass_eq, sub_self, mul_zero, add_zero] at h
  simpa [pref] using h

/-- Eight quartets at dimension 32 have comparison values 4, 2, 1, 1 and four zeros. -/
theorem a5_convex (x : ℕ → ℝ) (f g : ℝ → ℝ)
    (desc : Antitone x) (hx : ∀ i, 0 ≤ x i)
    (major : ∀ j, pref x j ≤ pref (target 2) j) (trace : pref x 8 = 8)
    (mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → g u ≤ g v)
    (support : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + g u * (v - u) ≤ f v) :
    4 * pref (fun i => f (x i)) 8 ≤ 4 * f 4 + 4 * f 2 + 8 * f 1 + 16 * f 0 := by
  have he : pref x 8 = pref (target 2) 8 := by rw [trace, full 2 8 (by decide)]; norm_num
  have h := convex_sum x _ f g 8 desc hx (target_nonneg 2) major he mono support
  norm_num [pref, Finset.sum_range_succ, target] at h
  unfold pref
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith only [h]

end
end GramPrefix

namespace GramClip
open CayleyDickson CayleyDickson.Tower Finset

/-- Any subset, including the largest eigenvalues, lies below every clipping line. -/
theorem a5_subset (a : Tower ℝ 5) (ha : dot _ a a = 1)
    (S : Finset (BitVec 5)) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ S, (gram_isHermitian a).eigenvalues i ≤
      S.card * t + 32 - model 2 t := by
  let hG := gram_isHermitian a
  let ev := hG.eigenvalues
  have hsum : ∑ i, ev i = 32 := by
    have h := hG.trace_eq_sum_eigenvalues
    rw [show (gram a).trace = 2 ^ 5 * dot _ a a from trace_transpose_mul_toMatrix_mulLeft a,
      ha, mul_one] at h
    norm_num at h
    simpa [ev] using h.symm
  have hc := all_levels 2 t ht a
  rw [ha, mul_one, mul_one] at hc
  change model 2 t ≤ ∑ i, min (ev i) t at hc
  have hs : ∑ i ∈ S, (ev i - min (ev i) t) ≤ ∑ i, (ev i - min (ev i) t) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => sub_nonneg.mpr (min_le_left _ _))
  have hu : ∑ i ∈ S, min (ev i) t ≤ ∑ _i ∈ S, t :=
    sum_le_sum fun _ _ => min_le_right _ _
  rw [sum_const, nsmul_eq_mul] at hu
  rw [sum_sub_distrib, sum_sub_distrib, hsum] at hs
  change ∑ i ∈ S, ev i ≤ _
  linarith only [hs, hu, hc]

/-- The four lines meet at ranks 4, 8 and 16. No sorting convention enters the bound. -/
theorem a5_prefix (a : Tower ℝ 5) (ha : dot _ a a = 1) (S : Finset (BitVec 5)) :
    ∑ i ∈ S, (gram_isHermitian a).eigenvalues i ≤
      min (4 * (S.card : ℝ)) (min (2 * (S.card : ℝ) + 8) (min ((S.card : ℝ) + 16) 32)) := by
  have h4 := a5_subset a ha S 4 (by norm_num)
  have h2 := a5_subset a ha S 2 (by norm_num)
  have h1 := a5_subset a ha S 1 (by norm_num)
  have h0 := a5_subset a ha S 0 le_rfl
  norm_num [model, sum_range_succ, min_def] at h4 h2 h1 h0
  exact le_min (by linarith only [h4]) (le_min (by linarith only [h2])
    (le_min (by linarith only [h1]) (by linarith only [h0])))

/-- Interpolate at 0, 1, 2 and 4. The last interval has width two. -/
theorem a5_chord (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 4) f)
    (x : ℝ) (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    f x ≤ f 0 + (f 4 - f 2) / 2 * x -
      (f 2 - 2 * f 1 + f 0) * min x 1 -
      ((f 4 - f 2) / 2 - (f 2 - f 1)) * min x 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
  have h4 : (4 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
  rcases le_total x 1 with h | h
  · have ht := hf.2 h0 h1 (sub_nonneg.mpr h) hx (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at ht
    rw [min_eq_left h, min_eq_left (by linarith : x ≤ 2)]
    linarith
  rcases le_total x 2 with j | j
  · have ht := hf.2 h1 h2 (sub_nonneg.mpr j) (sub_nonneg.mpr h) (by ring)
    simp only [smul_eq_mul] at ht
    rw [show (2-x)*1 + (x-1)*2 = x by ring] at ht
    rw [min_eq_right h, min_eq_left j]
    linarith
  · have ht := hf.2 h2 h4 (show 0 ≤ (4-x)/2 by linarith)
      (show 0 ≤ (x-2)/2 by linarith) (by ring)
    simp only [smul_eq_mul] at ht
    rw [show (4-x)/2*2 + (x-2)/2*4 = x by ring] at ht
    rw [min_eq_right h, min_eq_right j]
    linarith

/-- The full spectral comparison needs convexity only on the spectral interval. -/
theorem a5_convex_trace (a : Tower ℝ 5) (ha : dot _ a a = 1)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 4) f) :
    ∑ i, f ((gram_isHermitian a).eigenvalues i) ≤
      16 * f 0 + 8 * f 1 + 4 * f 2 + 4 * f 4 := by
  let ev := (gram_isHermitian a).eigenvalues
  have hp : (gram a).PosSemidef := by
    unfold gram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have ht : ∑ i, ev i = 32 := by
    have h := (gram_isHermitian a).trace_eq_sum_eigenvalues
    rw [show (gram a).trace = 2 ^ 5 * dot _ a a from trace_transpose_mul_toMatrix_mulLeft a,
      ha, mul_one] at h
    norm_num at h
    simpa [ev] using h.symm
  have cap (i) : ev i ≤ 4 := by
    have h := (a5_prefix a ha {i}).trans (min_le_left _ _)
    simpa [ev] using h
  have h := sum_le_sum (s := univ) fun i _ =>
    a5_chord f hf (ev i) (hp.eigenvalues_nonneg i) (cap i)
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
  have p := hf.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 4 by norm_num) h2
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have q := hf.2 h1 (show (4 : ℝ) ∈ Set.Icc (0 : ℝ) 4 by norm_num)
    (show (0 : ℝ) ≤ 2/3 by norm_num) (show (0 : ℝ) ≤ 1/3 by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at p q
  have c1 := all_levels 2 1 (by norm_num) a
  have c2 := all_levels 2 2 (by norm_num) a
  rw [ha, mul_one, mul_one] at c1 c2
  norm_num [model, sum_range_succ, min_def] at c1 c2
  change 16 ≤ ∑ i, min (ev i) 1 at c1
  change 24 ≤ ∑ i, min (ev i) 2 at c2
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ht, sum_const, card_univ,
    nsmul_eq_mul, show Fintype.card (BitVec 5) = 32 by decide] at h
  change ∑ i, f (ev i) ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left c1 (show 0 ≤ f 2 - 2 * f 1 + f 0 by linarith),
    mul_le_mul_of_nonneg_left c2 (show 0 ≤ (f 4 - f 2) / 2 - (f 2 - f 1) by linarith)]

end GramClip
