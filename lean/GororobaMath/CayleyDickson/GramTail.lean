/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# A support test for the normalized Gram spectrum

Use the empirical measure of the squared singular values with equal mass per index.
The moment and variance inputs are hypotheses. The cutoff uses a strict inequality.
-/

@[expose] public section

namespace GramLimit

open MeasureTheory Filter Topology

theorem gramTail (μ : Measure ℝ)
    (hi : ∀ k : ℕ, k ≤ 7 → Integrable (fun x : ℝ => x ^ k) μ)
    (h0 : (∫ x : ℝ, x ^ 0 ∂μ) = 1)
    (h1 : (∫ x : ℝ, x ^ 1 ∂μ) = 1)
    (h2 : (∫ x : ℝ, x ^ 2 ∂μ) = 2)
    (h3 : (∫ x : ℝ, x ^ 3 ∂μ) = 5)
    (h4 : (∫ x : ℝ, x ^ 4 ∂μ) = 2216 / 155)
    (h5 : (∫ x : ℝ, x ^ 5 ∂μ) = 87970 / 1953)
    (h6 : (∫ x : ℝ, x ^ 6 ∂μ) = 63332348 / 413385)
    (h7 : (∫ x : ℝ, x ^ 7 ∂μ) = 5019681961 / 9035415)
    : 0 < μ (Set.Ioi (43933 / 10000)) := by
  by_contra! hz
  have ha : ∀ᵐ x ∂μ, x ≤ 43933 / 10000 := by
    apply ae_iff.mpr
    simpa only [not_le, Set.Ioi] using (nonpos_iff_eq_zero.mp hz)
  have hn : (∫ x : ℝ,
      (-234118957 : ℝ) * x ^ 0 +
      (4376472932 : ℝ) * x ^ 1 +
      (-25515084942 : ℝ) * x ^ 2 +
      (48924874624 : ℝ) * x ^ 3 +
      (-42504028293 : ℝ) * x ^ 4 +
      (18330041692 : ℝ) * x ^ 5 +
      (-3811355508 : ℝ) * x ^ 6 +
      (302760000 : ℝ) * x ^ 7 ∂μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ha] with x hx
    change _ ≤ (0 : ℝ)
    have hs := mul_nonpos_of_nonpos_of_nonneg
      (show 10000 * x - 43933 ≤ 0 by linarith)
      (sq_nonneg (174 * x ^ 3 - 713 * x ^ 2 + 674 * x - 73))
    convert hs using 1
    ring
  have i0 := (hi 0 (by decide)).const_mul (-234118957 : ℝ)
  have i1 := (hi 1 (by decide)).const_mul (4376472932 : ℝ)
  have i2 := (hi 2 (by decide)).const_mul (-25515084942 : ℝ)
  have i3 := (hi 3 (by decide)).const_mul (48924874624 : ℝ)
  have i4 := (hi 4 (by decide)).const_mul (-42504028293 : ℝ)
  have i5 := (hi 5 (by decide)).const_mul (18330041692 : ℝ)
  have i6 := (hi 6 (by decide)).const_mul (-3811355508 : ℝ)
  have i7 := (hi 7 (by decide)).const_mul (302760000 : ℝ)
  have addTerms {f g : ℝ → ℝ} (a : Integrable f μ) (b : Integrable g μ) :
      Integrable (fun x => f x + g x) μ := a.add b
  have s1 := addTerms i0 i1
  have s2 := addTerms s1 i2
  have s3 := addTerms s2 i3
  have s4 := addTerms s3 i4
  have s5 := addTerms s4 i5
  have s6 := addTerms s5 i6
  rw [integral_add s6 i7] at hn
  rw [integral_add s5 i6] at hn
  rw [integral_add s4 i5] at hn
  rw [integral_add s3 i4] at hn
  rw [integral_add s2 i3] at hn
  rw [integral_add s1 i2] at hn
  rw [integral_add i0 i1] at hn
  simp only [integral_const_mul, h0, h1, h2, h3, h4, h5, h6, h7] at hn
  norm_num at hn

/-- The square of the cubic `Q` over `Q 4 ^ 2` majorizes the indicator of `x > 4` on the whole
line, because `Q (4 + y) - Q 4` has positive coefficients; integrating it against the moments
zero to six bounds the mass beyond four. -/
theorem gramUpper (μ : Measure ℝ)
    (hi : ∀ k : ℕ, k ≤ 6 → Integrable (fun x : ℝ => x ^ k) μ)
    (h0 : (∫ x : ℝ, x ^ 0 ∂μ) = 1)
    (h1 : (∫ x : ℝ, x ^ 1 ∂μ) = 1)
    (h2 : (∫ x : ℝ, x ^ 2 ∂μ) = 2)
    (h3 : (∫ x : ℝ, x ^ 3 ∂μ) = 5)
    (h4 : (∫ x : ℝ, x ^ 4 ∂μ) = 2216 / 155)
    (h5 : (∫ x : ℝ, x ^ 5 ∂μ) = 87970 / 1953)
    (h6 : (∫ x : ℝ, x ^ 6 ∂μ) = 63332348 / 413385) :
    μ.real (Set.Ioi 4) ≤ 5637793722697 / 195379853383612 := by
  have i0 := (hi 0 (by decide)).const_mul (146864567601519715984 : ℝ)
  have i1 := (hi 1 (by decide)).const_mul (-339110876064453248892720 : ℝ)
  have i2 := (hi 2 (by decide)).const_mul (196373673118888459503393060 : ℝ)
  have i3 := (hi 3 (by decide)).const_mul (-717823136087428046728169880 : ℝ)
  have i4 := (hi 4 (by decide)).const_mul (898047508995476647504836300 : ℝ)
  have i5 := (hi 5 (by decide)).const_mul (-440580858531312794627442600 : ℝ)
  have i6 := (hi 6 (by decide)).const_mul (73786128461366423650517025 : ℝ)
  have addTerms {f g : ℝ → ℝ} (a : Integrable f μ) (b : Integrable g μ) :
      Integrable (fun x => f x + g x) μ := a.add b
  have s1 := addTerms i0 i1
  have s2 := addTerms s1 i2
  have s3 := addTerms s2 i3
  have s4 := addTerms s3 i4
  have s5 := addTerms s4 i5
  have s6 := addTerms s5 i6
  have one : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by simpa using hi 0 (by decide)
  have flag := (one.indicator (measurableSet_Ioi (a := (4 : ℝ)))).const_mul
    ((195379853383612 : ℝ) ^ 2)
  have hm : (∫ x, (195379853383612 : ℝ) ^ 2 * (Set.Ioi (4 : ℝ)).indicator (fun _ => 1) x ∂μ) ≤
      ∫ x : ℝ,
        (146864567601519715984 : ℝ) * x ^ 0 +
        (-339110876064453248892720 : ℝ) * x ^ 1 +
        (196373673118888459503393060 : ℝ) * x ^ 2 +
        (-717823136087428046728169880 : ℝ) * x ^ 3 +
        (898047508995476647504836300 : ℝ) * x ^ 4 +
        (-440580858531312794627442600 : ℝ) * x ^ 5 +
        (73786128461366423650517025 : ℝ) * x ^ 6 ∂μ := by
    refine integral_mono flag s6 (fun x => ?_)
    dsimp only
    have hq : (146864567601519715984 : ℝ) * x ^ 0 +
        (-339110876064453248892720 : ℝ) * x ^ 1 +
        (196373673118888459503393060 : ℝ) * x ^ 2 +
        (-717823136087428046728169880 : ℝ) * x ^ 3 +
        (898047508995476647504836300 : ℝ) * x ^ 4 +
        (-440580858531312794627442600 : ℝ) * x ^ 5 +
        (73786128461366423650517025 : ℝ) * x ^ 6 =
        (8589885241455 * x ^ 3 - 25645328554860 * x ^ 2 + 13991143394370 * x -
          12118769228) ^ 2 := by ring
    rw [hq]
    by_cases h : 4 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), mul_one]
      obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le h.le
      have hQ : (195379853383612 : ℝ) ≤
          8589885241455 * (4 + y) ^ 3 - 25645328554860 * (4 + y) ^ 2 +
            13991143394370 * (4 + y) - 12118769228 := by
        nlinarith [pow_nonneg hy 2, pow_nonneg hy 3]
      exact pow_le_pow_left₀ (by norm_num) hQ 2
    · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp h), mul_zero]
      exact sq_nonneg _
  rw [integral_add s5 i6] at hm
  rw [integral_add s4 i5] at hm
  rw [integral_add s3 i4] at hm
  rw [integral_add s2 i3] at hm
  rw [integral_add s1 i2] at hm
  rw [integral_add i0 i1] at hm
  simp only [integral_const_mul, h0, h1, h2, h3, h4, h5, h6,
    integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one] at hm
  norm_num at hm
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem radialVarianceBound {a b r s c : ℝ} (hr : 1 ≤ r)
    (hs : r ^ 2 ≤ s) (hc : 0 ≤ c) (h : b - a ^ 2 ≤ c) :
    b / s - (a / r) ^ 2 ≤ c := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hs1 : 1 ≤ s := hr2.trans hs
  have hs0 : 0 < s := by linarith
  rw [div_pow]
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg a) (by linarith : 0 < r ^ 2) hs
  calc
    _ ≤ b / s - a ^ 2 / s := sub_le_sub_left hdiv _
    _ = (b - a ^ 2) / s := (sub_div _ _ _).symm
    _ ≤ c := (div_le_iff₀ hs0).mpr (h.trans (le_mul_of_one_le_right hc hs1))

theorem sphereStep {d : ℕ} (i : Fin d) (b M : Fin d → ℝ) (lower : ℝ)
    (unitSum : ∑ j, M j = lower)
    (rotation : ∀ j, j ≠ i → (2 * b j + 1) * M i = (2 * b i + 1) * M j) :
    (d + 2 * ∑ j, b j : ℝ) * M i = (2 * b i + 1) * lower := by
  have allPairs (j : Fin d) : (2 * b j + 1) * M i = (2 * b i + 1) * M j := by
    by_cases e : j = i
    · rw [e]
    · exact rotation j e
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => allPairs j)
  rw [← Finset.sum_mul, ← Finset.mul_sum, unitSum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, add_comm] at h
  exact h

/-- The integer scaling preserves the sign of the test on either side of the cutoff. -/
noncomputable def witness (x : ℝ) : ℝ :=
  (10000 * x - 43933) * (174 * x ^ 3 - 713 * x ^ 2 + 674 * x - 73) ^ 2

theorem witness_upper (x : ℝ) (hx : 43933 / 10000 < x) :
    witness x ≤ 40000000000 * x ^ 7 := by
  have h1 : 1 ≤ x := by linarith
  have h2 : x ≤ x ^ 2 := by nlinarith
  have h3 : x ^ 2 ≤ x ^ 3 := by nlinarith
  have hb : (174 * x ^ 3 - 713 * x ^ 2 + 674 * x - 73) ^ 2 ≤ (2000 * x ^ 3) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith : 0 ≤ 2000 * x ^ 3)]
                     exact abs_le.mpr ⟨by linarith, by linarith⟩)
  unfold witness
  calc
    _ ≤ 10000 * x * (2000 * x ^ 3) ^ 2 :=
      mul_le_mul (by linarith) hb (sq_nonneg _) (by linarith)
    _ = _ := by ring

/-- Truncate the positive part at R. The eighth moment controls the rest. -/
theorem witness_truncate (R x : ℝ) (hr : 0 < R) :
    witness x ≤ 40000000000 / R * x ^ 8 +
      (Set.Ioi (43933 / 10000 : ℝ)).indicator (fun _ => 40000000000 * R ^ 7) x := by
  have hp : 0 ≤ 40000000000 / R * x ^ 8 := by positivity
  by_cases hx : 43933 / 10000 < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    apply (witness_upper x hx).trans
    rcases le_total x R with h | h
    · exact le_add_of_nonneg_of_le hp
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h 7) (by norm_num))
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      calc
        _ ≤ 40000000000 * x ^ 7 * x :=
          mul_le_mul_of_nonneg_left h (by have : 0 < x := by linarith
                                          positivity)
        _ = _ := by ring
  · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hx), add_zero]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (show 10000 * x - 43933 ≤ 0 by linarith) (sq_nonneg _)) hp

theorem witness_integral_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : Integrable witness μ) (he : Integrable (fun x : ℝ => x ^ 8) μ)
    (R : ℝ) (hr : 0 < R) :
    (∫ x, witness x ∂μ) ≤ 40000000000 / R * (∫ x : ℝ, x ^ 8 ∂μ) +
      μ.real (Set.Ioi (43933 / 10000)) * (40000000000 * R ^ 7) := by
  have a := he.const_mul (40000000000 / R)
  have b := (integrable_const (μ := μ) (40000000000 * R ^ 7)).indicator
    (measurableSet_Ioi (a := (43933 / 10000 : ℝ)))
  have h := integral_mono hi (a.add b) (fun x => witness_truncate R x hr)
  rw [integral_add' a b, integral_const_mul, integral_indicator_const _ measurableSet_Ioi,
    smul_eq_mul] at h
  exact h

/-- A bounded eighth moment and convergence through seven force a uniform
positive fraction above the cutoff, without a uniqueness assumption. -/
theorem eventual_tail (μ : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (μ n)]
    (hi : ∀ n k : ℕ, k ≤ 8 → Integrable (fun x : ℝ => x ^ k) (μ n))
    (he : ∀ᶠ n in atTop, (∫ x : ℝ, x ^ 8 ∂μ n) ≤ 2027026)
    (h0 : Tendsto (fun n => ∫ x : ℝ, x ^ 0 ∂μ n) atTop (𝓝 (1)))
    (h1 : Tendsto (fun n => ∫ x : ℝ, x ^ 1 ∂μ n) atTop (𝓝 (1)))
    (h2 : Tendsto (fun n => ∫ x : ℝ, x ^ 2 ∂μ n) atTop (𝓝 (2)))
    (h3 : Tendsto (fun n => ∫ x : ℝ, x ^ 3 ∂μ n) atTop (𝓝 (5)))
    (h4 : Tendsto (fun n => ∫ x : ℝ, x ^ 4 ∂μ n) atTop (𝓝 (2216 / 155)))
    (h5 : Tendsto (fun n => ∫ x : ℝ, x ^ 5 ∂μ n) atTop (𝓝 (87970 / 1953)))
    (h6 : Tendsto (fun n => ∫ x : ℝ, x ^ 6 ∂μ n) atTop (𝓝 (63332348 / 413385)))
    (h7 : Tendsto (fun n => ∫ x : ℝ, x ^ 7 ∂μ n) atTop (𝓝 (5019681961 / 9035415)))
    : ∀ᶠ n in atTop, 1 / 10 ^ 154 ≤ (μ n).real (Set.Ioi (43933 / 10000)) := by
  have ht := (((((((h0.const_mul (-234118957 : ℝ)).add
    (h1.const_mul (4376472932 : ℝ))).add
    (h2.const_mul (-25515084942 : ℝ))).add
    (h3.const_mul (48924874624 : ℝ))).add
    (h4.const_mul (-42504028293 : ℝ))).add
    (h5.const_mul (18330041692 : ℝ))).add
    (h6.const_mul (-3811355508 : ℝ))).add
    (h7.const_mul (302760000 : ℝ))
  have hp := ht.eventually (Ioi_mem_nhds (show (1 / 100 : ℝ) <
      (-234118957) * (1) +
      (4376472932) * (1) +
      (-25515084942) * (2) +
      (48924874624) * (5) +
      (-42504028293) * (2216 / 155) +
      (18330041692) * (87970 / 1953) +
      (-3811355508) * (63332348 / 413385) +
      (302760000) * (5019681961 / 9035415) by norm_num))
  filter_upwards [he, hp] with n hn hw
  have hi' := hi n
  have i0 := (hi' 0 (by decide)).const_mul (-234118957 : ℝ)
  have i1 := (hi' 1 (by decide)).const_mul (4376472932 : ℝ)
  have i2 := (hi' 2 (by decide)).const_mul (-25515084942 : ℝ)
  have i3 := (hi' 3 (by decide)).const_mul (48924874624 : ℝ)
  have i4 := (hi' 4 (by decide)).const_mul (-42504028293 : ℝ)
  have i5 := (hi' 5 (by decide)).const_mul (18330041692 : ℝ)
  have i6 := (hi' 6 (by decide)).const_mul (-3811355508 : ℝ)
  have i7 := (hi' 7 (by decide)).const_mul (302760000 : ℝ)
  have addTerms {f g : ℝ → ℝ} (a : Integrable f (μ n)) (b : Integrable g (μ n)) :
      Integrable (fun x => f x + g x) (μ n) := a.add b
  have s1 := addTerms i0 i1
  have s2 := addTerms s1 i2
  have s3 := addTerms s2 i3
  have s4 := addTerms s3 i4
  have s5 := addTerms s4 i5
  have s6 := addTerms s5 i6
  have eq : witness = fun x : ℝ =>
      (-234118957 : ℝ) * x ^ 0 +
      (4376472932 : ℝ) * x ^ 1 +
      (-25515084942 : ℝ) * x ^ 2 +
      (48924874624 : ℝ) * x ^ 3 +
      (-42504028293 : ℝ) * x ^ 4 +
      (18330041692 : ℝ) * x ^ 5 +
      (-3811355508 : ℝ) * x ^ 6 +
      (302760000 : ℝ) * x ^ 7 := by
    funext x
    unfold witness
    ring
  have hwit : Integrable witness (μ n) := by
    rw [eq]
    exact addTerms s6 i7
  have h := witness_integral_bound (μ n) hwit (hi' 8 le_rfl) (10 ^ 20) (by norm_num)
  rw [eq] at h
  rw [integral_add s6 i7] at h
  rw [integral_add s5 i6] at h
  rw [integral_add s4 i5] at h
  rw [integral_add s3 i4] at h
  rw [integral_add s2 i3] at h
  rw [integral_add s1 i2] at h
  rw [integral_add i0 i1] at h
  simp only [integral_const_mul] at h
  have hw' := Set.mem_Ioi.mp hw
  linarith only [hn, h, hw']

end GramLimit
