/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoBidisk
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The translated rational potential

Clear the powers of the exterior radius before expanding. Three linear
factors then control absolute convergence in the coefficient norm.
-/

@[expose] public section

open Filter Topology

namespace GororobaMath.Cataldo

private def Represents (F : ℂ → ℂ → ℂ) : Prop :=
  ∃ u : Bidisk, ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
    HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2)) (F t y)

private theorem basis_sum (i : ℕ × ℕ) (t y : ℂ) :
    HasSum (fun j : ℕ × ℕ => monomial i j * (t ^ j.1 * y ^ j.2)) (t ^ i.1 * y ^ i.2) := by
  apply (hasSum_ite_eq i (t ^ i.1 * y ^ i.2)).congr_fun
  intro j
  by_cases h : i = j
  · subst j
    simp [monomial]
  · simp [monomial, Ne.symm h]

private theorem constant_series (c : ℂ) : Represents (fun _ _ => c) := by
  refine ⟨c • monomial (0, 0), fun t y _ _ => ?_⟩
  simpa [mul_assoc] using (basis_sum (0, 0) t y).mul_left c

private theorem first_series : Represents (fun t _ => t) :=
  ⟨monomial (1, 0), fun t y _ _ => by simpa using basis_sum (1, 0) t y⟩

private theorem second_series : Represents (fun _ y => y) :=
  ⟨monomial (0, 1), fun t y _ _ => by simpa using basis_sum (0, 1) t y⟩

private theorem Represents.add {F G : ℂ → ℂ → ℂ} (a : Represents F) (b : Represents G) :
    Represents (fun t y => F t y + G t y) := by
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  refine ⟨u + v, fun t y ht hy => ?_⟩
  simpa [add_mul] using (hu t y ht hy).add (hv t y ht hy)

private theorem Represents.mul {F G : ℂ → ℂ → ℂ} (a : Represents F) (b : Represents G) :
    Represents (fun t y => F t y * G t y) := by
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  refine ⟨cauchyProduct u v, fun t y ht hy => ?_⟩
  obtain ⟨ev, he, _, hm⟩ := bidisk_evaluation t y ht hy
  change HasSum _ (F t y * G t y)
  rw [(hu t y ht hy).unique (he u), (hv t y ht hy).unique (he v), ← hm]
  exact he _

private theorem Represents.pow {F : ℂ → ℂ → ℂ} (a : Represents F) (n : ℕ) :
    Represents (fun t y => F t y ^ n) := by
  induction n with
  | zero => simpa using constant_series 1
  | succ n ih => simpa only [pow_succ] using ih.mul a

private theorem reciprocal_series {p : ℂ} (hp : ‖p‖ < 1) :
    Represents (fun t _ => (1 + p * t)⁻¹) := by
  let v := fun n : ℕ => (-p) ^ n • monomial (n, 0)
  have hs : Summable v := by
    apply Summable.of_norm
    simpa [v, norm_smul, mono_norm] using summable_geometric_of_lt_one (norm_nonneg _) hp
  refine ⟨∑' n, v n, fun t y ht hy => ?_⟩
  obtain ⟨ev, he, _, _⟩ := bidisk_evaluation t y ht hy
  have hpt : ‖-p * t‖ < 1 := by
    rw [norm_mul, norm_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht) hp
  have hv (n : ℕ) : ev (v n) = (-p * t) ^ n := by
    rw [mul_pow]
    simp [v, (he (monomial (n, 0))).unique (basis_sum (n, 0) t y)]
  have heq : ev (∑' n, v n) = (1 + p * t)⁻¹ := by
    rw [ev.map_tsum hs, tsum_congr hv, (hasSum_geometric_of_norm_lt_one hpt).tsum_eq]
    simp [sub_eq_add_neg]
  change HasSum _ ((1 + p * t)⁻¹)
  rw [← heq]
  exact he _


/-- Reciprocal radius factor for the pole at a translated distance d. -/
noncomputable def pole (d t : ℂ) := (1 + d * t)⁻¹

/-- The numerator of x²V(x) in homogeneous coordinates (t, 1 + h t),
where x = 1/t + h. -/
noncomputable def exteriorNumerator (C t w : ℂ) :=
  2880 * t ^ 4 + (576 * C + 14208) * t ^ 3 * w +
  (144 * C ^ 2 - 912 * C + 55936) * t ^ 2 * w ^ 2 +
  (216 * C ^ 2 - 1872 * C + 75456) * t * w ^ 3 +
  (81 * C ^ 2 - 648 * C + 31104) * w ^ 4

/-- The static constant removed before applying the inverse function theorem. -/
noncomputable def indicialBase (C : ℂ) := (C ^ 2 - 8 * C + 384) / 64

theorem real_base_ne_zero (C : ℝ) : indicialBase C ≠ 0 := by
  have hp : 0 < ((C - 4) ^ 2 + 368) / 64 := by positivity
  have he : indicialBase C = (↑(((C - 4) ^ 2 + 368) / 64 : ℝ) : ℂ) := by
    unfold indicialBase
    push_cast
    ring
  rw [he]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

/-- The scaled static potential minus its constant, plus the energy term.
The factor 5184 includes the nine from the squared third denominator. -/
noncomputable def translatedTail (C h t y : ℂ) :=
  (1 / 5184) * exteriorNumerator C t (1 + h * t) *
    pole h t ^ 2 * pole (h + 1) t ^ 2 * pole (h + 4 / 3) t ^ 2 +
  (-indicialBase C) + y ^ 2 * (1 + 4 / 3 * t * pole h t)

theorem translated_even (C h t y : ℂ) :
    translatedTail C h t (-y) = translatedTail C h t y := by
  simp [translatedTail]

theorem translated_origin (C h : ℂ) : translatedTail C h 0 0 = 0 := by
  simp only [translatedTail, pole, exteriorNumerator, indicialBase, mul_zero, add_zero, inv_one]
  ring

private theorem pole_series {ρ : ℝ} {d : ℂ} (hd : ‖d * ρ‖ < 1) :
    Represents (fun t _ => pole d (ρ * t)) := by
  simpa only [pole, mul_assoc] using reciprocal_series hd

private theorem translated_series (C h : ℂ) (ρ : ℝ)
    (h₀ : ‖h * ρ‖ < 1) (h₁ : ‖(h + 1) * ρ‖ < 1) (h₂ : ‖(h + 4 / 3) * ρ‖ < 1) :
    Represents (fun t y => translatedTail C h (ρ * t) (ρ * y)) := by
  have ht := (constant_series ρ).mul first_series
  have hy := (constant_series ρ).mul second_series
  have hw := (constant_series 1).add ((constant_series h).mul ht)
  have hn : Represents (fun t _ => exteriorNumerator C (ρ * t) (1 + h * (ρ * t))) := by
    unfold exteriorNumerator
    exact (((((constant_series _).mul (ht.pow 4)).add
      (((constant_series _).mul (ht.pow 3)).mul hw)).add
      (((constant_series _).mul (ht.pow 2)).mul (hw.pow 2))).add
      (((constant_series _).mul ht).mul (hw.pow 3))).add
      ((constant_series _).mul (hw.pow 4))
  have hp := pole_series h₀
  exact ((((((constant_series _).mul hn).mul (hp.pow 2)).mul
    ((pole_series h₁).pow 2)).mul ((pole_series h₂).pow 2)).add (constant_series _)).add
    ((hy.pow 2).mul ((constant_series _).add (((constant_series _).mul ht).mul hp)))

/-- A common coefficient radius works for every closure parameter and
every translation in a bounded set. The coefficient norm may depend on C. -/
theorem common_bidisk (M : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ C h : ℂ, ‖h‖ ≤ M → ∃ u : Bidisk, u (0, 0) = 0 ∧
      ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
        HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2))
          (translatedTail C h (ρ * t) (ρ * y)) := by
  have small : ∀ᶠ ρ : ℝ in 𝓝[>] 0, (M + 2) * ‖(ρ : ℂ)‖ < 1 := by
    have hc : Continuous (fun ρ : ℝ => (M + 2) * ‖(ρ : ℂ)‖) := by fun_prop
    exact hc.continuousWithinAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [small] with ρ hr
  intro C h hh
  have bound (d : ℂ) (hd : ‖d‖ ≤ 2) : ‖(h + d) * ρ‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((norm_add_le h d).trans (add_le_add hh hd)) (norm_nonneg _)) hr
  have ha : ‖h * ρ‖ < 1 := by simpa using bound 0 (by norm_num)
  have hb := bound 1 (by norm_num)
  have hc := bound (4 / 3) (by rw [norm_div]; norm_num)
  obtain ⟨u, hu⟩ := translated_series C h ρ ha hb hc
  refine ⟨u, ?_, hu⟩
  have H := hu 0 0 (by simp) (by simp)
  simp only [mul_zero, translated_origin] at H
  rw [← H.tsum_eq, tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨i,j⟩ hij
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by rintro rfl; exact hij (by simp [hi])
      simp [zero_pow hj]
    · simp [zero_pow hi]

/-- At every sufficiently small positive radius the whole translated tail
has absolutely summable coefficients and zero constant mode. -/
theorem translated_bidisk (C h : ℂ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ u : Bidisk, u (0, 0) = 0 ∧
      ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
        HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2))
          (translatedTail C h (ρ * t) (ρ * y)) := by
  filter_upwards [common_bidisk ‖h‖] with ρ hr using hr C h le_rfl

/-- The homogeneous expression agrees with the unscaled static quotient
and the energy correction at every regular exterior point. -/
theorem translated_equation (C h t y x : ℂ) (ht : t ≠ 0) (hx : x * t = 1 + h * t)
    (hx₀ : x ≠ 0) (hx₁ : x + 1 ≠ 0) (hx₂ : 3 * x + 4 ≠ 0) :
    translatedTail C h t y + indicialBase C =
      exteriorNumerator C 1 x /
        (576 * (x + 1) ^ 2 * (3 * x + 4) ^ 2 * x ^ 2 * t ^ 2) +
      y ^ 2 * (1 + 4 / 3 / x) := by
  have hn : exteriorNumerator C t (x * t) = t ^ 4 * exteriorNumerator C 1 x := by
    unfold exteriorNumerator
    ring
  have h₁ : 1 + (h + 1) * t = (x + 1) * t := by linear_combination -hx
  have h₂ : 1 + (h + 4 / 3) * t = (3 * x + 4) * t / 3 := by linear_combination -hx
  unfold translatedTail pole
  rw [← hx, hn, h₁, h₂]
  generalize 3 * x + 4 = z at hx₂ ⊢
  field_simp
  ring

/-- A rational bracket containing neutrality gives the two real centers
used by the complex multiplier estimate. -/
theorem neutral_gap {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) {s : ℂ}
    (hs : ‖s - ((2 * μ : ℝ) : ℂ)‖ ≤ 4 / 100) (k : ℤ) :
    1 / 20 ≤ ‖(k : ℂ) + s‖ := by
  apply complex_gap _ _ hs
  · nlinarith [sq_abs (2 * μ), abs_nonneg (2 * μ), mul_nonneg (sub_nonneg.mpr hi)
      (show 4 - C ≥ 0 by linarith)]
  · nlinarith [sq_abs (2 * μ), abs_nonneg (2 * μ), mul_nonneg (sub_nonneg.mpr lo)
      (show 4 - C ≥ 0 by linarith)]

/-- The second scaling used by the local inverse evaluates to the same
rational tail at the smaller radius, including its value at zero. -/
theorem translated_scaling (C h : ℂ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ u : Bidisk,
      Tendsto (scaledTail u) (𝓝 0) (𝓝 0) ∧
      ∀ ε t y : ℂ, ‖ε‖ ≤ 1 → ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
        HasSum (fun i : ℕ × ℕ => scaledTail u ε i * (t ^ i.1 * y ^ i.2))
          (translatedTail C h (ρ * ε * t) (ρ * ε * y)) := by
  filter_upwards [translated_bidisk C h] with ρ hr
  obtain ⟨u, hz, hu⟩ := hr
  refine ⟨u, scaled_small u, fun ε t y he ht hy => ?_⟩
  have bound (a : ℂ) (ha : ‖a‖ ≤ 1) : ‖ε * a‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans he
  rw [mul_assoc, mul_assoc (ρ : ℂ) ε y]
  apply (hu _ _ (bound t ht) (bound y hy)).congr_fun
  intro i
  rw [scaled_mode u he]
  split
  next hi =>
    subst i
    simp [show u 0 = 0 from hz]
  next =>
    rw [pow_add, mul_pow, mul_pow]
    ring

open Complex

/-- Pull back a radial solution by r = exp x and divide by the square root of r. -/
theorem complex_radial_pullback (u p : ℂ → ℂ) (x V : ℂ)
    (hu : HasDerivAt u (p (exp x)) (exp x))
    (hp : HasDerivAt p (V * u (exp x)) (exp x)) :
    let v := fun t => exp (-t / 2) * u (exp t)
    let q := fun t => exp (-t / 2) * (exp t * p (exp t) - u (exp t) / 2)
    HasDerivAt v (q x) x ∧ HasDerivAt q ((1 / 4 + exp x ^ 2 * V) * v x) x := by
  have he := Complex.hasDerivAt_exp x
  have hw := (((hasDerivAt_id' x).neg).div_const 2).cexp
  dsimp only
  constructor
  · convert hw.mul (hu.comp x he) using 1
    · funext t
      simp [Function.comp_def]
    simp only [Pi.neg_apply, Function.comp_apply]
    ring
  · convert hw.mul ((he.mul (hp.comp x he)).sub ((hu.comp x he).div_const 2)) using 1
    · funext t
      simp [Function.comp_def]
    simp only [one_div, Pi.neg_apply, Function.comp_def, Function.comp_apply, Pi.sub_apply,
      Pi.mul_apply]
    ring


/-- Conjugate the logarithmic radial equation by an exponential carrier. -/
theorem complex_carrier (p q : ℂ → ℂ) (x ν V : ℂ)
    (hp : HasDerivAt p (q x) x)
    (hq : HasDerivAt q ((V - ν ^ 2) * p x - 2 * ν * q x) x) :
    HasDerivAt (fun t => exp (ν * t) * p t)
      (exp (ν * x) * (ν * p x + q x)) x ∧
    HasDerivAt (fun t => exp (ν * t) * (ν * p t + q t))
      (V * (exp (ν * x) * p x)) x := by
  have he : HasDerivAt (fun t => exp (ν * t)) (exp (ν * x) * ν) x := by
    simpa using ((hasDerivAt_id' x).const_mul ν).cexp
  constructor
  · convert he.mul hp using 1
    ring
  · convert he.mul ((hp.const_mul ν).add hq) using 1
    simp only [Pi.add_apply]
    ring

/-- The Wronskian derivative vanishes for two solutions at the same potential. -/
theorem complex_wronskian_derivative (u v p q : ℂ → ℂ) (x V : ℂ)
    (hu : HasDerivAt u (p x) x) (hv : HasDerivAt v (q x) x)
    (hp : HasDerivAt p (V * u x) x) (hq : HasDerivAt q (V * v x) x) :
    HasDerivAt (fun t => u t * q t - p t * v t) 0 x := by
  convert (hu.mul hq).sub (hp.mul hv) using 1
  ring

/-- The static constant and the logarithmic change of variable recover
the square of the indicial root. -/
theorem indicial_identity (C : ℂ) :
    indicialBase C + 1 / 4 = 6 + (C - 4) ^ 2 / 64 := by
  unfold indicialBase
  ring

/-- Recover the radial solution from its logarithmic system at any
regular point of a local logarithm L. -/
theorem complex_radial_pushforward (v q L : ℂ → ℂ) (r V : ℂ) (hr : r ≠ 0)
    (hl : HasDerivAt L r⁻¹ r)
    (hv : HasDerivAt v (q (L r)) (L r))
    (hq : HasDerivAt q ((1 / 4 + r ^ 2 * V) * v (L r)) (L r)) :
    let u := fun t => exp (L t / 2) * v (L t)
    let p := fun t => exp (L t / 2) / t * (q (L t) + v (L t) / 2)
    HasDerivAt u (p r) r ∧ HasDerivAt p (V * u r) r := by
  have he := (hl.div_const 2).cexp
  have h := hv.comp r hl
  dsimp only
  constructor
  · convert he.mul h using 1
    · funext t
      simp [Function.comp_def]
    simp only [Function.comp_apply]
    ring
  · convert (he.div (hasDerivAt_id' r) hr).mul ((hq.comp r hl).add (h.div_const 2)) using 1
    · funext t
      simp [Function.comp_def]
    simp only [Function.comp_apply, Pi.add_apply, Pi.div_apply]
    field_simp
    ring

/-- The two correction terms satisfy all normalized equations at one input. -/
def ColumnAt (s : ℂ) (u h d : Bidisk) : Prop :=
  ∃ a b j : Bidisk →L[ℂ] Bidisk,
    (∀ i : ℕ × ℕ, let k := (i.2 : ℤ) - i.1
                  let v := (((k : ℂ) + s)⁻¹ : ℂ)
                  a (monomial i) = (v / k) • monomial i ∧
                  b (monomial i) = (if k = 0 then 0 else v) • monomial i ∧
                  j (monomial i) = (if k = 0 then v else 0) • monomial i) ∧
      h = a (u + cauchyProduct u h) - cauchyProduct (d + d) (b h) -
        cauchyProduct (s • d + cauchyProduct d d) (a h) ∧
      d = j (u + cauchyProduct u h - cauchyProduct d d) ∧
      j h = 0 ∧ s • j d = d

/-- The analytic branch, local recovery and normalized equations share
one choice of multipliers and solution maps throughout a neighborhood. -/
def ColumnBranch (s : ℂ) (H D : Bidisk → Bidisk) : Prop :=
  ∃ a b j : Bidisk →L[ℂ] Bidisk,
    (∀ i : ℕ × ℕ, let k := (i.2 : ℤ) - i.1
                  let v := (((k : ℂ) + s)⁻¹ : ℂ)
                  a (monomial i) = (v / k) • monomial i ∧
                  b (monomial i) = (if k = 0 then 0 else v) • monomial i ∧
                  j (monomial i) = (if k = 0 then v else 0) • monomial i) ∧
    AnalyticAt ℂ H 0 ∧ AnalyticAt ℂ D 0 ∧ H 0 = 0 ∧ D 0 = 0 ∧
    (∀ᶠ x : Bidisk × Bidisk × Bidisk in 𝓝 0,
      columnMap cauchyProduct a b j s x = (x.1, a x.1, j x.1) →
        (H x.1, D x.1) = x.2) ∧
    ∀ᶠ u in 𝓝 0,
      let h := H u
      let d := D u
      h = a (u + cauchyProduct u h) - cauchyProduct (d + d) (b h) -
        cauchyProduct (s • d + cauchyProduct d d) (a h) ∧
      d = j (u + cauchyProduct u h - cauchyProduct d d) ∧
      j h = 0 ∧ s • j d = d

theorem ColumnBranch.eventually {s : ℂ} {H D : Bidisk → Bidisk}
    (hb : ColumnBranch s H D) : ∀ᶠ u in 𝓝 0, ColumnAt s u (H u) (D u) := by
  obtain ⟨a, b, j, act, _, _, _, _, _, sol⟩ := hb
  filter_upwards [sol] with u hu using ⟨a, b, j, act, hu⟩

private theorem signed_branch (s : ℂ) (gap : ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + s‖) :
    ∃ H D, ColumnBranch s H D := by
  obtain ⟨a, b, j, act, H, D, rest⟩ := bidisk_columns s gap
  exact ⟨H, D, a, b, j, act, rest⟩

/-- The same radius and the same coefficient family serve both signs
of the indicial root. The smallness neighborhood can depend on C and h. -/
theorem translated_columns {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (h : ℂ) :
    ∃ H D G E, ColumnBranch (↑(2 * μ : ℝ)) H D ∧ ColumnBranch (↑(2 * -μ : ℝ)) G E ∧
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ u : Bidisk, Tendsto (scaledTail u) (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ε : ℂ in 𝓝 0,
      let v := scaledTail u ε
      ColumnAt (↑(2 * μ : ℝ)) v (H v) (D v) ∧ ColumnAt (↑(2 * -μ : ℝ)) v (G v) (E v) ∧
      ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
        HasSum (fun i : ℕ × ℕ => scaledTail u ε i * (t ^ i.1 * y ^ i.2))
          (translatedTail C h (ρ * ε * t) (ρ * ε * y)) := by
  have signed (m : ℝ) (eq : m ^ 2 = 6 + (C - 4) ^ 2 / 64) :=
    signed_branch (↑(2 * m : ℝ)) (neutral_gap lo hi eq (by norm_num))
  obtain ⟨H, D, hp⟩ := signed μ hm
  obtain ⟨G, E, hn⟩ := signed (-μ) (by simpa using hm)
  refine ⟨H, D, G, E, hp, hn, ?_⟩
  filter_upwards [translated_scaling C h] with ρ hr
  obtain ⟨u, lim, ev⟩ := hr
  refine ⟨u, lim, ?_⟩
  have unit : ∀ᶠ ε : ℂ in 𝓝 0, ‖ε‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [unit, lim.eventually hp.eventually, lim.eventually hn.eventually] with ε he p n
  exact ⟨p, n, fun t y => ev ε t y he.le⟩

/-- Solutions of the same equation preserve their Wronskian on each
connected open domain. Nonvanishing still requires independent data. -/
theorem complex_wronskian_constant {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (u v p q V : ℂ → ℂ)
    (hu : ∀ t ∈ U, HasDerivAt u (p t) t) (hv : ∀ t ∈ U, HasDerivAt v (q t) t)
    (hp : ∀ t ∈ U, HasDerivAt p (V t * u t) t) (hq : ∀ t ∈ U, HasDerivAt q (V t * v t) t)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    u x * q x - p x * v x = u y * q y - p y * v y := by
  have hd (t) (ht : t ∈ U) :=
    complex_wronskian_derivative u v p q t (V t) (hu t ht) (hv t ht) (hp t ht) (hq t ht)
  exact ho.is_const_of_deriv_eq_zero (f := fun t => u t * q t - p t * v t) hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

/-- The throat coordinate is x itself. Energy z equals three times the
squared scaled frequency. Removing 5/16 leaves zero constant term. -/
noncomputable def throatTail (C z x : ℂ) :=
  (1 / 9216) * exteriorNumerator C 1 x * pole 1 x ^ 2 * pole (3 / 4) x ^ 2 +
    z * (x ^ 2 / 3 + 4 / 9 * x) - 5 / 16

private theorem throat_series (C z : ℂ) :
    Represents (fun t _ => throatTail C z ((1 / 2) * t)) := by
  have ht := (constant_series (1 / 2)).mul first_series
  have hn : Represents (fun t _ => exteriorNumerator C 1 ((1 / 2) * t)) := by
    unfold exteriorNumerator
    exact ((((constant_series _).add ((constant_series _).mul ht)).add
      ((constant_series _).mul (ht.pow 2))).add
      ((constant_series _).mul (ht.pow 3))).add ((constant_series _).mul (ht.pow 4))
  have hp (d : ℂ) (h : ‖d * (1 / 2)‖ < 1) :
      Represents (fun t _ => pole d ((1 / 2) * t)) := by
    simpa only [pole, mul_assoc] using reciprocal_series h
  have hz := ((ht.pow 2).mul (constant_series (3 : ℂ)⁻¹)).add
    ((constant_series (4 / 9)).mul ht)
  unfold throatTail
  simp only [sub_eq_add_neg, div_eq_mul_inv]
  exact (((((constant_series _).mul hn).mul ((hp 1 (by norm_num [norm_div])).pow 2)).mul
    ((hp (3 / 4) (by norm_num [norm_mul, norm_div])).pow 2)).add
    ((constant_series _).mul hz)).add (constant_series _)

theorem throat_scaling (C z : ℂ) :
    ∃ u : Bidisk, Tendsto (scaledTail u) (𝓝 0) (𝓝 0) ∧
      ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
        HasSum (fun i : ℕ × ℕ => scaledTail u ε i * (t ^ i.1 * y ^ i.2))
          (throatTail C z (1 / 2 * ε * t)) := by
  obtain ⟨u, hu⟩ := throat_series C z
  have h0 : u 0 = 0 := by
    have h := hu 0 0 (by simp) (by simp)
    dsimp only at h
    rw [← show throatTail C z (1 / 2 * 0) = 0 by
      norm_num [throatTail, pole, exteriorNumerator], ← h.tsum_eq, tsum_eq_single (0, 0)]
    · simp; rfl
    · rintro ⟨i,j⟩ hij
      by_cases hi : i = 0
      · have hj : j ≠ 0 := by rintro rfl; exact hij (by simp [hi])
        simp [zero_pow hj]
      · simp [zero_pow hi]
  refine ⟨u, scaled_small u, ?_⟩
  intro ε he t y ht hy
  have bound (a : ℂ) (ha : ‖a‖ ≤ 1) : ‖ε * a‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans he
  rw [mul_assoc]
  apply (hu _ _ (bound t ht) (bound y hy)).congr_fun
  intro i
  rw [scaled_mode u he]
  split
  next hi => subst i; simp [h0]
  next => rw [pow_add, mul_pow, mul_pow]; ring

end GororobaMath.Cataldo
