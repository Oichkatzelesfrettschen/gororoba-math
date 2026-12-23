/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoExterior
public import GororobaMath.Analysis.CataldoWigner
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Absolute convergence on the scaled bidisk

Extend the action on individual monomials to all absolutely summable
coefficient families. Addition of the two indices gives the Cauchy product.
The integer gap bounds the diagonal multipliers on the complement of the
resonance, uniformly over both signs of the indicial root.
-/

@[expose] public section

open scoped lp
open Filter Topology

namespace GororobaMath.Cataldo

/-- Coefficients in the two scaled variables, with the sum norm. -/
noncomputable abbrev Bidisk := ℓ¹(ℕ × ℕ, ℂ)

/-- The monomial of bidegree i. -/
noncomputable def monomial (i : ℕ × ℕ) : Bidisk := lp.single 1 i 1

private theorem sum_norm (f : Bidisk) : HasSum (fun i => ‖f i‖) ‖f‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) f

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (K : ℕ × ℕ → F) {B : ℝ} (hK : ∀ i, ‖K i‖ ≤ B)

omit [CompleteSpace F] in
include hK in
private theorem majorized (f : Bidisk) :
    HasSum (fun i => ‖f i‖ * B) (‖f‖ * B) ∧
    ∀ i, ‖f i • K i‖ ≤ ‖f i‖ * B := by
  refine ⟨(sum_norm f).mul_right B, fun i => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hK i) (norm_nonneg _)

include hK in
theorem lift_summable (f : Bidisk) : Summable (fun i => f i • K i) := by
  obtain ⟨hs, hb⟩ := majorized K hK f
  exact Summable.of_norm_bounded hs.summable hb

omit [CompleteSpace F] in
include hK in
theorem lift_norm (f : Bidisk) : ‖∑' i, f i • K i‖ ≤ B * ‖f‖ := by
  obtain ⟨hs, hb⟩ := majorized K hK f
  rw [mul_comm]
  exact (norm_tsum_le_tsum_norm (hs.summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hb)).trans ((Summable.tsum_le_tsum hb
      (hs.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb) hs.summable).trans_eq hs.tsum_eq)

/-- Extend a uniformly bounded family by absolute summation. -/
noncomputable def liftFamily (h : ∀ i, ‖K i‖ ≤ B) : Bidisk →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' i, f i • K i
      map_add' := by
        intro f g
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (lift_summable K h f).tsum_add (lift_summable K h g)
      map_smul' := by
        intro c f
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact (lift_summable K h f).tsum_const_smul c }
    B (lift_norm K h)

private theorem lift_monomial (h : ∀ i, ‖K i‖ ≤ B) (i : ℕ × ℕ) :
    liftFamily K h (monomial i) = K i := by
  change ∑' j, monomial i j • K j = K i
  rw [tsum_eq_single i]
  · simp [monomial]
  · intro j hj
    simp [monomial, Pi.single_eq_of_ne hj]

end Extension

theorem mono_norm (i : ℕ × ℕ) : ‖monomial i‖ = 1 := by
  unfold monomial
  rw [lp.norm_single zero_lt_one, norm_one]

/-- Multiply by a single monomial. -/
noncomputable def shift (i : ℕ × ℕ) : Bidisk →L[ℂ] Bidisk :=
  liftFamily (fun j => monomial (i + j)) (fun _ => (mono_norm _).le)

theorem shift_norm (i : ℕ × ℕ) : ‖shift i‖ ≤ 1 :=
  (shift i).opNorm_le_bound zero_le_one (lift_norm _ (fun _ => (mono_norm _).le))

/-- Bilinear multiplication of convergent series. -/
noncomputable def cauchyProduct : Bidisk →L[ℂ] Bidisk →L[ℂ] Bidisk :=
  liftFamily shift shift_norm

/-- The product sends two monomials to their summed bidegree. -/
theorem cauchy_monomial (i j : ℕ × ℕ) :
    cauchyProduct (monomial i) (monomial j) = monomial (i + j) := by
  unfold cauchyProduct
  rw [lift_monomial]
  unfold shift
  rw [lift_monomial]

/-- The coefficient multiplier with symbol w. -/
noncomputable def multiplier {B : ℝ} (w : ℤ → ℂ) (hw : ∀ k, ‖w k‖ ≤ B) : Bidisk →L[ℂ] Bidisk :=
  liftFamily (fun i => (w (i.2 - (i.1 : ℤ)) : ℂ) • monomial i) (B := B) (by
    intro i
    rw [norm_smul, mono_norm, mul_one]
    exact hw _)

/-- Weight j − i on the monomial tⁱ yʲ. -/
theorem multiplier_mode {B : ℝ} (w : ℤ → ℂ) (hw : ∀ k, ‖w k‖ ≤ B) (i : ℕ × ℕ) :
    multiplier w hw (monomial i) = (w (i.2 - (i.1 : ℤ)) : ℂ) • monomial i :=
  lift_monomial _ _ i

/-- Both signs of the indicial gap stay separated from every integer. -/
theorem strip_gap {s : ℝ} (lo : 49 / 10 ≤ |s|) (hi : |s| ≤ 491 / 100)
    (k : ℤ) : 9 / 100 ≤ |(k : ℝ) + s| := by
  have aux (n : ℤ) : 9 / 100 ≤ |(n : ℝ) + abs s| := by
    by_cases hn : n = 0
    · subst n
      rw [Int.cast_zero, zero_add, abs_abs]
      linarith
    have h := gap (|s| / 2) (by linarith) (by linarith) n
    rw [show ((n : ℝ) + |s| / 2) ^ 2 - (|s| / 2) ^ 2 = ((n : ℝ) + |s|) * n by ring,
      abs_mul] at h
    exact le_of_mul_le_mul_right h (abs_pos.mpr (by exact_mod_cast hn))
  rcases le_total 0 s with hs | hs
  · simpa only [abs_of_nonneg hs] using aux k
  · have ht := aux (-k)
    rw [Int.cast_neg, abs_of_nonpos hs, ← neg_add, abs_neg] at ht
    exact ht

/-- A perturbation of radius 0.04 leaves a gap of at least 0.05. -/
theorem complex_gap {r : ℝ} (lo : 49 / 10 ≤ |r|) (hi : |r| ≤ 491 / 100)
    {s : ℂ} (hr : ‖s - r‖ ≤ 4 / 100) (k : ℤ) : 1 / 20 ≤ ‖(k : ℂ) + s‖ := by
  have h : 9 / 100 ≤ ‖(k : ℂ) + r‖ := by
    simpa only [Complex.ofReal_add, Complex.ofReal_intCast] using
      (show 9 / 100 ≤ ‖(((k : ℝ) + r : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact strip_gap lo hi k)
  have ht := norm_sub_le ((k : ℂ) + s) (s - r)
  rw [show (k : ℂ) + s - (s - r) = k + r by abel] at ht
  linarith

private theorem ext_monomials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : Bidisk →L[ℂ] F} (h : ∀ i, f (monomial i) = g (monomial i)) : f = g := by
  apply lp.ext_continuousLinearMap (by simp)
  intro i
  apply ContinuousLinearMap.ext
  intro c
  have hs : lp.single (E := fun _ : ℕ × ℕ => ℂ) 1 i c = c • monomial i := by
    ext j
    by_cases hj : j = i
    · simp [hj, monomial]
    · simp [monomial, Pi.single_eq_of_ne hj]
  change f (lp.single 1 i c) = g (lp.single 1 i c)
  rw [hs, map_smul, map_smul, h]

/-- Point evaluation on the closed bidisk preserves the Cauchy product.
The series converges absolutely even on the distinguished boundary. -/
theorem bidisk_evaluation (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ ev : Bidisk →L[ℂ] ℂ,
      (∀ f : Bidisk, HasSum (fun i : ℕ × ℕ => f i * (t ^ i.1 * y ^ i.2)) (ev f)) ∧
      (∀ f : Bidisk, Summable (fun i : ℕ × ℕ => ‖f i * (t ^ i.1 * y ^ i.2)‖)) ∧
      ∀ f g, ev (cauchyProduct f g) = ev f * ev g := by
  let K := fun i : ℕ × ℕ => t ^ i.1 * y ^ i.2
  have hk : ∀ i, ‖K i‖ ≤ 1 := by
    intro i
    unfold K
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hy)).trans (pow_le_one₀ (norm_nonneg _) ht)
  let ev := liftFamily K hk
  have hev (i) : ev (monomial i) = K i := lift_monomial K hk i
  refine ⟨ev, fun f => (lift_summable K hk f).hasSum, ?_, ?_⟩
  · intro f
    obtain ⟨hs, hb⟩ := majorized K hk f
    exact hs.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  · intro f g
    have shift_eval (i) : ev.comp (cauchyProduct (monomial i)) = K i • ev := by
      apply ext_monomials
      intro j
      change ev (cauchyProduct (monomial i) (monomial j)) = K i * ev (monomial j)
      rw [cauchy_monomial, hev, hev]
      simp only [K, Prod.fst_add, Prod.snd_add, pow_add]
      ring
    have he : ev.comp (cauchyProduct.flip g) = ev g • ev := by
      apply ext_monomials
      intro i
      change ev.comp (cauchyProduct (monomial i)) g = ev g * ev (monomial i)
      rw [shift_eval, hev, smul_apply, smul_eq_mul, mul_comm]
    change (ev.comp (cauchyProduct.flip g)) f = _
    rw [he, smul_apply, smul_eq_mul, mul_comm]

/-- A diagonal factor preserves each integer weight, so multiplication by
its image commutes with every bounded weight multiplier. -/
theorem diagonal_commutes (p j : Bidisk →L[ℂ] Bidisk) (w : ℤ → ℂ)
    (hp : ∀ i : ℕ × ℕ, p (monomial i) = w ((i.2 : ℤ) - i.1) • monomial i)
    (hj : ∀ i : ℕ × ℕ, ∃ z : ℂ, j (monomial i) =
      (if (i.2 : ℤ) - i.1 = 0 then z else 0) • monomial i) (f g : Bidisk) :
    p (cauchyProduct (j f) g) = cauchyProduct (j f) (p g) := by
  have hm (i : ℕ × ℕ) : p.comp (cauchyProduct (j (monomial i))) =
      (cauchyProduct (j (monomial i))).comp p := by
    apply ext_monomials
    intro k
    obtain ⟨z, hz⟩ := hj i
    simp only [ContinuousLinearMap.comp_apply, hz, map_smul,
      smul_apply, hp, cauchy_monomial]
    split
    next h =>
      rw [show ((i + k).2 : ℤ) - (i + k).1 = (k.2 : ℤ) - k.1 by
        simp only [Prod.snd_add, Prod.fst_add, Nat.cast_add]
        omega]
      exact smul_comm _ _ _
    next => simp
  have h : p.comp ((cauchyProduct.flip g).comp j) =
      (cauchyProduct.flip (p g)).comp j := by
    apply ext_monomials
    intro i
    exact DFunLike.congr_fun (hm i) g
  exact DFunLike.congr_fun h f

/-- The correction has zero diagonal and the exponent lies on the
diagonal. The projection j includes the factor 1/s. -/
theorem column_normalization (a b j : Bidisk →L[ℂ] Bidisk) (s : ℂ)
    (hm : ∀ i : ℕ × ℕ, let n := (i.2 : ℤ) - i.1
                       ∃ z : ℂ, a (monomial i) = (z / n) • monomial i ∧
                         b (monomial i) = (if n = 0 then 0 else z) • monomial i ∧
                         j (monomial i) = (if n = 0 then s⁻¹ else 0) • monomial i)
    (u h d : Bidisk)
    (hh : h = a (u + cauchyProduct u h) - cauchyProduct (d + d) (b h) -
      cauchyProduct (s • d + cauchyProduct d d) (a h))
    (hd : d = j (u + cauchyProduct u h - cauchyProduct d d)) (hs : s ≠ 0) :
    j h = 0 ∧ s • j d = d := by
  let w := fun n : ℤ => if n = 0 then s⁻¹ else 0
  have hj (i) : j (monomial i) = w ((i.2 : ℤ) - i.1) • monomial i :=
    (hm i).choose_spec.2.2
  have ha : j.comp a = 0 := by
    apply ext_monomials
    intro i
    obtain ⟨z, hz, _⟩ := hm i
    by_cases he : (i.2 : ℤ) - i.1 = 0 <;> simp [hz, hj, w, he]
  have hb : j.comp b = 0 := by
    apply ext_monomials
    intro i
    obtain ⟨z, _, hz, _⟩ := hm i
    by_cases he : (i.2 : ℤ) - i.1 = 0 <;> simp [hz, hj, w, he]
  have hsq : s • j.comp j = j := by
    apply ext_monomials
    intro i
    by_cases he : (i.2 : ℤ) - i.1 = 0 <;> simp [hj, w, he, smul_smul, hs]
  have hfix : s • j d = d := by
    conv_lhs => rw [hd]
    exact (DFunLike.congr_fun hsq _).trans hd.symm
  have hc (g) : j (cauchyProduct d g) = cauchyProduct d (j g) := by
    rw [hd]
    exact diagonal_commutes j j w hj (fun i => ⟨s⁻¹, hj i⟩) _ _
  have he : s • j (s • d + cauchyProduct d d) = s • d + cauchyProduct d d := by
    rw [map_add, map_smul, hc, smul_add, hfix, ← map_smul, hfix]
  refine ⟨?_, hfix⟩
  have hc' (g) : j (cauchyProduct (s • d + cauchyProduct d d) g) =
      cauchyProduct (s • d + cauchyProduct d d) (j g) := by
    generalize s • d + cauchyProduct d d = e at *
    rw [← he, map_smul, smul_apply, map_smul,
      diagonal_commutes j j w hj (fun i => ⟨s⁻¹, hj i⟩)]
    rfl
  have hja (x) : j (a x) = 0 := DFunLike.congr_fun ha x
  have hjb (x) : j (b x) = 0 := DFunLike.congr_fun hb x
  conv_lhs => rw [hh]
  rw [map_sub, hc', hja, map_zero]
  simp only [map_sub, map_add, add_apply, hc, hja, hjb,
    map_zero, add_zero, sub_zero]

/-- The three symbols implement the inverse, its logarithmic derivative
and the scaled resonant projection. Division at zero gives zero for a. -/
theorem bidisk_columns (s : ℂ) (gap : ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + s‖) :
    ∃ a b j : Bidisk →L[ℂ] Bidisk,
      (∀ i : ℕ × ℕ, let k := (i.2 : ℤ) - i.1
                    let u := (((k : ℂ) + s)⁻¹ : ℂ)
                    a (monomial i) = (u / k) • monomial i ∧
                    b (monomial i) = (if k = 0 then 0 else u) • monomial i ∧
                    j (monomial i) = (if k = 0 then u else 0) • monomial i) ∧
      ∃ H D : Bidisk → Bidisk, AnalyticAt ℂ H 0 ∧ AnalyticAt ℂ D 0 ∧
        H 0 = 0 ∧ D 0 = 0 ∧
        (∀ᶠ x : Bidisk × Bidisk × Bidisk in 𝓝 0,
          columnMap cauchyProduct a b j s x = (x.1, a x.1, j x.1) →
            (H x.1, D x.1) = x.2) ∧
        ∀ᶠ u in 𝓝 0, let h := H u
                       let d := D u
                       h = a (u + cauchyProduct u h) - cauchyProduct (d + d) (b h) -
                         cauchyProduct ((s : ℂ) • d + cauchyProduct d d) (a h) ∧
                       d = j (u + cauchyProduct u h - cauchyProduct d d) ∧
                       j h = 0 ∧ (s : ℂ) • j d = d := by
  let w := fun k : ℤ => ((k : ℂ) + s)⁻¹
  have hw : ∀ k, ‖w k‖ ≤ 20 := by
    intro k
    unfold w
    rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith [gap k] : 0 < ‖(k : ℂ) + s‖)]
    linarith [gap k]
  let a := multiplier (B := 20) (fun k => w k / k) (by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    have hn : 1 ≤ |k| := Int.one_le_abs hk
    have hn' : 1 ≤ |(k : ℝ)| := by exact_mod_cast hn
    rw [norm_div, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_self (norm_nonneg _) hn').trans (hw k))
  let b := multiplier (B := 20) (fun k => if k = 0 then 0 else w k) (by
    intro k
    split
    · norm_num
    · exact hw k)
  let j := multiplier (B := 20) (fun k => if k = 0 then w k else 0) (by
    intro k
    split
    · exact hw k
    · norm_num)
  refine ⟨a, b, j, ?_, ?_⟩
  · intro i
    by_cases hk : (i.2 : ℤ) - i.1 = 0 <;> simp [a, b, j, multiplier_mode, w, hk]
  obtain ⟨G, ha, hz, hl, he⟩ := exterior_columns cauchyProduct a b j s
  let P := fun u => G (u, a u, j u)
  have hp : AnalyticAt ℂ P 0 := by
    have hin := (analyticAt_id (𝕜 := ℂ) (z := (0 : Bidisk))).prod
      ((a.analyticAt _).prod (j.analyticAt _))
    exact AnalyticAt.comp (by simpa using! ha) hin
  refine ⟨fun u => (P u).2.1, fun u => (P u).2.2,
    analyticAt_fst.comp (analyticAt_snd.comp hp),
    analyticAt_snd.comp (analyticAt_snd.comp hp), ?_, ?_, ?_, ?_⟩
  · simpa [P] using! congrArg (fun x : Bidisk × Bidisk × Bidisk => x.2.1) hz
  · simpa [P] using! congrArg (fun x : Bidisk × Bidisk × Bidisk => x.2.2) hz
  · filter_upwards [hl] with x hx
    intro h
    rw [h] at hx
    exact congrArg Prod.snd hx
  have hs : (s : ℂ) ≠ 0 := by
    have h := gap 0
    rw [Int.cast_zero, zero_add] at h
    exact norm_pos_iff.mp (by linarith)
  filter_upwards [he] with u hu
  refine ⟨hu.2.1, hu.2.2, column_normalization a b j s ?_ u _ _ hu.2.1 hu.2.2 hs⟩
  intro i
  refine ⟨(w ((i.2 : ℤ) - i.1) : ℂ), ?_⟩
  by_cases hk : (i.2 : ℤ) - i.1 = 0 <;> simp [a, b, j, multiplier_mode, w, hk]

/-- Scale both variables in the nonconstant part of the potential. -/
noncomputable def scaledTail (u : Bidisk) (ε : ℂ) : Bidisk :=
  ∑' i : ℕ × ℕ, u i • (if i = 0 then (0 : Bidisk)
    else ε ^ (i.1 + i.2) • monomial i)

private theorem scaled_mode_bound {ε : ℂ} (he : ‖ε‖ ≤ 1) :
    ∀ i : ℕ × ℕ, ‖if i = 0 then (0 : Bidisk)
      else ε ^ (i.1 + i.2) • monomial i‖ ≤ ‖ε‖ := by
  intro i
  split
  · rw [norm_zero]
    exact norm_nonneg _
  next hi =>
    have h : 1 ≤ i.1 + i.2 := by
      by_contra! h
      exact hi (Prod.ext (show i.1 = 0 by omega) (show i.2 = 0 by omega))
    rw [norm_smul, mono_norm, mul_one, norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg _) he h).trans_eq (pow_one _)

/-- Rescaling multiplies each nonconstant coefficient by the corresponding
power of the scale. -/
theorem scaled_mode (u : Bidisk) {ε : ℂ} (he : ‖ε‖ ≤ 1) (i : ℕ × ℕ) :
    scaledTail u ε i = if i = 0 then 0 else u i * ε ^ (i.1 + i.2) := by
  let K := fun j : ℕ × ℕ => if j = 0 then (0 : Bidisk)
    else ε ^ (j.1 + j.2) • monomial j
  let e := lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 1 i
  change e (∑' j, u j • K j) = _
  rw [e.map_tsum (lift_summable K (scaled_mode_bound he) u), tsum_eq_single i]
  · change (u i • K i) i = _
    by_cases hi : i = 0 <;> simp [K, hi, monomial]
  · intro j hj
    change (u j • K j) i = 0
    by_cases h : j = 0
    · simp [K, h]
    · simp [K, h, monomial, Pi.single_eq_of_ne (Ne.symm hj)]

/-- Every nonconstant mode gains at least one power of the scale. -/
theorem scaled_bound (u : Bidisk) {ε : ℂ} (he : ‖ε‖ ≤ 1) :
    ‖scaledTail u ε‖ ≤ ‖ε‖ * ‖u‖ := by
  exact lift_norm _ (scaled_mode_bound he) u

/-- Any potential with summable coefficients on an initial bidisk enters
the local inverse neighborhood after removing its constant and rescaling. -/
theorem scaled_small (u : Bidisk) : Tendsto (scaledTail u) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℂ => ‖ε‖ * ‖u‖) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_norm.mul continuous_const :
      Continuous (fun ε : ℂ => ‖ε‖ * ‖u‖)).tendsto 0
  apply squeeze_zero_norm' _ h
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with ε he
  exact scaled_bound u he.le

end GororobaMath.Cataldo
