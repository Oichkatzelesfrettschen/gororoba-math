/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSphereCoupling
public import Mathlib.MeasureTheory.Integral.Gamma

/-! # Gaussian means of the Gram traces and of the squared radius in six dimensions

An operand with independent normal coordinates of variance `1 / d` has the mean trace of the uniform
sphere times `sphereDen d k / d ^ k`, the `2 k`-th moment of its radius.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory SphereMoment CayleyDickson CayleyDickson.Tower Set
namespace GramLimit

theorem gaussian_power (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h : MemLp id (n : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  exact (integrable_norm_iff (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => x ^ n) (gaussianReal 0 1))).mp (by simpa only [norm_pow, id_eq] using
      h.integrable_norm_pow')

private theorem weighted (n : ℕ) : Integrable (fun x => gaussianPDFReal 0 1 x * x ^ n) := by
  have h := gaussian_power n
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa [smul_eq_mul] using h

/-- Integration by parts lowers the order of a normal moment by two. -/
theorem normal_step (n : ℕ) : ∫ x : ℝ, x ^ (n + 2) ∂gaussianReal 0 1 =
    (n + 1) * ∫ x : ℝ, x ^ n ∂gaussianReal 0 1 := by
  let pdf := gaussianPDFReal 0 1
  have dp (x : ℝ) : HasDerivAt pdf (pdf x * -x) x := by
    have h : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
      convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
      ring
    have e : pdf = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
      ext t
      simp [pdf, gaussianPDFReal]
    rw [e]
    convert h.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
    ring
  have dc (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ (n + 1)) ((n + 1) * x ^ n) x := by
    simpa using hasDerivAt_pow (n + 1) x
  have eq : (fun x => pdf x * -x) * (fun x : ℝ => x ^ (n + 1)) =
      -(fun x => pdf x * x ^ (n + 2)) := by
    ext x
    simp only [Pi.mul_apply, Pi.neg_apply]
    ring
  have he : pdf * (fun x : ℝ => (n + 1) * x ^ n) = fun x => (n + 1) * (pdf x * x ^ n) := by
    ext x
    exact mul_left_comm _ _ _
  have r := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := pdf) (v := fun x : ℝ => x ^ (n + 1)) (u' := fun x => pdf x * -x)
    (v' := fun x => (n + 1) * x ^ n) (fun x _ => dp x) (fun x _ => dc x)
    (by rw [he]; exact (weighted n).const_mul _)
    (by rw [eq]; exact (weighted (n + 2)).neg) (weighted (n + 1))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have l (x : ℝ) : pdf x * ((n + 1) * x ^ n) = (n + 1) * (pdf x * x ^ n) := mul_left_comm _ _ _
  have m (x : ℝ) : pdf x * -x * x ^ (n + 1) = -(pdf x * x ^ (n + 2)) := by ring
  simp only [l, m, integral_neg, neg_neg, integral_const_mul] at r
  exact r.symm

theorem gaussian_moment (m : ℕ) : ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 1 = pairCount m := by
  induction m with
  | zero => simp [pairCount]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, normal_step, ih, pairCount]
    push_cast
    ring

theorem gaussian_moment_odd (m : ℕ) : ∫ x : ℝ, x ^ (2 * m + 1) ∂gaussianReal 0 1 = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, normal_step, ih, mul_zero]

section Trace

variable {n d : ℕ} (e : BitVec n ≃ Fin d)

/-- Independent standard normal coordinates in dimension `d`. -/
abbrev flatLaw (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

theorem visits_sum (w : List (BitVec n)) : ∑ j, visits e w j = w.length := by
  induction w with
  | nil => simp [visits]
  | cons p w ih => rw [visits, inc_sum, ih, List.length_cons]

theorem word_mean (w : List (BitVec n)) (k : ℕ) (hw : w.length = 2 * k) :
    Integrable (fun x : Fin d → ℝ => ∏ j, x j ^ visits e w j) (flatLaw d) ∧
    ∫ x, ∏ j, x j ^ visits e w j ∂flatLaw d = sphereDen d k * wordWeight (visits e w) := by
  refine ⟨Integrable.fintype_prod (f := fun j (x : ℝ) => x ^ visits e w j)
    fun j => gaussian_power _, ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun j (x : ℝ) => x ^ visits e w j)]
  have hs := visits_sum e w
  generalize visits e w = m at hs ⊢
  unfold wordWeight
  split
  · rename_i hm
    have half : ∑ j, m j / 2 = k := by
      have : ∑ j, 2 * (m j / 2) = 2 * k := by
        rw [← hw, ← hs]
        exact Finset.sum_congr rfl fun j _ => by have := hm j; omega
      rw [← Finset.mul_sum] at this
      omega
    by_cases hd : d = 0
    · subst hd
      have : k = 0 := by simpa using half.symm
      subst this
      simp [sphereDen]
    have pos : 0 < sphereDen d k := by
      have : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      exact lt_of_lt_of_le (by positivity) (radial_power d _)
    rw [half, mul_div_cancel₀ _ pos.ne']
    refine Finset.prod_congr rfl fun j _ => ?_
    have := hm j
    rw [← gaussian_moment, show 2 * (m j / 2) = m j by omega]
  · rename_i hm
    push Not at hm
    obtain ⟨i, hi⟩ := hm
    rw [mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [show m i = 2 * (m i / 2) + 1 by omega]
    exact gaussian_moment_odd _

theorem words_mean (r k : ℕ) (c : ℝ) (f : List (BitVec n) → (Fin d → ℝ) → ℝ)
    (g : List (BitVec n) → ℝ)
    (hf : ∀ w, w.length = 2 * (r + k) → Integrable (f w) (flatLaw d) ∧
      ∫ x, f w x ∂flatLaw d = c * g w) (u : List (BitVec n)) (hu : u.length = 2 * r) :
    Integrable (fun x => words n k fun w => f (u ++ w) x) (flatLaw d) ∧
    ∫ x, words n k (fun w => f (u ++ w) x) ∂flatLaw d = c * words n k fun w => g (u ++ w) := by
  induction k generalizing r u with
  | zero => simpa [words] using hf u (by omega)
  | succ k ih =>
    have step (p q : BitVec n) := ih (r + 1) (fun w hw => hf w (by omega)) (u ++ [p, q])
      (by rw [List.length_append, hu]; simp only [List.length_cons, List.length_nil]; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at step
    simp only [words]
    refine ⟨integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (step p q).1, ?_⟩
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (step p q).1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => (step p q).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (step p q).2

/-- The Gaussian mean of the normalized trace, for coordinates of variance `1 / d`. -/
theorem gaussian_trace (k : ℕ) (op : (Fin d → ℝ) → Tower ℝ n)
    (hop : ∀ x p, coefficient (op x) p = x (e p) / Real.sqrt d) :
    Integrable (fun x => (gram (op x) ^ k).trace / 2 ^ n) (flatLaw d) ∧
    ∫ x, (gram (op x) ^ k).trace / 2 ^ n ∂flatLaw d =
      sphereDen d k / d ^ k * meanSum e k := by
  have mono (x : Fin d → ℝ) (w : List (BitVec n)) :
      monomial (op x) w = (∏ j, x j ^ visits e w j) / Real.sqrt d ^ w.length := by
    induction w with
    | nil => simp [monomial, visits]
    | cons p w ih =>
      have m : monomial (op x) (p :: w) = coefficient (op x) p * monomial (op x) w := by
        simp [monomial]
      rw [m, ih, hop, visits, inc_prod (fun j m => x j ^ m) (fun j _ => x j)
        (fun j m => pow_succ _ _) _ _, List.length_cons, pow_succ]
      ring
  have hs : Real.sqrt d ^ (2 * k) = (d : ℝ) ^ k := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]
  have h (w : List (BitVec n)) (hw : w.length = 2 * (0 + k)) (j : BitVec n) :
      Integrable (fun x => monomial (op x) w * signedWalk false j j w) (flatLaw d) ∧
      ∫ x, monomial (op x) w * signedWalk false j j w ∂flatLaw d =
        sphereDen d k / d ^ k * (wordWeight (visits e w) * signedWalk false j j w) := by
    rw [zero_add] at hw
    have t := word_mean e w k hw
    simp only [mono, hw, hs]
    refine ⟨(t.1.div_const _).mul_const _, ?_⟩
    rw [integral_mul_const, integral_div, t.2]
    ring
  have step (j : BitVec n) := words_mean 0 k (sphereDen d k / d ^ k)
    (fun w x => monomial (op x) w * signedWalk false j j w)
    (fun w => wordWeight (visits e w) * signedWalk false j j w) (fun w hw => h w hw j) [] rfl
  simp only [List.nil_append] at step
  simp only [trace_eq_sum, traceSum, meanSum]
  refine ⟨(integrable_finsetSum _ fun j _ => (step j).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun j _ => (step j).1, mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (step j).2

end Trace

/-- The moments of the squared radius of six independent normals. -/
theorem six_moment {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 6) (j : ℕ) :
    ∫ x : ι → ℝ, (∑ i, x i ^ 2) ^ j ∂Measure.pi (fun _ => gaussianReal 0 1) =
      2 ^ j * (j + 2).factorial / 2 := by
  let F := EuclideanSpace ℝ ι
  have dim : Module.finrank ℝ F = 6 := by simp [F, hι]
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let c := (Real.sqrt (2 * Real.pi))⁻¹ ^ 6
  let T := fun j : ℕ => ∫ v : F, (‖v‖ ^ 2) ^ j * Real.exp (-(‖v‖ ^ 2) / 2)
  have flat (j : ℕ) : ∫ x : ι → ℝ, (∑ i, x i ^ 2) ^ j ∂Measure.pi (fun _ => gaussianReal 0 1) =
      c * T j := by
    rw [pi_gaussian_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun x => ENNReal.prod_lt_top fun i _ => gaussianPDF_lt_top)]
    have h := (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
      (fun v : F => c * ((‖v‖ ^ 2) ^ j * Real.exp (-(‖v‖ ^ 2) / 2)))
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h.trans (integral_const_mul _ _))
    simp only [gaussian_prod_radial, gaussRadial, hι, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), EuclideanSpace.real_norm_sq_eq]
    ring
  have rad (j : ℕ) : T j = 6 * (volume : Measure F).real (Metric.ball 0 1) *
      (2 ^ (j + 2) * (j + 2).factorial) := by
    have h := integral_fun_norm_addHaar (volume : Measure F)
      (fun r => (r ^ 2) ^ j * Real.exp (-(r ^ 2) / 2))
    have g := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * j + 5) (b := 1 / 2)
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)
    have s : ∫ r in Ioi (0 : ℝ), r ^ (6 - 1) • ((r ^ 2) ^ j * Real.exp (-(r ^ 2) / 2)) =
        2 ^ (j + 2) * (j + 2).factorial := by
      rw [show ∫ r in Ioi (0 : ℝ), r ^ (6 - 1) • ((r ^ 2) ^ j * Real.exp (-(r ^ 2) / 2)) =
          ∫ r in Ioi (0 : ℝ), r ^ (2 * (j : ℝ) + 5) * Real.exp (-(1 / 2) * r ^ (2 : ℝ)) from
        setIntegral_congr_fun measurableSet_Ioi fun r hr => by
          have e : r ^ (2 * (j : ℝ) + 5) = r ^ (2 * j + 5) := by
            rw [← Real.rpow_natCast]
            push_cast
            rfl
          simp only [e, Real.rpow_ofNat, smul_eq_mul]
          rw [show -(r ^ 2) / 2 = -(1 / 2) * r ^ 2 by ring]
          ring, g]
      have a : (2 * (j : ℝ) + 5 + 1) / 2 = ((j + 2 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [a, Real.Gamma_nat_eq_factorial, neg_div, a, Real.rpow_neg (by norm_num),
        ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow, inv_inv, pow_succ]
      ring
    simp only [T]
    rw [h, dim, s]
    simp [nsmul_eq_mul, mul_assoc]
  have one : c * T 0 = 1 := by
    rw [← flat 0]
    simp
  have key : T j * 2 = T 0 * (2 ^ j * (j + 2).factorial) := by
    rw [rad, rad]
    simp only [zero_add, Nat.factorial_two]
    push_cast
    ring
  rw [flat, eq_div_iff two_ne_zero, mul_assoc, key, ← mul_assoc, one, one_mul]

end GramLimit
end
