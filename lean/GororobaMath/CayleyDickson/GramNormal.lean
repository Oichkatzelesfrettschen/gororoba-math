/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramWalshCompression
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Independent real coordinates for conjugate Walsh blocks

For each pair, store the real part at the frequency with first bit zero
and the imaginary part at its complement. The two coordinates together
have twice the energy of one frequency.
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory ProbabilityTheory WithLp
namespace GramLimit.High

variable {h : ℕ}

theorem flip_phase (u : Bits h) :
    binaryChar (fun _ => 1) u * phaseI h u = star (phaseI h u) := by
  induction h with
  | zero => simp [binaryChar, phaseI]
  | succ h ih =>
    let v : Bits h := fun i => u i.succ
    have eq : binaryChar (fun _ => 1) u =
        bitSign 1 (u 0) * binaryChar (fun _ => 1) v := Fin.prod_univ_succ _
    rw [eq, phaseI, star_mul, ← ih v]
    rcases bitCases (u 0) with e|e
    · simp only [bitSign, one_ne_zero, e, or_true, ↓reduceIte, one_mul, flag, ne_eq,
        not_true_eq_false, decide_false, Bool.false_eq_true, star_one, mul_one, v]
    · simp only [bitSign, one_ne_zero, e, or_self, ↓reduceIte, neg_mul, one_mul, flag, ne_eq,
        not_false_eq_true, decide_true, RCLike.star_def, conj_I, mul_neg, neg_inj, v]
      ring

def flip (t : Bits h) : Bits h := t + fun _ => 1

theorem flip_flip (t : Bits h) : flip (flip t) = t := by
  funext i
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  simp [flip, add_assoc, e]

def wave (x : Bits h → ℝ) := walsh (fun u => phaseI h u * x u)

theorem wave_flip (x : Bits h → ℝ) (t : Bits h) :
    wave x (flip t) = star (wave x t) := by
  have hc (u : Bits h) : star (binaryChar t u) = binaryChar t u := by
    unfold binaryChar
    rw [star_prod]
    exact prod_congr rfl fun i _ => by unfold bitSign; split <;> simp
  have hs : star (scale h) = scale h := by simp [scale]
  unfold wave walsh
  rw [star_div₀, hs, star_sum]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  dsimp only
  rw [flip, symmetric u (t + fun _ => 1), binaryChar_add, symmetric t u, symmetric (fun _ => 1) u,
    star_mul, hc, star_mul, ← flip_phase]
  simp only [star_def, conj_ofReal]
  ring

def parts (x : Bits (h + 1) → ℝ) (t : Bits (h + 1)) :=
  Real.sqrt 2 * if t 0 = 0 then (wave x t).re else (wave x t).im

theorem energy (x : Bits (h + 1) → ℝ) (t : Bits (h + 1)) :
    parts x t ^ 2 + parts x (flip t) ^ 2 = 2 * ‖wave x t‖ ^ 2 := by
  rw [parts, parts, wave_flip, star_def, conj_re, conj_im,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num)]
  rcases bitCases (t 0) with e|e
  · simp only [e, ↓reduceIte, flip, Pi.add_apply, zero_add, one_ne_zero, even_two, Even.neg_pow]
    ring
  · simp only [e, one_ne_zero, ↓reduceIte, flip, Pi.add_apply, show (1 : ZMod 2) + 1 = 0 by decide]
    ring


theorem wave_energy (x : Bits h → ℝ) :
    ∑ t, ‖wave x t‖ ^ 2 = ∑ t, x t ^ 2 := by
  let f := fun t => phaseI h t * (x t : ℂ)
  have e (z : ℂ) : star z * z = (↑(‖z‖ ^ 2) : ℂ) := by
    rw [star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he := parseval f f
  simp only [e, ← ofReal_sum, ofReal_inj] at he
  simpa [wave, f, norm_mul, phase_norm] using he

theorem parts_energy (x : Bits (h + 1) → ℝ) :
    ∑ t, parts x t ^ 2 = ∑ t, x t ^ 2 := by
  let e : Equiv.Perm (Bits (h + 1)) := ⟨flip, flip, flip_flip, flip_flip⟩
  have eq := sum_congr (s₁ := univ) rfl (fun t _ => energy x t)
  rw [sum_add_distrib, ← mul_sum, wave_energy] at eq
  have hh : ∑ t, parts x (flip t) ^ 2 = ∑ t, parts x t ^ 2 :=
    Equiv.sum_comp e (fun t => parts x t ^ 2)
  linarith

abbrev Space (h : ℕ) := EuclideanSpace ℝ (Bits (h + 1))

def mixing (h : ℕ) : Space h →ₗᵢ[ℝ] Space h where
  toFun x := toLp 2 (parts x)
  map_add' x y := by
    ext t
    have eq : wave (⇑(x + y)) t = wave x t + wave y t := by
      simp [wave, walsh, mul_add, sum_add_distrib, add_div]
    change parts (⇑(x + y)) t = parts x t + parts y t
    simp only [parts, eq, add_re, add_im]
    split <;> ring
  map_smul' r x := by
    ext t
    have eq : wave (⇑(r • x)) t = r * wave x t := by
      simp only [wave, walsh, PiLp.smul_apply, smul_eq_mul, ofReal_mul,
        ← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    change parts (⇑(r • x)) t = r * parts x t
    simp only [parts, eq, mul_re, mul_im, ofReal_re, ofReal_im]
    split <;> ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    exact parts_energy x

theorem parts_gaussian :
    (Measure.pi (fun _ : Bits (h + 1) => gaussianReal 0 1)).map parts =
      Measure.pi (fun _ => gaussianReal 0 1) := by
  let e := LinearIsometryEquiv.ofSurjective (mixing h)
    (LinearMap.surjective_of_injective (f := (mixing h).toLinearMap) (mixing h).injective)
  have eq := stdGaussian_map e
  rw [← map_pi_eq_stdGaussian, Measure.map_map e.continuous.measurable (by fun_prop)] at eq
  have q := congrArg (Measure.map (ofLp (p := 2))) eq
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at q
  exact q.trans (Measure.map_id)

variable {k : ℕ}

abbrev normals (h : ℕ) := Measure.pi (fun _ : Bits (h + 1) => gaussianReal 0 1)

def row (a : BitVec k) (x : Bits (h + 1) → ℝ) :=
  if a = 0#k then x else parts x

theorem row_law (a : BitVec k) :
    MeasurePreserving (row a) (normals h) (normals h) := by
  by_cases ha : a = 0#k
  · rw [show row (h := h) a = id by funext x; simp [row, ha]]
    exact MeasurePreserving.id _
  have hp : Measurable (parts (h := h)) := by
    change Measurable (ofLp ∘ (mixing h) ∘ (toLp 2))
    exact (show Measurable (ofLp : Space h → _) by fun_prop).comp
      ((mixing h).continuous.measurable.comp (by fun_prop))
  rw [show row (h := h) a = parts by funext x; simp [row, ha]]
  exact ⟨hp, parts_gaussian⟩

abbrev arrayLaw (k h : ℕ) := Measure.pi (fun _ : BitVec k => normals h)

theorem array_law :
    (arrayLaw k h).map (fun x a => row a (x a)) = arrayLaw k h := by
  unfold arrayLaw
  rw [Measure.pi_map_pi (f := fun a => row a)
    (fun a => (row_law a).measurable.aemeasurable)]
  simp only [(row_law _).map_eq]

/-- Rotating each row of an array of normals keeps the array law. -/
theorem row_map_law :
    MeasurePreserving (fun x : BitVec k → Bits (h + 1) → ℝ => fun a => row a (x a))
      (arrayLaw k h) (arrayLaw k h) :=
  ⟨Measurable.of_eval fun a => (row_law (h := h) a).measurable.comp
      (show Measurable (fun x : BitVec k → Bits (h + 1) → ℝ => x a) from measurable_pi_apply a),
    array_law⟩

theorem frequency_pair (x : BitVec k → Bits (h + 1) → ℝ)
    (a : BitVec k) (ha : a ≠ 0#k) (t : Bits (h + 1)) (ht : t 0 = 0) :
    (Real.sqrt 2 : ℂ) * amplitude (fun b u => x b u) a t =
      ((row a (x a) t : ℂ) - I * row a (x a) (flip t)) * scale (h + 1) ∧
    amplitude (fun b u => x b u) a (flip t) =
      star (amplitude (fun b u => x b u) a t) := by
  have hn : flip t 0 ≠ 0 := by simp [flip, ht]
  rw [amplitude_scale, amplitude_scale]
  change _ * (wave (x a) t * _) = _ ∧ wave (x a) (flip t) * _ = star (wave (x a) t * _)
  simp only [row, ite_eq_right ha, parts, ht, ite_true, ite_eq_right hn, wave_flip,
    star_mul, star_def, conj_im, scale, conj_ofReal, ofReal_mul, ofReal_neg]
  constructor
  · apply Complex.ext <;>
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_im, zero_add, zero_mul,
        mul_neg, sub_neg_eq_add, add_re, I_re, I_im, add_zero, sub_self, add_im, one_mul] <;> ring
  · ring

theorem scaled_pair (x : BitVec k → Bits (h + 1) → ℝ)
    (a : BitVec k) (ha : a ≠ 0#k) (t : Bits (h + 1)) (ht : t 0 = 0) :
    amplitude (fun b u => (x b u : ℂ) / scale (k + (h + 1))) a t =
      ((row a (x a) t : ℂ) - I * row a (x a) (flip t)) / scale (k + 1) := by
  have hs (i j : ℕ) : scale (i + j) = scale i * scale j := by
    simp [scale, pow_add, Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^i)]
  have hq : scale 1 = (Real.sqrt 2 : ℂ) := by simp [scale]
  have hn (i : ℕ) : scale i ≠ 0 := by simp [scale]
  have e := (frequency_pair x a ha t ht).1
  rw [← hq] at e
  simp only [amplitude, ← mul_div_assoc, ← sum_div]
  rw [hs k (h + 1), hs k 1, div_eq_div_iff (mul_ne_zero (hn _) (hn _))
    (mul_ne_zero (hn _) (hn _))]
  unfold amplitude at e
  linear_combination (scale k) * e

end GramLimit.High
end
