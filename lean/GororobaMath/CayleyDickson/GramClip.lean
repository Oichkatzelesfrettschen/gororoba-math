/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import GororobaMath.CayleyDickson.GramDiagonal
public import GororobaMath.CayleyDickson.GramEigenspaceQuaternion

/-!
# Quartic comparison by clipped spectral sums

At dimension 2^(n+3), the model has eight ones, four of each power
2 through 2^n, and zeros. Clipping at t replaces each eigenvalue x by
min x t. Projected trace controls the sum after clipping. Between zero
and two, the compulsory unit quartet and divisibility of the count above
one give the missing bound at one. Integration of the excess above each
threshold gives the square moment. Equality determines every clipped sum
and hence the nullity. Attainment and the converse from nullity stay open.
-/

@[expose] public section
open Finset Matrix
namespace GramClip
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def clipped (G : Matrix ι ι ℝ) (h : G.IsHermitian) (t : ℝ) :=
  ∑ i, min (h.eigenvalues i) t

/-- The minimizing projection selects eigenvalues above the clipping threshold. -/
theorem variational (G : Matrix ι ι ℝ) (h : G.IsHermitian) (t c : ℝ) :
    c ≤ clipped G h t ↔ ∀ P : Matrix ι ι ℝ, Pᵀ = P → P * P = P →
      (G * P).trace ≤ t * P.trace + G.trace - c := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hu : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem h.eigenvectorUnitary.property
  have hv : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem h.eigenvectorUnitary.property
  have hs : G = U * diagonal h.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      h.spectral_theorem
  have formula (P : Matrix ι ι ℝ) :
      (G * P).trace ≤ t * P.trace + G.trace - c ↔
      c ≤ ∑ i, (t * (Uᵀ * P * U) i i + h.eigenvalues i -
        h.eigenvalues i * (Uᵀ * P * U) i i) := by
    have he : (G * P).trace = ∑ i, h.eigenvalues i * (Uᵀ * P * U) i i := by
      calc
        _ = (U * diagonal h.eigenvalues * Uᵀ * P).trace := congrArg (fun M => (M * P).trace) hs
        _ = (diagonal h.eigenvalues * (Uᵀ * P * U)).trace := by
          simp only [Matrix.mul_assoc]
          rw [trace_mul_comm U]
          simp only [Matrix.mul_assoc]
        _ = _ := by simp [Matrix.trace, diagonal_mul]
    have ht : (Uᵀ * P * U).trace = P.trace := by rw [trace_mul_cycle, hu, one_mul]
    have ht' : G.trace = ∑ i, h.eigenvalues i := by simpa using h.trace_eq_sum_eigenvalues
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, he, ht', ← ht]
    change _ ≤ t * (∑ i, (Uᵀ * P * U) i i) + _ - _ ↔ _
    constructor <;> intro hh <;> linarith
  constructor
  · intro hc P hp hi
    rw [formula]
    refine hc.trans (sum_le_sum fun i _ => ?_)
    have hq : (Uᵀ * P * U)ᵀ = Uᵀ * P * U := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hp, Matrix.mul_assoc]
    have hq' : Uᵀ * P * U * (Uᵀ * P * U) = Uᵀ * P * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hu, one_mul, ← Matrix.mul_assoc P, hi]
    obtain ⟨w,z⟩ := GramPrefix.projectionWeight _ hq hq' i
    rcases le_total (h.eigenvalues i) t with hl|hl
    · rw [min_eq_left hl]; nlinarith
    · rw [min_eq_right hl]; nlinarith
  · intro H
    let d : ι → ℝ := fun i => if h.eigenvalues i ≤ t then 0 else 1
    let D := diagonal d
    have hd : D * D = D := by
      unfold D
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      dsimp [d]
      split <;> norm_num
    have hp : (U * D * Uᵀ)ᵀ = U * D * Uᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have hi : U * D * Uᵀ * (U * D * Uᵀ) = U * D * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ, hv, one_mul, ← Matrix.mul_assoc D, hd]
    have hq := (formula _).mp (H _ hp hi)
    rw [← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hv, one_mul,
      Matrix.mul_assoc, hv, mul_one] at hq
    refine hq.trans_eq (sum_congr rfl fun i _ => ?_)
    unfold D
    rw [diagonal_apply_eq]
    dsimp [d]
    split <;> rename_i hl
    · rw [min_eq_left hl]; ring
    · rw [min_eq_right (le_of_not_ge hl)]; ring
end
end GramClip
open Finset
namespace GramClip
variable {ι : Type*} [Fintype ι]

noncomputable def clip (x : ι → ℝ) (t : ℝ) := ∑ i, min (x i) t

/-- Count eigenvalues strictly above the squared norm in multiples of four. -/
theorem middle (x : ι → ℝ) (m : ℝ) (hm : 0 ≤ m) (pos : ∀ i, 0 ≤ x i)
    (unit : 4 ≤ #{i | x i = m}) (four : ∀ v, 4 ∣ #{i | x i = v})
    (n : ℕ) (hi : (16 + 8 * n) * m ≤ clip x (2 * m)) :
    (12 + 4*n)*m ≤ clip x m := by
  classical
  let H : Finset ι := {i | m < x i}
  have hd : 4 ∣ H.card := by
    obtain ⟨S,hs,_⟩ := CayleyDickson.exists_quarter_of_four_dvd_card x four
    specialize hs (fun v => if m < v then 1 else 0)
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
    exact ⟨(S.filter fun i => m < x i).card, by exact_mod_cast hs⟩
  by_cases h : H.card ≤ 4*(n+1)
  · have hs (i : ι) : min (x i) (2*m) ≤ min (x i) m + (if m < x i then m else 0) := by
      split_ifs with hi'
      · rw [min_eq_right hi'.le]; linarith [min_le_right (x i) (2*m)]
      · rw [min_eq_left (le_of_not_gt hi'), add_zero]; exact min_le_left _ _
    have hh := sum_le_sum (s := univ) (fun i _ => hs i)
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at hh
    have hh' : (H.card : ℝ) ≤ 4*(n+1:ℝ) := by exact_mod_cast h
    unfold clip at *
    unfold H at hh'
    linarith only [hi, hh, mul_le_mul_of_nonneg_right hh' hm]
  · have hb : 4*(n+2) ≤ H.card := by omega
    have hs (i : ι) : (if m < x i then m else 0) + (if x i = m then m else 0) ≤ min (x i) m := by
      have := pos i
      split_ifs <;> apply le_min <;> linarith
    have hh := sum_le_sum (s := univ) (fun i _ => hs i)
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul] at hh
    have hb' : 4*(n+2:ℝ) ≤ H.card := by exact_mod_cast hb
    have hu : (4:ℝ) ≤ ↑(#{i | x i = m}) := by exact_mod_cast unit
    unfold H at hb'
    unfold clip
    linarith only [hh, mul_le_mul_of_nonneg_right hb' hm, mul_le_mul_of_nonneg_right hu hm]
end GramClip
namespace GramClip
open CayleyDickson CayleyDickson.Tower
noncomputable section
variable {n : ℕ}

theorem forced (hn : 3 ≤ n) (a : Tower ℝ n) :
    4 ≤ #{i | (gram_isHermitian a).eigenvalues i = dot n a a} ∧
    ∀ v, 4 ∣ #{i | (gram_isHermitian a).eigenvalues i = v} := by
  let hG := gram_isHermitian a
  let ev := hG.eigenvalues
  have hmult : ∀ v : ℝ, #{i | ev i = v} =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) v) := by
    intro v
    rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).card_filter_eigenvalues_eq
      finrank_euclideanSpace v]
    refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i => ?_
    simp [ev, Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]
  refine ⟨?_, fun v => ?_⟩
  case refine_2 =>
    rw [hmult, finrank_eigenspace_toEuclideanLin_gram]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact four_dvd_finrank_eigenspace_gramEnd (by omega) a v
  rw [hmult, finrank_eigenspace_toEuclideanLin_gram]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  apply Nat.le_of_dvd _ (four_dvd_finrank_eigenspace_gramEnd (by omega) a _)
  have hm : (1 : Tower ℝ (k+1)) ∈ Module.End.eigenspace (gramEnd a) (dot _ a a) := by
    rw [Module.End.mem_eigenspace_iff, gramEnd_apply, mul_one, (mul_star_eq_dot _ a).2]
  apply Module.finrank_pos_iff_exists_ne_zero.2
  refine ⟨⟨_, hm⟩, fun he => ?_⟩
  have hh : (1 : Tower ℝ (k+1)) = 0 := congrArg Subtype.val he
  have := congrArg (re (k+1)) hh
  rw [re_one, re_zero] at this
  exact one_ne_zero this

def lower (n : ℕ) (t c : ℝ) := ∀ a : Tower ℝ n,
  c * dot n a a ≤ clipped (Tower.gram a) (gram_isHermitian a) (t * dot n a a)

/-- The uniform estimate scales with the squared norm, including at zero. -/
theorem double {t c : ℝ} (ht : 0 ≤ t) (h : lower n t c) :
    lower (n+1) (2*t) (2*c) := by
  intro x
  apply (variational _ _ _ _).mpr
  intro P hs hp
  have hb (y : Tower ℝ n) (Q : Matrix (BitVec n) (BitVec n) ℝ)
      (hq : Qᵀ = Q) (hi : Q*Q = Q) (hr : Q.trace ≤ P.trace) :
      (gram y * Q).trace ≤ (t * P.trace + 2^n - c) * dot n y y := by
    have hw := (variational _ _ _ _).mp (h y) Q hq hi
    rw [show (gram y).trace = 2 ^ n * dot n y y from trace_transpose_mul_toMatrix_mulLeft y] at hw
    have hy := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) n y
    linarith only [hw, mul_le_mul_of_nonneg_left hr (mul_nonneg ht hy)]
  rw [show (gram x).trace = 2 ^ (n+1) * dot (n+1) x x from
    trace_transpose_mul_toMatrix_mulLeft x, pow_succ]
  linarith only [GramPrefix.projectionStep _ _ hb x P hs hp le_rfl]

theorem base (t : ℝ) : lower 3 t (8 * min 1 t) := by
  intro a
  have he : Tower.gram a = dot 3 a a • (1 : Matrix (BitVec 3) (BitVec 3) ℝ) := by
    ext i j
    simp only [Tower.gram, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      mulLeft_apply, basis_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← dot_eq_sum_repr, dot_mul_mul_left_of_le_three le_rfl, dot_e_e, Matrix.one_apply]
  have hm := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) 3 a
  have ev (i) : (gram_isHermitian a).eigenvalues i = dot 3 a a := by
    rw [Matrix.IsHermitian.eigenvalues_eq]
    generalize hv : (gram_isHermitian a).eigenvectorBasis i = v
    simp only [he, RCLike.re_to_real, star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have h2 : ‖v‖ ^ 2 = 1 := by
      rw [← hv, (gram_isHermitian a).eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [dotProduct, pow_two] using congrArg (dot 3 a a * ·) h2
  unfold clipped
  simp_rw [ev]
  rw [sum_const, card_univ, card_bitVec, nsmul_eq_mul, mul_assoc, min_mul_of_nonneg _ _ hm,
    one_mul]
  norm_num

def model (n : ℕ) (t : ℝ) :=
  8 * min 1 t + 4 * ∑ j ∈ range n, min ((2:ℝ)^(j+1)) t

theorem model_low (n : ℕ) {t : ℝ} (ht : t ≤ 2) :
    model n t = 8 * min 1 t + 4 * n * t := by
  have h (j : ℕ) : min ((2:ℝ)^(j+1)) t = t :=
    min_eq_right (ht.trans (le_self_pow₀ (by norm_num) (by omega)))
  unfold model
  simp_rw [h]
  rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

theorem model_high (n : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    model (n+1) t = 2 * model n (t/2) := by
  unfold model
  rw [sum_range_succ', min_eq_left (by linarith : 1 ≤ t),
      min_eq_left (by linarith : 1 ≤ t/2), zero_add, pow_one, min_eq_left ht]
  have hh (j : ℕ) : min ((2:ℝ)^(j+1+1)) t = 2 * min (2^(j+1)) (t/2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), pow_succ, mul_comm _ (2:ℝ),
      show 2*(t/2) = t by ring]
  simp_rw [hh]
  rw [← mul_sum]
  ring

theorem interpolate (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (h : lower (n + 4) 2 (2 * model n 1)) : lower (n + 4) t (model (n + 1) t) := by
  intro a
  have hps : (Tower.gram a).PosSemidef := by
    unfold Tower.gram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  let x := (gram_isHermitian a).eigenvalues
  let m := dot (n+4) a a
  have hm : 0 ≤ m := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) _ a
  have pos (i) : 0 ≤ x i := hps.eigenvalues_nonneg i
  have hi : (16 + 8*n)*m ≤ clip x (2*m) := by
    have hh := h a
    rw [model_low _ (by norm_num : (1:ℝ) ≤ 2), min_self] at hh
    rw [show (16 + 8*n:ℝ) = 2*(8*1+4*n*1) by ring]
    exact hh
  obtain ⟨hu,hf⟩ := forced (by omega) a
  have mid := middle x m hm pos hu hf n hi
  rw [model_low _ ht', Nat.cast_succ]
  change _ * m ≤ clip x (t*m)
  rcases le_total t 1 with hl|hl
  · rw [min_eq_right hl]
    have hc (i) : t * min (x i) m ≤ min (x i) (t*m) :=
      le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) ht).trans
        (mul_le_of_le_one_left (pos i) hl)) (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
    have hd := sum_le_sum (s := univ) (fun i _ => hc i)
    rw [← mul_sum] at hd
    unfold clip at *
    linarith only [hd, mul_le_mul_of_nonneg_left mid ht]
  · rw [min_eq_left hl]
    have hc (i) : (2-t) * min (x i) m + (t-1) * min (x i) (2*m) ≤ min (x i) (t*m) := by
      apply le_min
      · linarith only [mul_le_mul_of_nonneg_left (min_le_left (x i) m) (sub_nonneg.mpr ht'),
          mul_le_mul_of_nonneg_left (min_le_left (x i) (2*m)) (sub_nonneg.mpr hl)]
      · linarith only [mul_le_mul_of_nonneg_left (min_le_right (x i) m) (sub_nonneg.mpr ht'),
          mul_le_mul_of_nonneg_left (min_le_right (x i) (2*m)) (sub_nonneg.mpr hl)]
    have hd := sum_le_sum (s := univ) (fun i _ => hc i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hd
    unfold clip at *
    linarith only [hd, mul_le_mul_of_nonneg_left mid (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hl)]
/-- The comparison holds for every nonnegative threshold in the actual tower. -/
theorem all_levels (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    lower (n+3) t (model n t) := by
  induction n generalizing t with
  | zero => simpa [model] using base t
  | succ n ih =>
    rcases le_total t 2 with h|h
    · have hh := double (by norm_num : (0:ℝ) ≤ 1) (ih 1 (by norm_num))
      rw [mul_one] at hh
      exact interpolate n t ht h hh
    · rw [model_high _ h]
      have hh := double (by positivity : 0 ≤ t/2) (ih (t/2) (by positivity))
      rwa [show 2*(t/2) = t by ring] at hh
end
end GramClip
namespace GramClip
open MeasureTheory Set CayleyDickson CayleyDickson.Tower
noncomputable section
def ramp (x : ℝ) := (Ioc 0 x).indicator (fun t => x-t)

theorem ramp_ok (x : ℝ) (hx : 0 ≤ x) :
    Integrable (ramp x) ∧ (∫ t, ramp x t) = x^2/2 := by
  unfold ramp
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact (continuous_const.sub continuous_id').intervalIntegrable _ _
  · rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring

theorem ramp_eq (x t : ℝ) (ht : 0 < t) : ramp x t = x - min x t := by
  by_cases h : t ≤ x
  · rw [ramp, indicator_of_mem (show t ∈ Ioc 0 x from ⟨ht,h⟩), min_eq_right h]
  · rw [ramp, indicator_of_notMem (show t ∉ Ioc 0 x from fun he => h he.2),
      min_eq_left (le_of_not_ge h), sub_self]

def major (n : ℕ) (t : ℝ) :=
  8 * ramp 1 t + 4 * ∑ j ∈ range n, ramp (2^(j+1)) t

theorem major_eq (n : ℕ) (t : ℝ) (ht : 0 < t) :
    major n t = 2^(n+3) - model n t := by
  induction n with
  | zero => simp only [major, ramp_eq _ _ ht, Finset.range_zero, sum_sub_distrib, sum_empty,
      sub_self, mul_zero, add_zero, zero_add, model]; ring
  | succ n ih =>
    unfold major model at *
    rw [sum_range_succ, sum_range_succ, ramp_eq (2^(n+1)) _ ht, pow_succ (2:ℝ) (n+3)]
    rw [pow_add (2:ℝ) n 3] at ih ⊢
    rw [pow_succ (2:ℝ) n]
    linarith

theorem major_ok (n : ℕ) : Integrable (major n) ∧
    24 * (∫ t, major n t) = (2^(n+3):ℝ)^2 + 32 := by
  induction n with
  | zero =>
    have hh : major 0 = fun t => 8*ramp 1 t := by ext; simp [major]
    rw [hh]
    refine ⟨(ramp_ok _ (by norm_num : (0:ℝ) ≤ 1)).1.const_mul _, ?_⟩
    rw [integral_const_mul, (ramp_ok _ (by norm_num : (0:ℝ) ≤ 1)).2]
    norm_num
  | succ n ih =>
    have hh : major (n+1) = fun t => major n t + 4*ramp (2^(n+1)) t := by
      funext t; unfold major; rw [sum_range_succ]; ring
    rw [hh]
    have hp := ramp_ok (2^(n+1)) (by positivity)
    refine ⟨ih.1.add (hp.1.const_mul _), ?_⟩
    rw [integral_add ih.1 (hp.1.const_mul _), integral_const_mul, hp.2,
      pow_succ (2:ℝ) (n+3)]
    have hv := ih.2
    rw [pow_add (2:ℝ) n 3] at hv ⊢
    rw [pow_succ (2:ℝ) n]
    linarith

/-- Integrating the excess identifies equality by all positive thresholds. -/
theorem quartic (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1) :
    12 * (gram a * gram a).trace ≤ (2^(n+3):ℝ)^2 + 32 ∧
    (12 * (gram a * gram a).trace = (2^(n+3):ℝ)^2 + 32 ↔
      ∀ t : ℝ, 0 < t → clipped (gram a) (gram_isHermitian a) t = model n t) := by
  let hG := gram_isHermitian a
  let ev := hG.eigenvalues
  have hps : (Tower.gram a).PosSemidef := by
    unfold Tower.gram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have pos (i) : 0 ≤ ev i := hps.eigenvalues_nonneg i
  have hsum : ∑ i, ev i = 2 ^ (n+3) := by
    have h := hG.trace_eq_sum_eigenvalues
    rw [show (gram a).trace = 2 ^ (n+3) * dot _ a a from trace_transpose_mul_toMatrix_mulLeft a,
      ha, mul_one] at h
    simpa using h.symm
  have comparison (t : ℝ) : (∑ i, ramp (ev i) t) ≤ major n t := by
    by_cases ht : 0 < t
    · have hh := all_levels n t ht.le a
      rw [ha, mul_one, mul_one] at hh
      simp_rw [ramp_eq _ t ht]
      rw [sum_sub_distrib, hsum, major_eq n t ht]
      exact sub_le_sub_left hh _
    · have hz (r : ℝ) : ramp r t = 0 :=
        indicator_of_notMem (show t ∉ Ioc 0 r from fun he => ht he.1) _
      simp [major, hz]
  have hi (i) (_ : i ∈ Finset.univ) := (ramp_ok _ (pos i)).1
  have h := integral_mono (integrable_finsetSum _ hi) (major_ok n).1 comparison
  rw [integral_finsetSum _ hi] at h
  simp_rw [fun i => (ramp_ok _ (pos i)).2] at h
  rw [← Finset.sum_div] at h
  have htr : (gram a * gram a).trace = ∑ i, ev i ^ 2 := by
    have hspec := hG.spectral_theorem
    rw [hspec, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
    simp only [SetLike.coe_mem, Unitary.star_mul_self_of_mem, RCLike.ofReal_real_eq_id,
      CompTriple.comp_eq, diagonal_mul_diagonal, one_mul, trace_diagonal, pow_two]
    rfl
  refine ⟨by linarith only [htr, h, (major_ok n).2], ?_⟩
  have he : 12 * (gram a * gram a).trace = (2^(n+3):ℝ)^2 + 32 ↔
      (∫ t, ∑ i, ramp (ev i) t) = ∫ t, major n t := by
    rw [integral_finsetSum _ hi]
    simp_rw [fun i => (ramp_ok _ (pos i)).2]
    rw [← Finset.sum_div]
    constructor <;> intro hx <;> linarith only [hx, htr, (major_ok n).2]
  rw [he, integral_eq_iff_of_ae_le (integrable_finsetSum _ hi) (major_ok n).1
    (Filter.Eventually.of_forall comparison)]
  have iff_pos (t : ℝ) (ht : 0 < t) :
      (∑ i, ramp (ev i) t) = major n t ↔ clipped (gram a) hG t = model n t := by
    simp_rw [ramp_eq _ t ht]
    rw [sum_sub_distrib, hsum, major_eq n t ht, sub_right_inj]
    rfl
  constructor
  · intro hae t ht
    have hc : Continuous (fun u : ℝ => clipped (gram a) hG (max u 0)) := by
      unfold clipped
      fun_prop
    have hd : Continuous (fun u : ℝ => model n (max u 0)) := by
      unfold model
      fun_prop
    have heq := (hc.ae_eq_iff_eq volume hd).mp
    have hh : (fun u : ℝ => clipped (gram a) hG (max u 0)) =ᵐ[volume]
        fun u => model n (max u 0) := by
      filter_upwards [hae] with u hu
      by_cases hp : 0 < u
      · rw [max_eq_left hp.le]
        exact (iff_pos u hp).mp hu
      · rw [max_eq_right (le_of_not_gt hp), model_low _ (by norm_num : (0:ℝ) ≤ 2)]
        unfold clipped
        simp [show ∀ i, min (hG.eigenvalues i) 0 = 0 from fun i => min_eq_right (pos i)]
    simpa only [max_eq_left ht.le] using congrFun (heq hh) t
  · intro hh
    apply Filter.Eventually.of_forall
    intro t
    by_cases ht : 0 < t
    · exact (iff_pos t ht).mpr (hh t ht)
    · have hz (r : ℝ) : ramp r t = 0 :=
        indicator_of_notMem (show t ∉ Ioc 0 r from fun he => ht he.1) _
      change (∑ i, ramp (ev i) t) = major n t
      simp [major, hz]

/-- A threshold below all positive eigenvalues counts their multiplicity. -/
theorem nullity (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (he : 12 * (gram a * gram a).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32) :
    Module.finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 3) a)) + (8 + 4 * n) = 2 ^ (n + 3) := by
  classical
  let hG := gram_isHermitian a
  let ev := hG.eigenvalues
  have hps : (Tower.gram a).PosSemidef := by
    unfold Tower.gram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have pos (i) : 0 ≤ ev i := hps.eigenvalues_nonneg i
  let S := (Finset.univ.image ev).filter (0 < ·)
  let T := insert (1:ℝ) S
  have hn : T.Nonempty := ⟨1, mem_insert_self _ _⟩
  let t := T.min' hn
  have ht : 0 < t := by
    have hh := T.min'_mem hn
    rcases mem_insert.mp hh with h|h
    · exact lt_of_lt_of_eq (by norm_num : (0:ℝ) < 1) h.symm
    · exact (mem_filter.mp h).2
  have hu : t ≤ 1 := T.min'_le _ (mem_insert_self _ _)
  have calcMin (i) : min (ev i) t = if ev i ≠ 0 then t else 0 := by
    split_ifs with h
    · exact min_eq_right (T.min'_le _ (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_image_of_mem ev (mem_univ i), lt_of_le_of_ne (pos i) (Ne.symm h)⟩)))
    · rw [not_ne_iff.mp h, min_eq_left ht.le]
  have eq : clip ev t = model n t := (quartic n a ha).2.mp he t ht
  unfold clip at eq
  simp_rw [calcMin] at eq
  rw [← sum_filter, sum_const, nsmul_eq_mul, model_low n (by linarith : t ≤ 2),
    min_eq_right hu] at eq
  have hp : #{i | ev i ≠ 0} = 8+4*n := by
    have hh : (↑(#{i | ev i ≠ 0}):ℝ) = 8+4*n :=
      mul_right_cancel₀ ht.ne' (by linarith only [eq])
    exact_mod_cast hh
  have hmult : #{i | ev i = 0} =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) 0) := by
    rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).card_filter_eigenvalues_eq
      finrank_euclideanSpace 0]
    refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i => ?_
    simp [ev, Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]
  have hk : Module.End.eigenspace (gramEnd a) 0 = LinearMap.ker (mulLeft ℝ (n+3) a) := by
    ext y
    rw [Module.End.mem_eigenspace_iff, gramEnd_apply, zero_smul, LinearMap.mem_ker, mulLeft_apply]
    constructor
    · intro h
      apply eq_zero_of_dot_self_eq_zero (fun x : ℝ => mul_self_nonneg x)
      rw [(dot_mul_adjoint _ a y _).1, h, dot_zero_right]
    · intro h; rw [h, mul_zero]
  rw [finrank_eigenspace_toEuclideanLin_gram, hk] at hmult
  rw [← hmult, ← hp]
  exact (card_filter_add_card_filter_not (s := Finset.univ) (fun i => ev i = 0)).trans
    (card_univ.trans (card_bitVec _))
end
end GramClip
