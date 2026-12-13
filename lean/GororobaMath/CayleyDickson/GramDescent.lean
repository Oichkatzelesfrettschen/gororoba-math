/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramClip
public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.GramExtremum
public import GororobaMath.CayleyDickson.GramWitnessTransfer

/-!
# Descent of equality through Gram compression

The real tower uses left multiplication. Each half of a unit pair
retains its own squared norm. Both the clipping threshold and the
comparison scale by that squared norm, including for a zero half.
-/

@[expose] public section
open Finset Matrix CayleyDickson CayleyDickson.Tower
namespace GramClip
noncomputable section

def part {k : ℕ} (a : Tower ℝ k) (t : ℝ) :=
  clipped (gram a) (gram_isHermitian a) (t * dot k a a)

theorem split_bound {k : ℕ} (a b : Tower ℝ k) (t : ℝ) (ht : 0 ≤ t) :
    2 * (part a t + part b t) ≤ part (Tower.mk a b) (2 * t) := by
  apply (variational _ _ _ _).mpr
  intro P hs hp
  have bound (x : Tower ℝ k) (Q : Matrix (BitVec k) (BitVec k) ℝ)
      (hq : Qᵀ = Q) (hi : Q*Q = Q) (hr : Q.trace ≤ P.trace) :
      (gram x * Q).trace ≤ (t * P.trace + 2 ^ k) * dot k x x - part x t := by
    have hw := (variational _ _ _ _).mp (le_refl (part x t)) Q hq hi
    rw [show (gram x).trace = 2 ^ k * dot k x x from trace_transpose_mul_toMatrix_mulLeft x] at hw
    have hx := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) k x
    linarith only [hw, mul_le_mul_of_nonneg_left hr (mul_nonneg ht hx)]
  obtain ⟨U, V, hu, uu, tu, hv, vv, tv, h⟩ :=
    GramPrefix.towerCompression (Tower.mk a b) P hs hp
  rw [GramPrefix.diagonalBlock, GramPrefix.diagonalBlock, Matrix.add_mul, Matrix.add_mul,
    trace_add, trace_add] at h
  rw [show (gram (Tower.mk a b)).trace = 2 ^ (k + 1) * dot _ (Tower.mk a b) (Tower.mk a b)
    from trace_transpose_mul_toMatrix_mulLeft _, dot_mk, pow_succ]
  linarith only [h, bound a U hu uu tu, bound b U hu uu tu,
    bound a V hv vv tv, bound b V hv vv tv]

theorem inherit_high (n : ℕ) (a b : Tower ℝ (n + 3))
    (ha : dot _ (Tower.mk a b) (Tower.mk a b) = 1)
    (he : 12 * (gram (Tower.mk a b) * gram (Tower.mk a b)).trace = (2 ^ (n + 4) : ℝ) ^ 2 + 32)
    (t : ℝ) (ht : 1 ≤ t) :
    part a t = model n t * dot _ a a ∧ part b t = model n t * dot _ b b := by
  have ht' : 0 ≤ t := by linarith
  have h := (quartic (n + 1) _ ha).2.mp he (2 * t) (by linarith)
  rw [model_high _ (by linarith : 2 ≤ 2 * t), show 2 * t/2 = t by ring] at h
  have h2 := split_bound a b t ht'
  unfold part at h2 ⊢
  rw [ha, mul_one, h] at h2
  rw [dot_mk] at ha
  have hh := congrArg (model n t * ·) ha
  constructor <;> apply le_antisymm
  · linarith only [h2, hh, all_levels n t ht' b]
  · exact all_levels n t ht' a
  · linarith only [h2, hh, all_levels n t ht' a]
  · exact all_levels n t ht' b

theorem descent_rank (n : ℕ) (a b : Tower ℝ (n + 3))
    (hx : Tower.mk a b ≠ 0)
    (hr : Module.finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 4) (Tower.mk a b))) +
      (8 + 4 * (n + 1)) = 2 ^ (n + 4)) :
    ∀ x ∈ ({a, b} : Set (Tower ℝ (n + 3))), x ≠ 0 →
      Module.finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 3) x)) + (8 + 4 * n) = 2 ^ (n + 3) := by
  intro x h hx'
  have hi : LinearMap.ker (mulLeft ℝ (n + 3) a) ⊓ LinearMap.ker (mulLeft ℝ (n + 3) b) ≤
      LinearMap.ker (mulLeft ℝ (n + 3) x) := by
    rcases h with rfl|h
    · exact inf_le_left
    · rw [Set.mem_singleton_iff.mp h]
      exact inf_le_right
  have h1 := (finrank_ker_mulLeft_mk_le_add_inf (fun r : ℝ => mul_self_nonneg r) hx).trans
    (Nat.add_le_add_left (Submodule.finrank_mono hi) _)
  have h2 := four_dvd_finrank_ker_mulLeft_of_ne_zero (by omega : 1 ≤ n + 2) hx'
  change 4 ∣ Module.finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 3) x)) at h2
  have h3 := finrank_ker_mulLeft_add_le (by omega : 2 ≤ n + 3) x hx'
  have h4 : 4 ∣ 2 ^ (n + 3) := by
    exact pow_dvd_pow 2 (by omega : 2 ≤ n + 3)
  rw [pow_succ] at hr
  change Module.finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 3 + 1) (Tower.mk a b))) +
    (8 + 4 * (n + 1)) = 2 ^ (n + 3) * 2 at hr
  omega

theorem rank_low (n : ℕ) (a : Tower ℝ (n + 3))
    (hr : a ≠ 0 → Module.finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 3) a)) +
      (8 + 4 * n) = 2 ^ (n + 3))
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    part a t = model n t * dot _ a a := by
  classical
  apply le_antisymm _ (all_levels n t ht a)
  let hG := gram_isHermitian a
  let ev := hG.eigenvalues
  have hclip : part a t ≤ (↑(#{i | ev i ≠ 0}) : ℝ) * (t * dot _ a a) := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    unfold part clipped
    apply sum_le_sum
    intro i _
    change min (ev i) _ ≤ _
    split_ifs with h
    · exact min_le_right _ _
    · rw [not_ne_iff.mp h]
      exact min_le_left _ _
  by_cases hz : a = 0
  · exact hclip.trans (by rw [hz, dot_zero_left, mul_zero, mul_zero, mul_zero])
  have hmult : #{i | ev i = 0} =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) 0) := by
    rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).card_filter_eigenvalues_eq
      finrank_euclideanSpace 0]
    refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i => ?_
    simp [ev, Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]
  have hk : Module.End.eigenspace (gramEnd a) 0 = LinearMap.ker (mulLeft ℝ (n + 3) a) := by
    ext y
    rw [Module.End.mem_eigenspace_iff, gramEnd_apply, zero_smul, LinearMap.mem_ker, mulLeft_apply]
    constructor
    · intro h
      apply eq_zero_of_dot_self_eq_zero (fun x : ℝ => mul_self_nonneg x)
      rw [(dot_mul_adjoint _ a y _).1, h, dot_zero_right]
    · intro h; rw [h, mul_zero]
  rw [finrank_eigenspace_toEuclideanLin_gram, hk] at hmult
  have hc := (card_filter_add_card_filter_not (s := Finset.univ) (fun i => ev i = 0)).trans
    (card_univ.trans (card_bitVec _))
  have hp : #{i | ev i ≠ 0} = 8 + 4 * n := by
    rw [hmult] at hc
    exact Nat.add_left_cancel (hc.trans (hr hz).symm)
  rw [hp] at hclip
  rw [model_low n (by linarith : t ≤ 2), min_eq_right hu]
  push_cast at hclip
  unfold part at hclip
  linarith only [hclip]

/-- Each half of a maximizing pair saturates every scaled clipped bound. -/
theorem descent (n : ℕ) (a b : Tower ℝ (n + 3))
    (ha : dot _ (Tower.mk a b) (Tower.mk a b) = 1)
    (he : 12 * (gram (Tower.mk a b) * gram (Tower.mk a b)).trace = (2 ^ (n + 4) : ℝ) ^ 2 + 32)
    (t : ℝ) (ht : 0 ≤ t) :
    part a t = model n t * dot _ a a ∧ part b t = model n t * dot _ b b := by
  rcases le_total 1 t with h|h
  · exact inherit_high n a b ha he t h
  have hx : Tower.mk a b ≠ 0 := by
    intro hz
    rw [hz, dot_zero_left] at ha
    exact zero_ne_one ha
  have hr := descent_rank n a b hx (nullity (n + 1) _ ha he)
  exact ⟨rank_low n a (hr a (by simp)) t ht h, rank_low n b (hr b (by simp)) t ht h⟩

end
end GramClip

namespace CayleyDickson.Tower.GramExtremum
open GramWitnessTransfer

/-- Start with the first imaginary unit in dimension eight.
The unnormalized recursion uses the newest unit on the left. -/
noncomputable def binary : (n : ℕ) → Tower ℝ (n + 3)
  | 0 => mk (mk (J 0) 0) 0
  | n + 1 => mk (binary n) (J (n + 2) * binary n)

theorem binary_scaled (n : ℕ) :
    ∃ a : Tower ℝ (n + 3), dot _ a a = 1 ∧ dot _ a 1 = 0 ∧ dot _ a (J (n + 2)) = 0 ∧
      12 * moment a = (2 ^ (n + 3) : ℝ) ^ 2 + 32 ∧
      a = (Real.sqrt (1 / 2)) ^ n • binary n := by
  induction n with
  | zero =>
    let a := binary 0
    have hJ : dot _ (J 0) (J 0) = 1 := by simpa using (jdot (k := 0) 1 1).trans (dot_one_one _)
    have ha : dot _ a a = 1 := by
      simp only [a, binary, dot_mk, dot_zero_left, add_zero, hJ]
    refine ⟨a,ha,?_,?_,?_,by rw [pow_zero, one_smul]⟩
    · rw [dot_one_right]
      simp only [a, binary, J, re_mk, re_zero]
    · simp only [a, binary, J, dot_mk, dot_zero_left, dot_zero_right, add_zero]
    · rw [moment_eq]
      have hh (i : BitVec 3) : dot _ (gramEnd a (e ℝ 3 i)) (gramEnd a (e ℝ 3 i)) = 1 := by
        rw [gramEnd_apply, star_mul_mul_of_le_three le_rfl, ha, one_smul, dot_e_e, ite_eq_left rfl]
      simp_rw [hh]
      rw [Finset.sum_const, Finset.card_univ, card_bitVec]
      norm_num
  | succ n ih =>
    obtain ⟨a, ha, h1, hj, he, rfl⟩ := ih
    obtain ⟨hw, hw1, hwj, _, hwq⟩ := liftWitness n _ ha h1 hj he
    refine ⟨_, hw, hw1, hwj, hwq, ?_⟩
    rw [binary.eq_2, pow_succ', mul_smul, mul_smul_comm', ← smul_mk]

/-- The terminal integer evaluation equals the unnormalized Gram trace.
The equality concerns the sum over states. -/
theorem binary_trace (n : ℕ) :
    (↑(ev (run (n + 1) start) (test 0)) : ℝ) =
      (gram (binary n) * gram (binary n)).trace := by
  obtain ⟨a, _, _, _, he, rfl⟩ := binary_scaled n
  rw [scale_moment, ← pow_mul, mul_comm n 4, pow_mul,
    show Real.sqrt (1 / 2) ^ 4 = 1 / 4 by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num, div_pow, one_pow] at he
  have hr := congrArg (Int.cast (R := ℝ)) (run_formula n)
  push_cast at hr
  rw [pow_add (2 : ℝ) n 3] at he
  field_simp at he
  change _ = moment (binary n)
  linarith only [hr, he]

end CayleyDickson.Tower.GramExtremum

namespace GramClip

theorem reflect_kernel (a b x y : Tower ℝ 3)
    (hu : dot _ (Tower.mk a b) (Tower.mk a b) = 1)
    (hk : Tower.mk a b * Tower.mk x y = 0) :
    gramEnd (Tower.mk a b) (Tower.mk x (-y)) = (2 : ℝ) • Tower.mk x (-y) := by
  have hz : gramEnd (Tower.mk a b) (Tower.mk x y) = 0 := by
    rw [gramEnd_apply, hk, mul_zero]
  rw [dot_mk] at hu
  have hbr := mul_mul_star_of_le_three le_rfl (star b) x
  have hbl := star_mul_mul_of_le_three le_rfl (star b) y
  rw [star_star, dot_star_star] at hbr hbl
  rw [zero_eq_mk] at hz
  simp only [gramEnd_apply, star_mk, mk_mul_mk, star_add, star_mul, star_sub,
    star_neg, star_star, neg_mul, mul_neg, neg_neg, add_mul, mul_sub,
    smul_mk, mk_inj, hbr, hbl, star_mul_mul_of_le_three le_rfl,
    mul_mul_star_of_le_three le_rfl] at hz ⊢
  have h (v : Tower ℝ 3) : dot 3 a a • v + dot 3 b b • v = v := by
    rw [← add_smul, hu, one_smul]
  rw [two_smul, two_smul]
  constructor
  · linear_combination (norm := abel) h x + h x - hz.1
  · linear_combination (norm := abel) hz.2 - h y - h y

theorem top_four (z : Tower ℝ 4) (hu : dot _ z z = 1)
    (hk : Module.finrank ℝ (LinearMap.ker (mulLeft ℝ 4 z)) = 4) :
    4 ≤ #{i | (gram_isHermitian z).eigenvalues i = 2} := by
  apply Nat.le_of_dvd _ ((forced (by decide) z).2 2)
  let hG := gram_isHermitian z
  have hm : #{i | hG.eigenvalues i = 2} =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (gram z)) 2) := by
    rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).card_filter_eigenvalues_eq
      finrank_euclideanSpace 2]
    refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]
  rw [hm, finrank_eigenspace_toEuclideanLin_gram]
  apply Module.finrank_pos_iff_exists_ne_zero.2
  obtain ⟨⟨v,hv⟩, hn⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ (LinearMap.ker (mulLeft ℝ 4 z)) by omega)
  obtain ⟨a,b,rfl⟩ : ∃ a b : Tower ℝ 3, z = Tower.mk a b := ⟨_,_,rfl⟩
  obtain ⟨x,y,rfl⟩ : ∃ x y : Tower ℝ 3, v = Tower.mk x y := ⟨_,_,rfl⟩
  refine ⟨⟨Tower.mk x (-y), Module.End.mem_eigenspace_iff.mpr
    (reflect_kernel a b x y hu hv)⟩, fun h => hn ?_⟩
  have he : Tower.mk x (-y) = 0 := congrArg Subtype.val h
  rw [zero_eq_mk, mk_inj, neg_eq_zero] at he
  apply Subtype.ext
  exact show Tower.mk x y = 0 by rw [he.1, he.2]; rfl

/-- In dimension sixteen maximal nullity characterizes the maximizers. -/
theorem sedenion_iff (z : Tower ℝ 4) (hu : dot _ z z = 1) :
    (gram z * gram z).trace = 24 ↔
      Module.finrank ℝ (LinearMap.ker (mulLeft ℝ 4 z)) = 4 := by
  constructor
  · intro h
    have := nullity 1 z hu (by rw [h]; norm_num)
    norm_num at this
    omega
  intro hk
  suffices h : 12 * (gram z * gram z).trace = (2 ^ (1 + 3) : ℝ) ^ 2 + 32 by
    norm_num at h
    linarith
  apply (quartic 1 z hu).2.mpr
  intro t ht
  rcases le_total t 1 with h|h
  · have hh := rank_low 1 z (fun _ => by rw [hk]; norm_num) t ht.le h
    unfold part at hh
    rwa [hu, mul_one, mul_one] at hh
  have hl := all_levels 1 t ht.le z
  rw [hu, mul_one, mul_one] at hl
  apply le_antisymm _ hl
  let ev := (gram_isHermitian z).eigenvalues
  have hs : ∑ i, ev i = 16 := by
    have he := (gram_isHermitian z).trace_eq_sum_eigenvalues
    rw [show (gram z).trace = 2 ^ 4 * dot _ z z from trace_transpose_mul_toMatrix_mulLeft z,
      hu] at he
    norm_num at he
    exact he.symm
  have hp (i) : min (ev i) t + (if ev i = 2 then 2 - min 2 t else 0) ≤ ev i := by
    split_ifs with hi
    · rw [hi]; linarith
    · simp
  have hd := sum_le_sum (s := univ) fun i _ => hp i
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, hs] at hd
  have hf : (4 : ℝ) ≤ ↑(#{i | ev i = 2}) := by exact_mod_cast top_four z hu hk
  change ∑ i, min (ev i) t ≤ model 1 t
  rw [model, min_eq_left h, sum_range_one, zero_add, pow_one]
  linarith only [hd, mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr (min_le_left 2 t))]

end GramClip
