/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramDescent

/-! # Reflection and both signs in the maximal-nullity reduction -/

@[expose] public section
namespace CayleyDickson.Tower.GramExtremum

theorem moment_reflection {k : ℕ} (a b : Tower ℝ k) :
    moment (mk a (-b)) = moment (mk a b) := by
  rw [moment_low, moment_low]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [gramEnd_apply, star_mk, mk_mul_mk, star_zero, zero_mul, sub_zero, zero_add,
    neg_neg, neg_mul, mul_neg, star_neg, dot_mk]
  simp only [neg_zero, sub_zero, dot_add_left, dot_add_right, dot_neg_left, dot_neg_right]
  ring

def MaxKernel (n : ℕ) (a : Tower ℝ (n + 4)) : Prop :=
  Module.finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 4) a)) + (12 + 4*n) = 2^(n + 4)

/-- The geometric input is the signed form of a maximal operand.
It requires neither a spectral identity nor maximal nullity of its child. -/
def SignedForm (n : ℕ) (x : Tower ℝ (n + 5)) : Prop :=
  ∃ a : Tower ℝ (n + 4), dot _ a a = 1 ∧ dot _ a 1 = 0 ∧ dot _ a (J (n + 3)) = 0 ∧
    (x = Real.sqrt (1/2) • mk a (J (n + 3)*a) ∨
     x = Real.sqrt (1/2) • mk a (-(J (n + 3)*a)))

theorem signed_converse
    (shape : ∀ n (x : Tower ℝ (n + 5)), dot _ x x = 1 → MaxKernel (n + 1) x → SignedForm n x)
    (n : ℕ) (x : Tower ℝ (n + 4)) (hu : dot _ x x = 1) :
    MaxKernel n x ↔ 12 * moment x = (2^(n + 4) : ℝ)^2 + 32 := by
  refine ⟨fun hx => ?_, fun h => ?_⟩
  · induction n with
    | zero =>
      have h := (GramClip.sedenion_iff x hu).mpr (by norm_num [MaxKernel] at hx; omega)
      unfold moment
      rw [h]
      norm_num
    | succ n ih =>
      obtain ⟨a, ha, ho, hj, hs⟩ := shape n x hu hx
      let r : ℝ := Real.sqrt (1/2)
      have hr : r ≠ 0 := by unfold r; positivity
      have hn : a ≠ 0 := by
        intro h
        rw [h, dot_zero_left] at ha
        exact zero_ne_one ha
      have hn' : r • a ≠ 0 := fun h => hn (eq_zero_of_smul_eq_zero hr h)
      have hk : MaxKernel n a := by
        have hk : LinearMap.ker (mulLeft ℝ (n + 4) (r • a)) =
            LinearMap.ker (mulLeft ℝ (n + 4) a) := by
          ext y
          rw [LinearMap.mem_ker, LinearMap.mem_ker, mulLeft_apply, mulLeft_apply, smul_mul_assoc']
          exact ⟨eq_zero_of_smul_eq_zero hr, fun h => by rw [h, smul_zero]⟩
        obtain ⟨b,hb⟩ : ∃ b, x = mk (r • a) b := by
          rcases hs with h|h <;> rw [h, smul_mk] <;> exact ⟨_,rfl⟩
        have hz : x ≠ 0 := by
          intro h
          rw [h, dot_zero_left] at hu
          exact zero_ne_one hu
        rw [hb] at hz hx
        have hd := GramClip.descent_rank (n + 1) _ _ hz (by norm_num [MaxKernel] at hx; omega)
          (r • a) (by simp) hn'
        rw [hk] at hd
        rw [show 8 + 4 * (n+1) = 12 + 4*n by omega] at hd
        exact hd
      have he := (liftWitness (n + 1) a ha ho hj (ih a ha hk)).2.2.2.2
      rcases hs with h|h
      · rw [h]; exact he
      · rw [h, scale_moment, moment_reflection, ← scale_moment]; exact he
  · have ht := GramClip.nullity (n + 1) x hu h
    rw [show 8 + 4 * (n+1) = 12 + 4*n by omega] at ht
    exact ht

end CayleyDickson.Tower.GramExtremum
