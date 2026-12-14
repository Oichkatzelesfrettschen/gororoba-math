/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramSigns
public import GororobaMath.CayleyDickson.CommonKernelParity
public import GororobaMath.CayleyDickson.ComplexPairKernel

/-! # Maximal kernels and complex dependence of the halves -/

@[expose] public section
namespace CayleyDickson.Tower.GramExtremum
open Module

variable {n : ℕ} {a b : Tower ℝ (n + 4)}
theorem gap {x : Tower ℝ (n + 5)} (h : MaxKernel (n + 1) x) (ha : a ≠ 0) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 5) x)) >
      2 * finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 4) a)) := by
  have h₁ := finrank_ker_mulLeft_add_le (by omega : 2 ≤ n + 4) a ha
  change finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 5) x)) +
    (12 + 4 * (n + 1)) = 2 ^ (n + 5) at h
  rw [pow_succ] at h
  omega

theorem split_zero {k : ℕ} (x : Tower ℝ k) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk 0 x))) =
      2 * finrank ℝ (LinearMap.ker (mulLeft ℝ k x)) ∧
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk x 0))) =
      2 * finrank ℝ (LinearMap.ker (mulLeft ℝ k x)) := by
  have hs := fun t : ℝ => mul_self_nonneg t
  have hz : (0 : ℝ) • x = 0 := zero_smul ℝ x
  have ho : (1 : ℝ) • x = x := one_smul ℝ x
  constructor
  · rw [← show mk ((0 : ℝ) • x) ((1 : ℝ) • x) = mk 0 x from congrArg₂ mk hz ho]
    exact
      finrank_ker_mulLeft_mk_smul hs x (α := 0) (β := 1) (by norm_num)
  · rw [← show mk ((1 : ℝ) • x) ((0 : ℝ) • x) = mk x 0 from congrArg₂ mk ho hz]
    exact
      finrank_ker_mulLeft_mk_smul hs x (α := 1) (β := 0) (by norm_num)

theorem overlap_bound (d r s j : ℕ) (hd : 2 ≤ d) (hr : r + (12 + 4 * (j + 1)) = d * 2)
    (hi : r ≤ d - 2 + s) : s + (14 + 4 * j) ≥ d := by omega

set_option maxHeartbeats 500000 in
-- Comparing the intersection at the two equivalent tower indices uses 383870 heartbeats.
theorem common_rank (hx : mk a b ≠ 0) (h : MaxKernel (n + 1) (mk a b)) :
    finrank ℝ (↥(LinearMap.ker (mulLeft ℝ (n + 4) a) ⊓
      LinearMap.ker (mulLeft ℝ (n + 4) b))) + (14 + 4 * n) ≥ 2 ^ (n + 4) := by
  have hi := finrank_ker_mulLeft_mk_le_sub_two_add_inf (fun x : ℝ => mul_self_nonneg x) hx
  change finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 5) (mk a b))) +
    (12 + 4 * (n + 1)) = 2 ^ (n + 5) at h
  rw [pow_succ] at h
  have hp : (2 : ℕ) ^ 1 ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  exact overlap_bound _ _ _ n hp h hi

theorem halves (hx : mk a b ≠ 0) (h : MaxKernel (n + 1) (mk a b)) :
    a ≠ 0 ∧ b ≠ 0 ∧ MaxKernel n a ∧ MaxKernel n b ∧
      finrank ℝ (↥(LinearMap.ker (mulLeft ℝ (n + 4) a) ⊓
        LinearMap.ker (mulLeft ℝ (n + 4) b))) + (14 + 4 * n) ≥ 2 ^ (n + 4) := by
  have ha : a ≠ 0 := by
    intro hz
    subst a
    have hb : b ≠ 0 := by intro e; subst b; exact hx rfl
    exact (gap h hb).ne (split_zero b).1.symm
  have hb : b ≠ 0 := by
    intro hz
    subst b
    exact (gap h ha).ne (split_zero a).2.symm
  have hd := GramClip.descent_rank (n + 1) a b hx (by
    rw [show 8 + 4 * (n + 1 + 1) = 12 + 4 * (n + 1) by omega]; exact h)
  rw [show 8 + 4 * (n + 1) = 12 + 4 * n by omega] at hd
  exact ⟨ha, hb, hd a (by simp) ha, hd b (by simp) hb, common_rank hx h⟩

theorem pure_halves (hn : a ≠ 0) (h : MaxKernel n a) :
    dot _ a 1 = 0 ∧ dot _ a (J (n + 3)) = 0 := by
  have hp : 12 + 4 * n < 2 ^ (n + 4) := by
    clear hn h; generalize n = m
    induction m with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  let K := LinearMap.ker (mulLeft ℝ (n + 4) a)
  have hk : 0 < finrank ℝ K := by unfold MaxKernel at h; unfold K; omega
  let _ := Module.nontrivial_of_finrank_pos hk
  obtain ⟨y, hy⟩ := exists_ne (0 : K)
  have hy' : y.val ≠ 0 := fun he => hy (Subtype.ext he)
  have he : a * y.val = 0 := y.property
  obtain ⟨p,q,ha⟩ : ∃ p q : Tower ℝ (n + 3), a = mk p q := ⟨_,_,rfl⟩
  obtain ⟨c,d,hd⟩ : ∃ c d : Tower ℝ (n + 3), y.val = mk c d := ⟨_,_,rfl⟩
  rw [hd] at hy' he
  rw [ha] at he hn ⊢
  obtain ⟨u,v,_⟩ := re_halves_eq_zero_of_mk_mul_eq_zero (fun x : ℝ => mul_self_nonneg x)
    he hn hy'
  rw [dot_one_right, re_mk, dot_mk, dot_zero_right, dot_one_right, u, v, zero_add]
  exact ⟨rfl,rfl⟩

theorem turn_aux {k : ℕ} (p q : Tower ℝ k) (hu : re _ p = 0) (hv : re _ q = 0)
    (u v : ℝ)
    (hg : finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p q) (cs u v * mk p q)))) >
      2 * finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk p q)))) :
    cs u v * mk p q = J k * mk p q ∨ cs u v * mk p q = -(J k * mk p q) := by
  have balance : 1 ^ 2 - 0 ^ 2 + (u ^ 2 - v ^ 2) = 0 ∧
      2 * (1 * 0 + u * v) = 0 := by
    by_contra! hh
    have e := finrank_ker_mk_cs (star_eq_neg_of_re_eq_zero hu) (star_eq_neg_of_re_eq_zero hv)
      (r := 1) (s := 0) (u := u) (v := v) (by tauto)
    rw [show (cs 1 0 : Tower ℝ (k + 1)) = 1 by simp [cs], one_mul] at e
    exact hg.ne e.symm
  have hv0 : v ≠ 0 := by intro hz; nlinarith [balance.1]
  have hu0 : u = 0 := (mul_eq_zero.mp (show u * v = 0 by linarith [balance.2])).resolve_right hv0
  have hsq : (v - 1) * (v + 1) = 0 := by rw [hu0] at balance; nlinarith [balance.1]
  rcases mul_eq_zero.mp hsq with he|he
  · left; rw [hu0, sub_eq_zero.mp he]; simp [cs, J]
  · right; rw [hu0, show v = -1 by linarith]; simp [cs, J, neg_mul]

/-- Once the halves are complex dependent, only a quarter turn can
attain maximal nullity. -/
theorem quarter_turn (ha : a ≠ 0) (h : MaxKernel (n + 1) (mk a b))
    (hd : ∃ u v : ℝ, b = cs u v * a) :
    b = J (n + 3) * a ∨ b = -(J (n + 3) * a) := by
  have hx : mk a b ≠ 0 := by
    intro e
    rw [zero_eq_mk, mk_inj] at e
    exact ha e.1
  obtain ⟨hu,hv⟩ := pure_halves ha (halves hx h).2.2.1
  obtain ⟨u,v,rfl⟩ := hd
  have hg := gap h ha
  obtain ⟨p,q,rfl⟩ : ∃ p q : Tower ℝ (n + 3), a = mk p q := ⟨_,_,rfl⟩
  rw [dot_one_right, re_mk] at hu
  rw [dot_mk, dot_zero_right, zero_add, dot_one_right] at hv
  exact turn_aux p q hu hv u v hg
theorem shape_of_complex (hu : dot _ (mk a b) (mk a b) = 1)
    (h : MaxKernel (n + 1) (mk a b)) (hd : ∃ u v : ℝ, b = cs u v * a) :
    SignedForm n (mk a b) := by
  have hx : mk a b ≠ 0 := by
    intro e
    rw [e, dot_zero_left] at hu
    exact zero_ne_one hu
  have hm := halves hx h
  obtain ⟨ho, hj⟩ := pure_halves hm.1 hm.2.2.1
  have ht := quarter_turn hm.1 h hd
  have hn : dot _ b b = dot _ a a := by
    rcases ht with he|he
    · rw [he, jdot]
    · rw [he, dot_neg_left, dot_neg_right, neg_neg, jdot]
  rw [dot_mk, hn] at hu
  let r := Real.sqrt (1/2)
  have hr : r ≠ 0 := by unfold r; positivity
  have hr2 : r ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  refine ⟨r⁻¹ • a, ?_, ?_, ?_, ?_⟩
  · rw [dot_smul_left, dot_smul_right, show dot _ a a = 1/2 by linarith, ← hr2]
    field_simp
  · rw [dot_smul_left, ho, mul_zero]
  · rw [dot_smul_left, hj, mul_zero]
  · have he : r • (r⁻¹ • a) = a := smul_inv_smul₀ hr a
    rcases ht with hb|hb
    · left
      rw [smul_mk, he, ← mul_smul_comm', he, hb]
    · right
      rw [smul_mk, he, smul_neg, ← mul_smul_comm', he, hb]

theorem converse_of_complex
    (line : ∀ (j : ℕ) (a b : Tower ℝ (j + 4)), dot _ (mk a b) (mk a b) = 1 →
      MaxKernel (j + 1) (mk a b) → ∃ u v : ℝ, b = cs u v * a)
    (j : ℕ) (x : Tower ℝ (j + 4)) (hu : dot _ x x = 1) :
    MaxKernel j x ↔ 12 * moment x = (2 ^ (j + 4) : ℝ) ^ 2 + 32 := by
  refine signed_converse ?_ j x hu
  intro i y hy hk
  obtain ⟨c,d,rfl⟩ : ∃ c d : Tower ℝ (i + 4), y = mk c d := ⟨_,_,rfl⟩
  exact shape_of_complex hy hk (line i c d hy hk)
end CayleyDickson.Tower.GramExtremum
