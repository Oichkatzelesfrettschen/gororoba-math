/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DihedralDescent
public import GororobaMath.CayleyDickson.TwoTermRecursion
public import GororobaMath.CayleyDickson.TraceForm

/-!
# The distinguished imaginary axis from two-term zero divisors

The real case of Eakin and Sathaye (1990), Lemma 2.1(i), follows
from the mixed nullity recursion. Each nonzero lower index pairs
with the previous doubling unit, except that the unit itself needs
a different partner. Both signs have positive nullity from level four.
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.Symmetry
open Module
variable {k : ℕ}

theorem preserves_dot (f : automorphisms k) (x y : Tower ℝ k) :
    dot k (f.val x) (f.val y) = dot k x y := by
  have h : f.val (star y) = star (f.val y) := by
    rw [star_eq_smul_one_sub, star_eq_smul_one_sub, _root_.map_sub,
      _root_.map_smul, preserves_one, preserves_re]
  rw [← re_mul_star, ← h, ← f.property, preserves_re, re_mul_star]

private theorem perp (f : automorphisms (k + 1)) (x : Tower ℝ (k + 1))
    (h : 0 < finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) x))) :
    dot (k + 1) x (f.val (mk 0 1)) = 0 := by
  have := Module.finrank_pos_iff.mp h
  obtain ⟨y, hy⟩ := exists_ne (0 : LinearMap.ker (mulLeft ℝ (k + 1) x))
  have p : f.val.symm x * f.val.symm y.val = 0 := by
    apply f.val.injective
    rw [f.property, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      _root_.map_zero]
    exact y.property
  have q : f.val.symm y.val ≠ 0 := fun e =>
    hy (Subtype.ext (f.val.symm.injective (e.trans (_root_.map_zero f.val.symm).symm)))
  have r := (dot_one_eq_zero_and_dot_mk_zero_one_of_mul_eq_zero
    (fun t : ℝ => mul_self_nonneg t) p q).2
  rw [← preserves_dot f, LinearEquiv.apply_symm_apply] at r
  exact r

private theorem both (hk : 3 ≤ k) (f : automorphisms (k + 1))
    {a b : BitVec k} (ha : a ≠ 0#k) (hb : b ≠ 0#k) (hab : a ≠ b)
    (hz : alignedPairCount k a b = 0) :
    dot (k + 1) (e ℝ (k + 1) (BitVec.cons false a)) (f.val (mk 0 1)) = 0 ∧
    dot (k + 1) (e ℝ (k + 1) (BitVec.cons true b)) (f.val (mk 0 1)) = 0 := by
  have r := alignedPairCount_false_true_add ha hb hab
  have l : 2 ^ 3 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk
  have h : 0 < alignedPairCount (k + 1) (BitVec.cons false a) (BitVec.cons true b) := by omega
  have ne : BitVec.cons false a ≠ BitVec.cons true b :=
    fun eq => by simpa using congrArg BitVec.msb eq
  have h₂ : IsLeftRegular (2 : ℝ) := fun _ _ eq => mul_left_cancel₀ two_ne_zero eq
  have p := perp f _ (show
    0 < finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1)
      (e ℝ (k + 1) (BitVec.cons false a) + e ℝ (k + 1) (BitVec.cons true b)))) by
    rw [finrank_ker_mulLeft_e_add_e h₂]; exact h)
  have q := perp f _ (show 0 < finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1)
      (e ℝ (k + 1) (BitVec.cons false a) - e ℝ (k + 1) (BitVec.cons true b)))) by
    rw [finrank_ker_mulLeft_e_sub_e h₂ _ ne]; exact h)
  rw [dot_add_left] at p
  rw [dot_sub_left] at q
  constructor <;> linarith

private theorem partner_exists (hk : 3 ≤ k) (a : BitVec k) (ha : a ≠ 0#k) :
    ∃ b : BitVec k, b ≠ 0#k ∧ a ≠ b ∧ alignedPairCount k a b = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hm; subst k
  by_cases h : a = BitVec.cons true 0#(m + 2)
  · subst a
    refine ⟨BitVec.cons false (BitVec.cons true 0#(m + 1)), ?_, ?_, alignedPairCount_top_left _ _⟩
    · intro eq
      have q := congrArg (BitVec.setWidth (m + 2)) eq
      simp only [BitVec.setWidth_cons, BitVec.setWidth_zero] at q
      simpa using congrArg BitVec.msb q
    · intro eq
      simpa using congrArg BitVec.msb eq
  · exact ⟨BitVec.cons true 0#(m + 2), fun eq => by simpa using congrArg BitVec.msb eq,
      h, alignedPairCount_top_right _ _⟩

private theorem coord (x : Tower ℝ k) (i : BitVec k) :
    (basis ℝ k).repr x i = dot k (e ℝ k i) x := by
  simp [dot_eq_sum_repr, repr_e]

private theorem outside (hk : 3 ≤ k) (f : automorphisms (k + 1))
    (i : BitVec (k + 1)) (hi : i ≠ BitVec.cons true 0#k) :
    dot (k + 1) (e ℝ (k + 1) i) (f.val (mk 0 1)) = 0 := by
  by_cases hz : i = 0#(k + 1)
  · subst i
    rw [e_zero, dot_comm, dot_one_right, preserves_re]
    change re k (0 : Tower ℝ k) = 0
    rw [← dot_one_right, dot_zero_left]
  let a := i.setWidth k
  have ha : a ≠ 0#k := by
    intro h
    change i.setWidth k = 0#k at h
    cases he : i.msb with
    | false => exact hz ((setWidth_eq_zero_iff he).mp h)
    | true => exact hi (by rw [← BitVec.cons_msb_setWidth i, he, h])
  obtain ⟨b,hb,hab,h⟩ := partner_exists hk a ha
  conv => lhs; arg 2; arg 3; rw [← BitVec.cons_msb_setWidth i]
  cases i.msb
  · exact (both hk f ha hb hab h).1
  · exact (both hk f hb ha (Ne.symm hab) ((alignedPairCount_comm k b a).trans h)).2

/-- Every real automorphism preserves the newest imaginary axis
from level four on. Fixing its sign still allows a mixing rotation. -/
theorem unit_sign (hk : 3 ≤ k) (f : automorphisms (k + 1)) :
    f.val (mk 0 1) = mk 0 1 ∨ f.val (mk 0 1) = -(mk 0 1) := by
  let t := BitVec.cons true 0#k
  let j : Tower ℝ (k + 1) := mk 0 1
  have ej : e ℝ (k + 1) t = j := by
    unfold t j
    rw [e_succ_of_msb (p := BitVec.cons true 0#k) (by simp), BitVec.setWidth_cons, e_zero]
  let c := dot (k + 1) j (f.val j)
  have hj : dot (k + 1) j j = 1 := by rw [← ej, dot_e_e, ite_eq_left rfl]
  have h : f.val j = c • j := by
    apply (basis ℝ (k + 1)).repr.injective
    ext i
    rw [coord, coord, dot_smul_right]
    by_cases he : i = t
    · subst i; rw [ej, hj, mul_one]
    · rw [outside hk f i he, ← ej, dot_e_e, ite_eq_right he, mul_zero]
  have sq := preserves_dot f j j
  rw [h, dot_smul_left, dot_smul_right, hj, mul_one] at sq
  rcases mul_self_eq_one_iff.mp sq with hc | hc
  · left; rw [hc, one_smul] at h; exact h
  · right; rw [hc, neg_one_smul] at h; exact h

open DihedralGroup

private theorem reflected (f : automorphisms (k + 2)) (i : ZMod 3) (x y : Tower ℝ (k + 1)) :
    (f * (symmetry k (sr i))⁻¹).val (mk x y) =
    (f * (symmetry k (r i))⁻¹).val (mk x (-y)) := by
  change (f.val * (mirror (k + 1) * rot k i)⁻¹) (mk x y) = _
  rw [mul_inv_rev]
  rfl

/-- Only the three rotations need testing on the lower algebra.
Reflection fixes that algebra pointwise and corrects the remaining sign. -/
theorem rotation_range (hk : 2 ≤ k) (f : automorphisms (k + 2)) :
    f ∈ Set.range (product k) ↔ ∃ i : ZMod 3,
      PreservesLower (f * (symmetry k (r i))⁻¹).val := by
  have same (i : ZMod 3) :
      PreservesLower (f * (symmetry k (sr i))⁻¹).val ↔
      PreservesLower (f * (symmetry k (r i))⁻¹).val := by
    simp only [PreservesLower, reflected, neg_zero]
  rw [product_range]
  constructor
  · rintro ⟨i, h, -⟩
    cases i with
    | r i => exact ⟨i,h⟩
    | sr i => exact ⟨i,(same i).mp h⟩
  · rintro ⟨i,h⟩
    rcases unit_sign (k := k + 1) (by omega) (f * (symmetry k (r i))⁻¹) with e | e
    · exact ⟨r i, h, e⟩
    · refine ⟨sr i, (same i).mpr h, ?_⟩
      rw [reflected, show mk (0 : Tower ℝ (k + 1)) (-1) = -mk 0 1 by
        rw [neg_mk, neg_zero], _root_.map_neg, e, neg_neg]

end CayleyDickson.Tower.Symmetry
