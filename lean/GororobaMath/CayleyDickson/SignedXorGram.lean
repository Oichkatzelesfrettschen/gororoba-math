/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Tower
public import Mathlib.Data.ZMod.Basic

/-!
# Signed XOR Gram recovery

The pure symmetric input extends by zero on the scalar row and column. A full
XOR sum includes the scalar multiplier once. Subtracting the input restores
the convention of gororoba-quantum scripts/a5_twist_moments.py phi_row.
The common-denominator convention matches rocq/quantum/SignedXorGram.v.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {k : ℕ}

/-- Integer numerator of the signed Gram map in ordinary symmetric entries. -/
def signedGram (h : BitVec k → BitVec k → ℤ) (c d : BitVec k) : ℤ :=
  (∑ w, sign k c w * sign k d w * h (d ^^^ w) (c ^^^ w)) - h c d

theorem signedGram_diag (h : BitVec k → BitVec k → ℤ) (c : BitVec k) :
    signedGram h c c = (∑ i, h i i) - h c c := by
  let e : BitVec k ≃ BitVec k := ⟨(c ^^^ ·), (c ^^^ ·), fun _ => by simp, fun _ => by simp⟩
  unfold signedGram
  congr 1
  refine Eq.trans (Finset.sum_congr rfl ?_) (e.sum_comp fun i => h i i)
  intro w _
  change sign k c w * sign k c w * h _ _ = h (c ^^^ w) (c ^^^ w)
  unfold sign
  split <;> ring

theorem signedGram_mixed (h : BitVec k → BitVec k → ℤ)
    (hs : ∀ i j, h i j = h j i) (c d : BitVec k) (hne : c ≠ d) :
    (signedGram h c d : ZMod 2) = -(h c d : ZMod 2) := by
  have unit (a b : BitVec k) : (sign k a b : ZMod 2) = 1 := by
    unfold sign
    split <;> norm_num; decide
  simp only [signedGram, Int.cast_sub, Int.cast_sum, Int.cast_mul, unit, one_mul]
  suffices (∑ w, (h (d ^^^ w) (c ^^^ w) : ZMod 2)) = 0 by rw [this, zero_sub]
  refine Finset.sum_involution (fun w _ => c ^^^ d ^^^ w) ?_ ?_
    (fun _ _ => Finset.mem_univ _) (fun _ _ => by simp)
  · intro w _
    have left : d ^^^ (c ^^^ d ^^^ w) = c ^^^ w := by
      rw [BitVec.xor_comm c d, BitVec.xor_assoc]; simp
    have right : c ^^^ (c ^^^ d ^^^ w) = d ^^^ w := by
      rw [BitVec.xor_assoc]; simp
    rw [left, right, hs (d ^^^ w), ← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro w _ _ he
    have e : c ^^^ d = 0#k := (BitVec.xor_left_inj w).mp (by simpa using he)
    exact hne ((BitVec.xor_left_inj d).mp (by rw [e, BitVec.xor_self]))

/-- A pure input has zero scalar row. Symmetry supplies the zero scalar column. -/
def GramKernel (h : BitVec k → BitVec k → ℤ) : Prop :=
  (∀ i j, h i j = h j i) ∧ (∀ j, h 0 j = 0) ∧
  ∀ c d, c ≠ 0 → d ≠ 0 → signedGram h c d = 0

theorem GramKernel.trace_zero {h : BitVec k → BitVec k → ℤ} (H : GramKernel h)
    (hk : 4 ≤ 2 ^ k) : ∑ i, h i i = 0 := by
  let t := ∑ i, h i i
  have diag (i : BitVec k) : h i i = t - if i = 0 then t else 0 := by
    by_cases hi : i = 0
    · rw [hi, H.2.1, ite_eq_left rfl, sub_self]
    · rw [ite_eq_right hi, sub_zero]
      exact (sub_eq_zero.mp ((signedGram_diag h i).symm.trans (H.2.2 i i hi hi))).symm
  have E : t = (2 ^ k : ℤ) * t - t := by
    calc
      t = ∑ i : BitVec k, (t - if i = 0 then t else 0) :=
        Finset.sum_congr rfl fun i _ => diag i
      _ = (2 ^ k : ℤ) * t - t := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
        simp
  have pos : (4 : ℤ) ≤ 2 ^ k := by exact_mod_cast hk
  have z : ((2:ℤ)^k - 2) * t = 0 := by linarith
  exact (mul_eq_zero.mp z).resolve_left (by omega)

theorem GramKernel.divides {h : BitVec k → BitVec k → ℤ} (H : GramKernel h)
    (hk : 4 ≤ 2 ^ k) (i j : BitVec k) : 2 ∣ h i j := by
  by_cases hi : i = 0
  · rw [hi, H.2.1]; exact dvd_zero _
  by_cases hj : j = 0
  · rw [hj, H.1, H.2.1]; exact dvd_zero _
  have Z := H.2.2 i j hi hj
  by_cases eq : i = j
  · subst j
    rw [signedGram_diag, H.trace_zero hk, zero_sub, neg_eq_zero] at Z
    rw [Z]; exact dvd_zero _
  have E := signedGram_mixed h H.1 i j eq
  rw [Z, Int.cast_zero] at E
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (neg_eq_zero.mp E.symm)

theorem GramKernel.halve {h : BitVec k → BitVec k → ℤ} (H : GramKernel h)
    (hk : 4 ≤ 2 ^ k) : GramKernel (fun i j => h i j / 2) := by
  refine ⟨fun i j => by dsimp; rw [H.1], fun j => by change h 0 j / 2 = 0; rw [H.2.1]; rfl, ?_⟩
  intro c d hc hd
  apply (mul_eq_zero.mp (show signedGram (fun i j => h i j / 2) c d * 2 = 0 from ?_)).resolve_right
  · decide
  rw [← H.2.2 c d hc hd]
  simp only [signedGram, sub_mul, Finset.sum_mul, mul_assoc,
    Int.ediv_mul_cancel (H.divides hk _ _)]

theorem GramKernel.zero {h : BitVec k → BitVec k → ℤ} (H : GramKernel h)
    (hk : 4 ≤ 2 ^ k) (i j : BitVec k) : h i j = 0 := by
  suffices ∀ m : ℕ, ∀ g : BitVec k → BitVec k → ℤ, GramKernel g →
      (g i j).natAbs ≤ m → g i j = 0 from this _ h H le_rfl
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro g G bound
    have e := Int.ediv_mul_cancel (G.divides hk i j)
    have u : g i j / 2 = 0 := ih _ (G.halve hk) (by omega)
    omega

/-- The input and the output share one positive denominator. -/
theorem rational_kernel (hk : 4 ≤ 2 ^ k) (h : BitVec k → BitVec k → ℤ)
    (den : ℕ) (hd : 0 < den) (hs : ∀ i j, h i j = h j i) (hz : ∀ j, h 0 j = 0)
    (hg : ∀ i j, i ≠ 0 → j ≠ 0 → (signedGram h i j : ℚ) / den = 0)
    (i j : BitVec k) : (h i j : ℚ) / den = 0 := by
  have H : GramKernel h := by
    refine ⟨hs, hz, ?_⟩
    intro c d hc hh
    have e := (div_eq_zero_iff.mp (hg c d hc hh)).resolve_right (by positivity)
    exact_mod_cast e
  rw [H.zero hk, Int.cast_zero, zero_div]

end CayleyDickson.Tower
