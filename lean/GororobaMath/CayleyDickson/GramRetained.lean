/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramWalk
public import GororobaMath.CayleyDickson.GramWalshCompression

/-! # Retained rows of the tower multiplication matrix -/

@[expose] public section
noncomputable section
open CayleyDickson CayleyDickson.Tower Finset
namespace GramLimit.High

variable {k h : ℕ}

theorem entry {n : ℕ} (a : Tower ℝ n) (i j : BitVec n) :
    leftMatrix a i j = coefficient a (i ^^^ j) * sign n (i ^^^ j) j := by
  rw [left_entry, sum_eq_single (i ^^^ j)]
  · simp
  · intro p _ hp
    have hn : p ^^^ j ≠ i := by
      intro e
      apply hp
      rw [← e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    simp [hn]
  · simp

def coeff (a : Tower ℝ (k + h)) (b : BitVec k) (u : Bits h) : ℂ :=
  coefficient a (idx b h u)

def retained (a : Tower ℝ (k + h)) (g : BitVec k → Bits h → ℂ)
    (c : BitVec k) (x : Bits h) : ℂ :=
  ∑ b, if b = 0#k then 0 else
    ∑ v, (leftMatrix a (idx c h x) (idx b h v) : ℂ) * g b v

theorem retained_eq (a : Tower ℝ (k + h)) (g : BitVec k → Bits h → ℂ)
    (c : BitVec k) (hc : c ≠ 0#k) (x : Bits h) :
    retained a g c x = slice (coeff a) g c x +
      ∑ v, (sign (k + h) (idx 0#k h (x + v)) (idx c h v) : ℂ) *
        coeff a 0#k (x + v) * g c v := by
  let f := fun b : BitVec k =>
    ∑ v, (leftMatrix a (idx c h x) (idx b h v) : ℂ) * g b v
  have atInput (b : BitVec k) (v : Bits h) :
      (leftMatrix a (idx c h x) (idx b h v) : ℂ) =
        (sign (k + h) (idx (c ^^^ b) h (x + v)) (idx b h v) : ℂ) *
          coeff a (c ^^^ b) (x + v) := by
    rw [entry, idx_xor, Complex.ofReal_mul, mul_comm]
    simp [coeff]
  have diag : f c = ∑ v, (sign (k + h) (idx 0#k h (x + v)) (idx c h v) : ℂ) *
        coeff a 0#k (x + v) * g c v := by
    simp only [f, atInput, BitVec.xor_self]
  rw [← diag, ← show (∑ b, if b = c then f b else 0) = f c by simp]
  unfold retained slice
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b = c
  · subst b
    simp [hc, f]
  by_cases hz : b = 0#k
  · simp [hz, Ne.symm hc]
  simp only [hb, hz, or_self, ite_false, add_zero]
  let e : Equiv.Perm (Bits h) := Equiv.subLeft x
  refine Fintype.sum_equiv e _ _ fun v => ?_
  have neg (v : Bits h) : -v = v := by
    funext i
    exact (show ∀ a : ZMod 2, -a = a by decide) (v i)
  change _ = _ * _ * g b (x - (x - v))
  rw [atInput, sub_sub_cancel]
  rw [show e v = x - v from rfl, sub_sub_cancel, sub_eq_add_neg, neg]

end GramLimit.High
end
