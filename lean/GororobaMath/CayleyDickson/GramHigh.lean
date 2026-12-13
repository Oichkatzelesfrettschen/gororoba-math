/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.Tower
public import GororobaMath.CayleyDickson.GramWalsh

/-!
# High binary coordinates of the compressed multiplication operator

The first k bits index the low tower. The next h bits form an additive
group with the newest bit first. For a nonzero low label and distinct
nonzero low input, left multiplication takes the input to their XOR.
Dividing the output by its unit phase leaves a convolution with one
phase per input. The character sums use counting measure.
-/

@[expose] public section
open CayleyDickson.Tower Complex
namespace GramLimit.High
abbrev Bits (h : ℕ) := Fin h → ZMod 2
def flag (x : ZMod 2) := decide (x ≠ 0)

theorem flag_add : ∀ x y : ZMod 2, flag (x + y) = (flag x ^^ flag y) := by decide
variable {k h : ℕ}
def idx (a : BitVec k) : (h : ℕ) → Bits h → BitVec (k + h)
  | 0, _ => a
  | n + 1, u => BitVec.cons (flag (u 0)) (idx a n (fun i => u i.succ))

noncomputable def phaseI : (h : ℕ) → Bits h → ℂ
  | 0, _ => 1
  | n + 1, u => (if flag (u 0) then I else 1) * phaseI n (fun i => u i.succ)

theorem idx_xor (a b : BitVec k) (u v : Bits h) :
    idx a h u ^^^ idx b h v = idx (a ^^^ b) h (u + v) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [idx, BitVec.cons_xor_cons, Pi.add_apply, flag_add]
    exact congrArg (BitVec.cons _) (ih (fun i => u i.succ) (fun i => v i.succ))

theorem idx_ne (a : BitVec k) (ha : a ≠ 0#k) (u : Bits h) :
    idx a h u ≠ 0#(k + h) := by
  induction h with
  | zero => exact ha
  | succ h ih =>
    intro e
    exact ih _ ((cons_eq_zero_iff _ _).mp e).2

theorem phase_sign (a b : BitVec k) (ha : a ≠ 0#k) (hb : b ≠ 0#k) (hab : a ≠ b)
    (u v : Bits h) :
    (sign (k + h) (idx a h u) (idx b h v) : ℂ) =
      sign k a b * phaseI h u * phaseI h v * phaseI h (u + v) := by
  induction h with
  | zero => simp [idx, phaseI]
  | succ h ih =>
    let p : Bits h := fun i => u i.succ
    let q : Bits h := fun i => v i.succ
    have hne : idx a h p ≠ idx b h q := by
      rw [Ne, ← BitVec.xor_eq_zero_iff, idx_xor]
      exact idx_ne _ (mt BitVec.xor_eq_zero_iff.mp hab) _
    have hs : (sign (k + h + 1) (idx a (h + 1) u) (idx b (h + 1) v) : ℂ) =
        (if flag (u 0) || flag (v 0) then -1 else 1) * sign (k + h) (idx a h p) (idx b h q) := by
      rw [idx, idx]
      simp only [sign, negSign_cons, show (fun i : Fin h => u i.succ) = p from rfl,
        show (fun i : Fin h => v i.succ) = q from rfl]
      cases flag (u 0) <;> cases flag (v 0) <;> cases negSign (k + h) (idx a h p) (idx b h q) <;>
        simp [idx_ne a ha p, idx_ne b hb q, hne]
    refine hs.trans ?_
    rw [ih p q]
    simp only [phaseI, Pi.add_apply, flag_add]
    change _ = _ * (_ * phaseI h (p + q))
    cases flag (u 0) <;> cases flag (v 0) <;>
      simp only [Bool.or_self, Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        neg_mul, one_mul, bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
        p, q] <;> ring_nf <;> simp [Complex.I_sq]

theorem phase_ne (u : Bits h) : phaseI h u ≠ 0 := by
  induction h with
  | zero => simp [phaseI]
  | succ h ih =>
    rw [phaseI]
    apply mul_ne_zero _ (ih _)
    split <;> simp

theorem phase_block (a b : BitVec k) (ha : a ≠ 0#k) (hb : b ≠ 0#k) (hab : a ≠ b)
    (χ f g : Bits h → ℂ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    ∑ x, χ x * ((∑ u, (sign (k + h) (idx a h u) (idx b h (x - u)) : ℂ) *
      f u * g (x - u)) / phaseI h x) =
    sign k a b * (∑ u, χ u * (phaseI h u * f u)) * (∑ v, χ v * (phaseI h v * g v)) := by
  rw [mul_assoc, ← walshBlock χ (fun u => phaseI h u * f u) (fun v => phaseI h v * g v) hχ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [phase_sign a b ha hb hab, add_sub_cancel]
  have hx := phase_ne x
  field_simp

theorem idx_zero (a : BitVec k) (u : Bits h) :
    idx a h u = 0#(k + h) → a = 0#k ∧ u = 0 := by
  induction h with
  | zero => exact fun e => ⟨e, Subsingleton.elim _ _⟩
  | succ h ih =>
    intro he
    obtain ⟨hf, hl⟩ := (cons_eq_zero_iff _ _).mp he
    obtain ⟨ha,hu⟩ := ih _ hl
    refine ⟨ha, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simpa [flag] using hf
    | succ i => exact congrFun hu i

theorem index_bijective (k h : ℕ) :
    Function.Bijective (fun z : BitVec k × Bits h => idx z.1 h z.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ e
    have hz := (BitVec.xor_eq_zero_iff).mpr (show idx a h u = idx b h v from e)
    rw [idx_xor] at hz
    obtain ⟨hab, huv⟩ := idx_zero _ _ hz
    refine Prod.ext (BitVec.xor_eq_zero_iff.mp hab) ?_
    funext i
    have hc : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact hc _ _ (congrFun huv i)
  · have hc (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
      rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
    simp [Bits, ZMod.card, hc, pow_add]

theorem phase_norm (u : Bits h) : ‖phaseI h u‖ = 1 := by
  induction h with
  | zero => simp [phaseI]
  | succ h ih =>
    rw [phaseI, norm_mul, ih]
    split <;> simp

end GramLimit.High
