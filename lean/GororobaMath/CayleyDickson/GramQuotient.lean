/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramMask

/-!
# Signed transfer through a partition

A permutation at each state matches every raw row with one class row.
Positive and negative occurrences stay separate even at zero net weight.
-/

@[expose] public section

open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.Quotient

abbrev Row := Fin 64
abbrev Color := Fin 168

structure Block where
  value : ℤ
  weight : ℕ
  moves : ℕ
  deriving Inhabited

abbrev Blocks := Color → Block

def code (b : Block) (r : Row) := (b.moves >>> (9 * r.val)) % 512

def child (b : Block) (r : Row) : Color := Fin.ofNat 168 (code b r / 2)

def coeff (b : Block) (r : Row) : ℤ := if (code b r).testBit 0 then -1 else 1

def color (t : Mask.Tree) (s : ℕ) : Color := Fin.ofNat 168 (t.data s).2

def slot (p : ℕ) (r : Row) : Row := Fin.ofNat 64 (p >>> (6 * r.val))

def valid (bs : Blocks) (d : ℤ) (i : Color) : Prop :=
  2 * (∑ r, (bs (child (bs i) r)).weight) ≤ Fintype.card Row * (bs i).weight ∧
  (∑ r, coeff (bs i) r * (bs (child (bs i) r)).value) = (bs i).value * Fintype.card Row ∧
  |d - (bs i).value| ≤ 2 * ((bs i).weight : ℤ) * d

instance (bs : Blocks) (d : ℤ) (i : Color) : Decidable (valid bs d i) := by
  unfold valid
  infer_instance

variable {m : ℕ} (w : List (Edge (BitVec m))) (keep : Row → ℕ) (t : Mask.Tree) (bs : Blocks)

def matchesRow (b : Block) (p : ℕ) (s : ℕ) (r : Row) : Bool :=
  let a := slot p r
  let u := s &&& keep r
  decide (slot (p >>> 384) a = r ∧ (t.find u).isSome = true ∧
    color t u = child b a ∧ Mask.sign w keep s r = coeff b a)

def aligned (s : ℕ) : Bool :=
  decide (∀ r, matchesRow w keep t (bs (color t s)) (t.data s).1.toNat s r = true)

variable (d : ℤ) (ok : ∀ i, valid bs d i)

noncomputable def transfer (bs : Blocks) (d : ℤ) (h : ∀ i, valid bs d i) :
    Transfer Color Row where
  child i := child (bs i)
  sign i r := coeff (bs i) r
  weight i := (bs i).weight
  bound := by
    intro i r
    unfold coeff
    split <;> norm_num
  halve := by
    intro i
    exact_mod_cast (h i).1

include ok in
theorem agreement (h : t.all (aligned w keep t bs) = true) (n : ℕ)
    (s : ℕ) (hs : (t.find s).isSome = true) (c : ℝ) :
    rowMean (Mask.row keep) (fun rs => c * polarity (replay w (Mask.bits s) rs)) n =
      c * ((transfer bs d ok).step^[n] (fun _ => 1)) (color t s) := by
  induction n generalizing s c with
  | zero => simp [rowMean, replay, polarity]
  | succ n ih =>
    let p := (t.data s).1.toNat
    have a := of_decide_eq_true (t.checked _ h s hs :
      aligned w keep t bs s = true)
    have hr (r : Row) : slot (p >>> 384) (slot p r) = r ∧
        (t.find (s &&& keep r)).isSome = true ∧
        color t (s &&& keep r) = child (bs (color t s)) (slot p r) ∧
        Mask.sign w keep s r = coeff (bs (color t s)) (slot p r) :=
      of_decide_eq_true (a r)
    have inj : Function.Injective (slot p) :=
      Function.LeftInverse.injective (g := slot (p >>> 384)) fun r => (hr r).1
    let e := Equiv.ofBijective (slot p) (Finite.injective_iff_bijective.mp inj)
    rw [rowMean, Function.iterate_succ_apply', Transfer.step, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv e _ _ fun r => ?_
    simp only [replay, polarity_xor, ← mul_assoc, Mask.advance_bits]
    rw [ih _ (hr r).2.1, (hr r).2.2.1]
    have hsign : polarity (parity (flip (Mask.bits s) (Mask.row keep r)) w) =
        (coeff (bs (color t s)) (slot p r) : ℝ) := by
      rw [← (hr r).2.2.2]
      simp [Mask.sign, polarity, apply_ite Int.cast]
    rw [hsign]
    rfl

include ok in
theorem limit (pos : 0 < d) (i : Color) :
    Tendsto (fun n => ((transfer bs d ok).step^[n] (fun _ => 1)) i)
      atTop (𝓝 (((bs i).value : ℝ) / d)) := by
  let g := fun j => ((bs j).value : ℝ) / d
  apply (transfer bs d ok).converges (fun _ => 1) g
  · funext j
    change (∑ r, (coeff (bs j) r : ℝ) *
      (((bs (child (bs j) r)).value : ℝ) / d)) / Fintype.card Row =
      ((bs j).value : ℝ) / d
    have hr : (Fintype.card Row : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [div_eq_iff hr, div_mul_eq_mul_div]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    exact_mod_cast (ok j).2.1
  · intro j
    have hd : 0 < (d : ℝ) := by exact_mod_cast pos
    change |1 - ((bs j).value : ℝ) / d| ≤ 2 * ((bs j).weight : ℝ)
    rw [one_sub_div hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact_mod_cast (ok j).2.2

end CayleyDickson.Tower.Projection.Quotient
