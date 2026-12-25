/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.BitVec
public import Mathlib.Data.Int.Notation

/-!
# Sign patterns of eight anticommuting units

The products of the imaginary units of an index group of order 8 follow the seven lines
`{i, j, i ^^^ j}` up to one sign for each line, which gives 128 patterns. (Sixteen of them give the
octonions, and every other one differs from one of the sixteen on a single line; no theorem here
uses or states this.) Signs of the units carry every pattern to one of the eight entries of
`SignPattern.representatives` (`SignPattern.exists_representative`). For each of them the kernel
evaluates the coefficients of one polynomial identity, `SignPattern.symCoef_eq_zero`.
-/

@[expose] public section

namespace CayleyDickson

namespace SignPattern

/-- Four bits for each ordered pair `(i, j)` of indices below 8 at position `4 (8 i + j)`: the
number of the line `{i, j, i ^^^ j}` and, as the fourth bit, whether the pair runs against its
orientation. The value 15 marks the pairs with `i = 0`, `j = 0` or `i = j`. -/
def lineTable : ℕ :=
  0xfa45dc2f2f6be3afcef9641fd31f5b9f56edf80f4bc30f8fa29180ffffffffff

/-- Four bits for each pattern: the index of the character that is trivial on the one line where the
pattern leaves an octonion pattern, and 0 for the 16 octonion patterns. -/
def twistTable : ℕ :=
  0x4266240153773515173371540622604371551732604406262400426735115377 <<< 252 +
    0x351153762400426260440623715517340622604517337151537735104266240

/-- The sign of the pair `(i, j)` in the pattern whose seven line signs are the bits of `x`. -/
def sg (x i j : ℕ) : ℤ :=
  let v := (lineTable >>> (4 * (8 * i + j))) &&& 15
  if v = 15 then 0 else if ((x >>> (v &&& 7)) ^^^ (v >>> 3)) &&& 1 = 1 then -1 else 1

/-- The sign of the twisted product. The bits of 150 are the parities of 0, ..., 7. -/
def tw (x j m : ℕ) : ℤ :=
  if (150 >>> (((twistTable >>> (4 * x)) &&& 15) &&& j)) &&& 1 = 1 then -sg x j m else sg x j m

/-- The coefficient of `A i * A j * B m * B (r ^^^ i ^^^ j ^^^ m)` before symmetrization. -/
def coef (x r i j m : ℕ) : ℤ :=
  let f := j ^^^ m
  let e := i ^^^ f
  sg x (r ^^^ e) e * sg x i f * tw x j m + if i ≠ 0 ∧ f = r then tw x j m else 0

/-- The symmetrized coefficient. -/
def symCoef (x r i j m : ℕ) : ℤ :=
  let l := r ^^^ i ^^^ j ^^^ m
  coef x r i j m + coef x r j i m + (coef x r i j l + coef x r j i l)

/-- The octonion pattern 0 and its seven neighbors, one for each line. -/
def representatives : List ℕ := [0, 1, 2, 4, 8, 16, 32, 64]

/-- The identity of the kernel vector for the eight representatives, one coefficient for each pair
`j ≤ i` and each pair `m ≤ r ^^^ i ^^^ j ^^^ m`: 10368 values, 31 s on one thread of the compute
workstation. -/
theorem symCoef_eq_zero_of_le : ∀ x ∈ representatives, ∀ r < 8, ∀ i < 8, ∀ j < i + 1, ∀ m < 8,
    m ≤ r ^^^ i ^^^ j ^^^ m → symCoef x r i j m = 0 := by
  decide +kernel

theorem xor_xor_cancel (a m : ℕ) : a ^^^ (a ^^^ m) = m := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem symCoef_swap (x r i j m : ℕ) : symCoef x r j i m = symCoef x r i j m := by
  have h : r ^^^ j ^^^ i ^^^ m = r ^^^ i ^^^ j ^^^ m := by
    rw [Nat.xor_assoc r, Nat.xor_comm j, ← Nat.xor_assoc]
  simp only [symCoef, h]
  omega

theorem symCoef_xor (x r i j m : ℕ) :
    symCoef x r i j (r ^^^ i ^^^ j ^^^ m) = symCoef x r i j m := by
  have h : r ^^^ i ^^^ j ^^^ (r ^^^ i ^^^ j ^^^ m) = m := xor_xor_cancel _ _
  simp only [symCoef, h]
  omega

/-- The identity of the kernel vector for the eight representatives, coefficient by coefficient. -/
theorem symCoef_eq_zero : ∀ x ∈ representatives, ∀ r < 8, ∀ i < 8, ∀ j < 8, ∀ m < 8,
    symCoef x r i j m = 0 := by
  have h1 : ∀ x ∈ representatives, ∀ r < 8, ∀ i < 8, ∀ j < i + 1, ∀ m < 8,
      symCoef x r i j m = 0 := fun x hx r hr i hi j hj m hm => by
    rcases Nat.le_total m (r ^^^ i ^^^ j ^^^ m) with h | h
    · exact symCoef_eq_zero_of_le x hx r hr i hi j hj m hm h
    · have hl : r ^^^ i ^^^ j ^^^ m < 2 ^ 3 := Nat.xor_lt_two_pow
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hr hi) (by omega)) hm
      rw [← symCoef_xor]
      refine symCoef_eq_zero_of_le x hx r hr i hi j hj _ hl ?_
      rwa [xor_xor_cancel]
  intro x hx r hr i hi j hj m hm
  rcases Nat.lt_or_ge j (i + 1) with h | h
  · exact h1 x hx r hr i hi j h m hm
  · rw [← symCoef_swap]
    exact h1 x hx r hr j hj i (by omega) m hm

/-- 8 values, about 1 s. -/
theorem tw_one_two : ∀ x ∈ representatives, tw x 1 2 ≠ 0 := by decide +kernel

/-- Twelve bits for each pattern: the place of its representative in the first four, and the units
whose sign changes in the other eight. -/
def unitTable : ℕ :=
  0xe00e10e20c30e30c20c10c00e40a51e61671471c60850c40e50a41271a61861 <<< 1280 +
    0x070840c50a10a00830a20820a30800810e60671e41a51851c40470c61e21c31e01e11c11c01e31c2 <<< 960 +
    0x1831a21a11a01801811821a30270a61e51a41841c50860070e70661251641441050460c714316216 <<< 640 +
    0x11601401411421631221031201211011001231020260a71241651451040870060610600430620420 <<< 320 +
    0x630400410250641e71661461c70440050240651261a7187106045004020021022003023002001000

/-- The representative of the pattern `x`. -/
def representative (x : ℕ) : ℕ := (1 <<< ((unitTable >>> (12 * x)) &&& 15)) >>> 1

/-- The sign of the unit `i` in the change of basis from the pattern `x` to its representative. -/
def unitSign (x i : ℕ) : ℤ := if (unitTable >>> (12 * x + 4 + i)) &&& 1 = 1 then -1 else 1

/-- 128 values, about 1 s. -/
theorem representative_mem : ∀ x < 128, representative x ∈ representatives ∧ unitSign x 0 = 1 := by
  decide +kernel

/-- Every pattern is its representative up to a change of signs of the units: 8192 values, 7 s. -/
theorem sg_eq_representative : ∀ x < 128, ∀ i < 8, ∀ j < 8,
    sg x i j = unitSign x i * unitSign x j * unitSign x (i ^^^ j) * sg (representative x) i j := by
  decide +kernel

/-- 8192 values, 2 s. -/
theorem sg_swap : ∀ x < 128, ∀ i < 8, ∀ j < 8, sg x j i = -sg x i j := by decide +kernel

/-- 8192 values, 3 s. -/
theorem sg_rotate : ∀ x < 128, ∀ i < 8, ∀ j < 8,
    i = 0 ∨ j = 0 ∨ i = j ∨ sg x j (i ^^^ j) = sg x i j := by decide +kernel

/-- Seven signs, one for each line, are the signs of a pattern: 128 values, under 1 s. -/
theorem exists_pattern : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool, ∃ x < 128,
    sg x 1 2 = (if b₀ then -1 else 1) ∧ sg x 1 4 = (if b₁ then -1 else 1) ∧
    sg x 1 6 = (if b₂ then -1 else 1) ∧ sg x 2 4 = (if b₃ then -1 else 1) ∧
    sg x 2 7 = (if b₄ then -1 else 1) ∧ sg x 3 7 = (if b₅ then -1 else 1) ∧
    sg x 3 6 = (if b₆ then -1 else 1) := by
  intro b₀ b₁ b₂ b₃ b₄ b₅ b₆
  refine ⟨b₀.toNat + 2 * b₁.toNat + 4 * b₂.toNat + 8 * b₃.toNat + 16 * b₄.toNat + 32 * b₅.toNat +
    64 * b₆.toNat, ?_⟩
  revert b₀ b₁ b₂ b₃ b₄ b₅ b₆
  decide +kernel

/-- A table of signs of eight units that anticommute and rotate along the lines is the table of a
representative up to a change of signs of the units. -/
theorem exists_representative {s : BitVec 3 → BitVec 3 → ℤ} (h1 : ∀ i j, s i j = 1 ∨ s i j = -1)
    (h2 : ∀ i j, i ≠ 0#3 → j ≠ 0#3 → i ≠ j → s j i = -s i j)
    (h3 : ∀ i j, i ≠ 0#3 → j ≠ 0#3 → i ≠ j → s j (i ^^^ j) = s i j) :
    ∃ y ∈ representatives, ∃ σ : BitVec 3 → ℤ, σ 0#3 = 1 ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i j, i ≠ 0#3 → j ≠ 0#3 → i ≠ j →
        s i j = σ i * σ j * σ (i ^^^ j) * sg y i.toNat j.toNat := by
  have hb : ∀ i j, ∃ b : Bool, s i j = if b then -1 else 1 := fun i j =>
    (h1 i j).elim (fun h => ⟨false, by simpa using h⟩) fun h => ⟨true, by simpa using h⟩
  obtain ⟨b₀, e₀⟩ := hb 1#3 2#3
  obtain ⟨b₁, e₁⟩ := hb 1#3 4#3
  obtain ⟨b₂, e₂⟩ := hb 1#3 6#3
  obtain ⟨b₃, e₃⟩ := hb 2#3 4#3
  obtain ⟨b₄, e₄⟩ := hb 2#3 7#3
  obtain ⟨b₅, e₅⟩ := hb 3#3 7#3
  obtain ⟨b₆, e₆⟩ := hb 3#3 6#3
  obtain ⟨x, hx, g₀, g₁, g₂, g₃, g₄, g₅, g₆⟩ := exists_pattern b₀ b₁ b₂ b₃ b₄ b₅ b₆
  let g : BitVec 3 → BitVec 3 → ℤ := fun i j => sg x i.toNat j.toNat
  have g2 : ∀ i j, g j i = -g i j := fun i j => sg_swap x hx _ i.isLt _ j.isLt
  have g3 : ∀ i j, i ≠ 0#3 → j ≠ 0#3 → i ≠ j → g j (i ^^^ j) = g i j := fun i j hi hj hij => by
    have h := ((sg_rotate x hx _ i.isLt _ j.isLt).resolve_left
      fun h => hi (BitVec.eq_of_toNat_eq h)).resolve_left fun h => hj (BitVec.eq_of_toNat_eq h)
    have h' := h.resolve_left fun h => hij (BitVec.eq_of_toNat_eq h)
    rwa [← BitVec.toNat_xor] at h'
  have line : ∀ i j, i ≠ 0#3 → j ≠ 0#3 → i ≠ j → i ^^^ j ≠ 0#3 → j ≠ i ^^^ j → s i j = g i j →
      (s i j = g i j ∧ s j i = g j i) ∧ (s j (i ^^^ j) = g j (i ^^^ j) ∧
        s (i ^^^ j) j = g (i ^^^ j) j) ∧ (s (i ^^^ j) i = g (i ^^^ j) i ∧
          s i (i ^^^ j) = g i (i ^^^ j)) := by
    intro i j hi hj hij hl hjl h
    have a1 : s j (i ^^^ j) = g j (i ^^^ j) := by rw [h3 i j hi hj hij, g3 i j hi hj hij, h]
    have hx1 : j ^^^ (i ^^^ j) = i := by
      rw [BitVec.xor_comm i j, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have hli : i ^^^ j ≠ i := fun h0 => hj (by
      have h4 := congrArg (i ^^^ ·) h0
      simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h4)
    have a2 : s (i ^^^ j) i = g (i ^^^ j) i := by
      have h4 := h3 j (i ^^^ j) hj hl hjl
      have h5 := g3 j (i ^^^ j) hj hl hjl
      rw [hx1] at h4 h5
      rw [h4, h5, a1]
    exact ⟨⟨h, by rw [h2 i j hi hj hij, g2 i j, h]⟩,
      ⟨a1, by rw [h2 _ _ hj hl hjl, g2 j, a1]⟩, ⟨a2, by rw [h2 _ _ hl hi hli, g2 _ i, a2]⟩⟩
  have l₀ := line 1#3 2#3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (e₀.trans g₀.symm)
  have l₁ := line 1#3 4#3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (e₁.trans g₁.symm)
  have l₂ := line 1#3 6#3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (e₂.trans g₂.symm)
  have l₃ := line 2#3 4#3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (e₃.trans g₃.symm)
  have l₄ := line 2#3 7#3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (e₄.trans g₄.symm)
  have l₅ := line 3#3 7#3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (e₅.trans g₅.symm)
  have l₆ := line 3#3 6#3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (e₆.trans g₆.symm)
  have all : ∀ i j, i ≠ 0#3 → j ≠ 0#3 → i ≠ j → s i j = g i j := by
    have cases8 : ∀ i : BitVec 3, i ≠ 0#3 → i = 1#3 ∨ i = 2#3 ∨ i = 3#3 ∨ i = 4#3 ∨ i = 5#3 ∨
      i = 6#3 ∨ i = 7#3 := by decide
    intro i j hi hj hij
    rcases cases8 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cases8 j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | exact l₀.1.1 | exact l₀.1.2 | exact l₀.2.1.1 | exact l₀.2.1.2 | exact l₀.2.2.1
    | exact l₀.2.2.2 | exact l₁.1.1 | exact l₁.1.2 | exact l₁.2.1.1 | exact l₁.2.1.2
    | exact l₁.2.2.1 | exact l₁.2.2.2 | exact l₂.1.1 | exact l₂.1.2 | exact l₂.2.1.1
    | exact l₂.2.1.2 | exact l₂.2.2.1 | exact l₂.2.2.2 | exact l₃.1.1 | exact l₃.1.2
    | exact l₃.2.1.1 | exact l₃.2.1.2 | exact l₃.2.2.1 | exact l₃.2.2.2 | exact l₄.1.1
    | exact l₄.1.2 | exact l₄.2.1.1 | exact l₄.2.1.2 | exact l₄.2.2.1 | exact l₄.2.2.2
    | exact l₅.1.1 | exact l₅.1.2 | exact l₅.2.1.1 | exact l₅.2.1.2 | exact l₅.2.2.1
    | exact l₅.2.2.2 | exact l₆.1.1 | exact l₆.1.2 | exact l₆.2.1.1 | exact l₆.2.1.2
    | exact l₆.2.2.1 | exact l₆.2.2.2
  refine ⟨representative x, (representative_mem x hx).1, fun i => unitSign x i.toNat,
    (representative_mem x hx).2, fun i => ?_, fun i j hi hj hij => ?_⟩
  · dsimp only [unitSign]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [all i j hi hj hij]
    have h := sg_eq_representative x hx _ i.isLt _ j.isLt
    rwa [← BitVec.toNat_xor] at h

end SignPattern

end CayleyDickson
