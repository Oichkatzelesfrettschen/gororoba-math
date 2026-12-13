/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Std

/-!
# Selector decisions from eight parity sectors

The signs in order are data times selector 2, data times selector 3 and
data times reference (masks 5, 9 and 3). The first two multiply to selector
parity. A minus sign sets the corresponding bit of a three-bit index,
most significant first. Signed sums use integers throughout. The original
00 threshold needs more information than these signs supply.
-/

@[expose] public section

namespace KernelMap.GramDecision

/-- Eight bin populations in binary order, with mask 3 varying fastest. -/
structure Bins where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int

namespace Bins

variable (z : Bins)

/-- Equal selectors. -/
def equal : Int := z.a + z.b + z.g + z.h

/-- Opposite selectors. -/
def opposite : Int := z.c + z.d + z.e + z.f

/-- First coordinate of gororoba-quantum gram_contrast.parity. -/
def common : Int := z.a + z.b - z.g - z.h

/-- Second coordinate of gororoba-quantum gram_contrast.parity. -/
def differential : Int := z.c + z.d - z.e - z.f

def mask5 : Int := z.a + z.b + z.c + z.d - z.e - z.f - z.g - z.h

def mask9 : Int := z.a + z.b - z.c - z.d + z.e + z.f - z.g - z.h

def selector : Int := z.equal - z.opposite

def joint : Int := z.a - z.b - z.c + z.d - z.e + z.f + z.g - z.h

/-- Selector agreement score in gororoba-quantum gram_decoder.decode. -/
def agreement : Int := z.equal - 3 * z.opposite

/-- Conditional vote score in gororoba-quantum gram_decoder.decode. -/
def vote : Int := z.b + z.h - z.d - z.f

theorem split :
    z.mask5 = z.common + z.differential ∧ z.mask9 = z.common - z.differential := by
  unfold mask5 mask9 common differential
  omega

theorem product :
    z.mask5 * z.mask9 = z.common ^ 2 - z.differential ^ 2 := by
  rw [z.split.1, z.split.2]
  grind

theorem scores :
    z.agreement = 2 * z.selector - (z.equal + z.opposite) ∧
    2 * z.vote = z.selector - z.joint := by
  unfold agreement vote selector joint equal opposite
  omega

/-- The vote and the selector contrast on abstentions recover selector parity.
Agreement also subtracts twice the opposite-selector population. -/
theorem abstention_correction :
    z.agreement = z.vote + (z.a + z.g - z.c - z.e) - 2 * z.opposite := by
  unfold agreement vote equal opposite
  omega

/-- A strict aligned decision requires both inequalities, including the 3:1 margin. -/
theorem aligned_iff :
    (0 < z.agreement ∧ 0 < z.vote) ↔
    (3 * z.opposite < z.equal ∧ z.d + z.f < z.b + z.h) := by
  unfold agreement vote
  omega

/-- Nonnegative complementary totals suffice for the worst-case margin. -/
theorem favorable_margin (p : 0 ≤ z.a + z.g) (q : 0 ≤ z.c + z.e)
    (r : 0 ≤ z.d + z.f)
    (h : 3 * (z.equal + z.opposite) < 4 * (z.b + z.h)) :
    0 < z.agreement ∧ 0 < z.vote := by
  rw [z.aligned_iff]
  unfold equal opposite at *
  omega

/-- Three quarters is tight. Six favorable words among eight can tie agreement. -/
theorem boundary :
    let t : Bins := ⟨0, 6, 2, 0, 0, 0, 0, 0⟩
    t.agreement = 0 ∧ 0 < t.vote := by decide

/-- Larger raw common magnitude can coexist with a smaller conditional magnitude. -/
theorem conditional_reversal :
    let t : Bins := ⟨5, 0, 1, 0, 0, 0, 3, 0⟩
    t.differential < t.common ∧ 0 < t.differential ∧
    t.common * t.opposite < t.differential * t.equal := by decide

/-- The opposite-label joint decision only needs a strict majority of the
opposite-selector, unequal-data sector. -/
theorem opposite_margin (p : 0 ≤ z.a + z.g) (q : 0 ≤ z.c + z.e)
    (r : 0 ≤ z.b + z.h) (h : z.equal + z.opposite < 2 * (z.d + z.f)) :
    z.agreement < 0 ∧ z.vote < 0 := by
  unfold agreement vote equal opposite at *
  omega

/-- At half the vote can tie. -/
theorem opposite_boundary :
    let t : Bins := ⟨0, 2, 0, 2, 0, 0, 0, 0⟩
    t.agreement < 0 ∧ t.vote = 0 := by decide

end Bins

/-- Negative sign indicator for gororoba-quantum gram_decoder.WALSH. -/
def oddMask (w : Fin 16) (m : Nat) : Nat :=
  let n := w.val &&& m
  (n % 2 + n / 2 % 2 + n / 4 % 2 + n / 8 % 2) % 2

/-- Index in gororoba-quantum gram_contrast.sectors. -/
def sector (w : Fin 16) : Fin 8 :=
  ⟨4 * oddMask w 5 + 2 * oddMask w 9 + oddMask w 3, by simp only [oddMask]; omega⟩

def walsh (w : Fin 16) (m : Nat) : Int := 1 - 2 * (oddMask w m : Int)

def single (w : Fin 16) : Bins :=
  let atBin := fun i : Nat => if (sector w).val = i then (1 : Int) else 0
  ⟨atBin 0, atBin 1, atBin 2, atBin 3, atBin 4, atBin 5, atBin 6, atBin 7⟩

/-- Each of 16 words contributes four signed coefficients (64 equalities).
Lean 4.35.0 measures 271 ms for this declaration in one local run with
`#time` and `-DElab.async=false`. -/
theorem word_basis : ∀ w : Fin 16,
    (single w).mask5 = walsh w 5 ∧ (single w).mask9 = walsh w 9 ∧
    (single w).selector = walsh w 12 ∧ (single w).joint = walsh w 15 := by
  decide +kernel

/-- Single-word contribution to gororoba-quantum gram_decoder.decode score zero. -/
def original (w : Fin 16) : Int := if w.val < 4 then 5 else -3

/-- Complementing all bits preserves the sector and can change the original decision. -/
theorem original_collision : sector 0 = sector 15 ∧ original 0 ≠ original 15 := by
  decide

theorem exact_halves (z : Bins) :
    (z.mask5 + z.mask9) / 2 = z.common ∧ (z.mask5 - z.mask9) / 2 = z.differential ∧
    (z.selector - z.joint) / 2 = z.vote := by
  have h := z.split
  have k := z.scores
  omega

/-- The shared strict sign in gororoba-quantum gram_contrast.consensus defers ties and splits. -/
def consensus (a v : Int) : Int :=
  if 0 < a ∧ 0 < v then 1 else if a < 0 ∧ v < 0 then -1 else 0

/-- Multiplication by the label orients the decision toward correctness. -/
theorem signed_consensus (a v s : Int) (hs : s = 1 ∨ s = -1) :
    consensus a v * s = consensus (a * s) (v * s) := by
  rcases hs with rfl | rfl <;> simp only [consensus, Int.mul_one, Int.mul_neg] <;>
    grind

/-- The union of failures splits into wrong accepted labels and deferrals. -/
theorem selective_failure (a v : Int) :
    (a ≤ 0 ∨ v ≤ 0) ↔ (consensus a v = -1 ∨ consensus a v = 0) := by
  unfold consensus
  grind

/-- A tie or a split defers. Two strictly negative oriented scores misclassify. -/
theorem failure_partition (a v : Int) :
    (a ≤ 0 ∨ v ≤ 0) ↔ ((a < 0 ∧ v < 0) ∨
      (a = 0 ∨ v = 0 ∨ (a < 0 ∧ 0 < v) ∨ (v < 0 ∧ 0 < a))) := by
  omega

/-- Dot and oriented area decompose the measured displacement without division. -/
theorem projection_energy (x y u v : Int) :
    (x * u + y * v) ^ 2 + (x * v - y * u) ^ 2 =
      (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
  grind

/-- For a point on the endpoint line, cross multiplication gives a polynomial identity. -/
theorem affine_recovery (x y u v p q : Int) (hu : q * u = p * x) (hv : q * v = p * y) :
    q * (x * u + y * v) = p * (x ^ 2 + y ^ 2) ∧ q * (x * v - y * u) = 0 := by
  grind

/-- Oriented endpoints give a positive span. On the line with a nonzero
denominator, the projection has zero residual and a unique numerator. -/
theorem oriented_recovery (x y u v p q : Int) (hx : 0 < x) (hy : y < 0)
    (hq : q ≠ 0) (hu : q * u = p * x) (hv : q * v = p * y) :
    0 < x ^ 2 + y ^ 2 ∧ x * v - y * u = 0 ∧
    ∀ k : Int, q * (x * u + y * v) = k * (x ^ 2 + y ^ 2) ↔ k = p := by
  have hs : 0 < x ^ 2 + y ^ 2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.add_pos (Int.mul_pos hx hx) (Int.mul_pos_of_neg_of_neg hy hy)
  obtain ⟨h, ha⟩ := affine_recovery x y u v p q hu hv
  refine ⟨hs, (Int.mul_eq_zero.mp ha).resolve_left hq, ?_⟩
  intro k
  rw [h]
  constructor
  · intro eq
    exact (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hs) eq).symm
  · rintro rfl
    rfl

/-- The oriented area enters the exact difference between
the projection and each single-coordinate interpolation. -/
theorem projection_discrepancy (x y u v : Int) :
    x * (x * u + y * v) - u * (x ^ 2 + y ^ 2) = y * (x * v - y * u) ∧
    y * (x * u + y * v) - v * (x ^ 2 + y ^ 2) = -x * (x * v - y * u) := by
  grind

end KernelMap.GramDecision
