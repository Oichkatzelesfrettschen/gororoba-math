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

/-- A sufficient favorable-sector bound holds irrespective of the other six counts. -/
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

/-- Scores are signed toward the true label. Strict agreement either succeeds
or both scores are wrong. A tie on either coordinate defers. -/
theorem failure_partition (a v : Int) :
    (a ≤ 0 ∨ v ≤ 0) ↔ ((a < 0 ∧ v < 0) ∨
      (a = 0 ∨ v = 0 ∨ (a < 0 ∧ 0 < v) ∨ (v < 0 ∧ 0 < a))) := by
  omega

/-- Dot and oriented area decompose the measured displacement without division. -/
theorem projection_energy (x y u v : Int) :
    (x * u + y * v) ^ 2 + (x * v - y * u) ^ 2 =
      (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
  grind

/-- For a point on the endpoint line, the projection numerator recovers
the mixture fraction p/q after cross multiplication. -/
theorem affine_recovery (x y u v p q : Int) (hu : q * u = p * x) (hv : q * v = p * y) :
    q * (x * u + y * v) = p * (x ^ 2 + y ^ 2) ∧ q * (x * v - y * u) = 0 := by
  grind

/-- Off the endpoint line the oriented area controls disagreement between
the projection and each single-coordinate interpolation. -/
theorem projection_discrepancy (x y u v : Int) :
    x * (x * u + y * v) - u * (x ^ 2 + y ^ 2) = y * (x * v - y * u) ∧
    y * (x * u + y * v) - v * (x ^ 2 + y ^ 2) = -x * (x * v - y * u) := by
  grind

end KernelMap.GramDecision
