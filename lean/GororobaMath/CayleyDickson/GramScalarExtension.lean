/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SignedXorGram

/-!
# Scalar extension of the signed Gram coefficients

The integer action extends `signedGram` to additive groups. In the trace
pairing, the two multiplication columns at multiplier `w` select the row
`d ^^^ w` and column `c ^^^ w` of the input in that order. Symmetry permits
their exchange. The full sum includes the scalar multiplier `w = 0` with
both signs positive, so subtracting `h c d` removes that term on symmetric
inputs. The zero scalar row and symmetry eliminate scalar output factors.

The entries follow `gram` in `rocq/quantum/SignedXorGram.v` and the upper
triangle convention of `phi_row` in gororoba-quantum's
`scripts/a5_twist_moments.py`. Each mixed coefficient in the expanded
quadratic polynomial is twice the corresponding ordinary symmetric entry.
The kernel proof uses rational linear functionals on the entry space.
-/

@[expose] public section

namespace CayleyDickson.Tower

open scoped nonZeroDivisors

variable {k : ℕ} {V : Type*} [AddCommGroup V]

/-- Signed Gram coefficients on ordinary symmetric entries with scalar row zero. -/
def gramCoefficients (h : BitVec k → BitVec k → V) (c d : BitVec k) : V :=
  (∑ w, (sign k c w * sign k d w) • h (d ^^^ w) (c ^^^ w)) - h c d

variable [Module ℚ V]

/-- A rational linear functional separates any nonzero entry. Only its finite
image on the matrix needs a common denominator. -/
theorem gramCoefficients_zero (hk : 4 ≤ 2 ^ k) (h : BitVec k → BitVec k → V)
    (hs : ∀ i j, h i j = h j i) (hz : ∀ j, h 0 j = 0)
    (hg : ∀ i j, i ≠ 0 → j ≠ 0 → gramCoefficients h i j = 0)
    (i j : BitVec k) : h i j = 0 := by
  by_contra hn
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (ℤ⁰)
    (fun p : BitVec k × BitVec k => f (h p.1 p.2))
  let F := (b : ℤ) • f
  have lift (x y : BitVec k) : ∃ z : ℤ, (z : ℚ) = F (h x y) := by
    obtain ⟨z, e⟩ := hb (x, y)
    exact ⟨z, by simpa [F] using e⟩
  choose g eg using lift
  have H : GramKernel g := by
    refine ⟨fun x y => ?_, fun y => ?_, ?_⟩
    · apply Int.cast_injective (α := ℚ)
      rw [eg, eg, hs]
    · apply Int.cast_injective (α := ℚ)
      rw [eg, hz, map_zero, Int.cast_zero]
    intro x y hx hy
    apply Int.cast_injective (α := ℚ)
    have e := congrArg F (hg x y hx hy)
    simpa only [signedGram, gramCoefficients, Int.cast_sub, Int.cast_sum,
      Int.cast_mul, Int.cast_zero, eg, map_sub, map_sum, map_zsmul, zsmul_eq_mul,
      map_zero] using e
  have e := eg i j
  rw [H.zero hk, Int.cast_zero] at e
  have nz : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero b.property
  exact (mul_ne_zero (Int.cast_ne_zero.mpr nz) hf) (by simpa [F, zsmul_eq_mul] using e.symm)

/-- Equality of all pure outputs determines both matrices over any rational
vector space, including real symmetric covariances. -/
theorem gramCoefficients_injective (hk : 4 ≤ 2 ^ k) (h g : BitVec k → BitVec k → V)
    (hs : ∀ i j, h i j = h j i) (gs : ∀ i j, g i j = g j i)
    (hz : ∀ j, h 0 j = 0) (gz : ∀ j, g 0 j = 0)
    (eq : ∀ i j, i ≠ 0 → j ≠ 0 → gramCoefficients h i j = gramCoefficients g i j) :
    h = g := by
  funext i j
  apply sub_eq_zero.mp
  refine gramCoefficients_zero hk (fun x y => h x y - g x y) ?_ ?_ ?_ i j
  · intro x y
    rw [hs, gs]
  · intro y
    rw [hz, gz, sub_self]
  intro x y hx hy
  simp only [gramCoefficients, smul_sub, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm]
  exact sub_eq_zero.mpr (eq x y hx hy)

end CayleyDickson.Tower
