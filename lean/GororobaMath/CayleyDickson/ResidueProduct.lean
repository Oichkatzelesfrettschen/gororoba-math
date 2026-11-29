/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.BaseChange
public import GororobaMath.CayleyDickson.DivisionLevels
public import GororobaMath.CayleyDickson.TowerModule

/-!
# Residues of products in the Cayley-Dickson tower

Convention: `Tower R k` is the `k`-fold Cayley-Dickson double of a commutative ring `R` whose
star is the identity, and `Tower.map φ k` applies a ring homomorphism `φ : R →+* S` to every
coordinate (`GororobaMath.CayleyDickson.BaseChange`). Read `R` as the valuation ring of a valued
field `K`, `S` as its residue field and `φ` as the residue map: an element of `Tower K k` with
valuation `a` is `t ^ a • x'` with `x'` over `R` and leading residue `map φ k x'`, and
`Tower.smul_mul_smul` writes the product of two such elements as `t ^ (a + b) • (x' * y')`.

## Main results

* `Tower.smul_mul_smul`: `(r • x) * (s • y) = (r * s) • (x * y)`.
* `Tower.map_mul_eq_zero_iff`: the residue of `x * y` vanishes exactly when the product of the
  residues does, so the valuation of a product exceeds the sum of the valuations exactly when the
  leading residues multiply to zero.
* `Tower.map_associator`: the residue of an associator is the associator of the residues.
* `Tower.map_mul_ne_zero_of_le_three`: at levels 0 to 3 over an ordered residue ring without zero
  divisors, two elements with nonzero residues have a product with nonzero residue, so the
  valuation is additive there.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [StarRing R] [TrivialStar R]
  [CommRing S] [StarRing S] [TrivialStar S]

/-- Scalars of the base ring pull out of a product. -/
theorem smul_mul_smul {k : ℕ} (r s : R) (x y : Tower R k) :
    (r • x) * (s • y) = (r * s) • (x * y) := by
  rw [smul_mul_assoc', mul_smul_comm', smul_smul]

/-- The residue of a product vanishes exactly when the product of the residues vanishes. -/
theorem map_mul_eq_zero_iff (φ : R →+* S) {k : ℕ} (x y : Tower R k) :
    map φ k (x * y) = 0 ↔ map φ k x * map φ k y = 0 := by
  rw [Tower.map_mul φ k]

/-- The residue of an associator is the associator of the residues. -/
theorem map_associator (φ : R →+* S) {k : ℕ} (x y z : Tower R k) :
    map φ k (associator x y z) = associator (map φ k x) (map φ k y) (map φ k z) := by
  simp only [associator, Tower.map_sub, Tower.map_mul]

/-- At levels 0 to 3 over an ordered residue ring without zero divisors, nonzero residues have a
product with nonzero residue. -/
theorem map_mul_ne_zero_of_le_three [PartialOrder S] [IsOrderedAddMonoid S] [NoZeroDivisors S]
    (hsq : ∀ s : S, 0 ≤ s * s) {k : ℕ} (hk : k ≤ 3) (φ : R →+* S) {x y : Tower R k}
    (hx : map φ k x ≠ 0) (hy : map φ k y ≠ 0) : map φ k (x * y) ≠ 0 := by
  rw [Tower.map_mul φ k]
  intro h
  rcases mul_eq_zero_of_le_three hsq hk h with h' | h'
  exacts [hx h', hy h']

end Tower

end CayleyDickson
