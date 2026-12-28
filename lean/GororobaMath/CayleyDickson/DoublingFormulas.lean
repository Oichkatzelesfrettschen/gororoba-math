/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Alternative

/-!
# Four doubling formulas, each isomorphic to the Cayley-Dickson doubling

Convention: `Tower R (k + 1)` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower`
over a nonassociative ring `R` with a star, with `mk a b * mk c d = mk (a c - d* b) (d a + b c*)`
(`Tower.mk_mul_mk`). Row A5-799 of gororoba-quantum finds three more formulas that double the
quaternions to an algebra with a multiplicative norm:

    (ac - d b*, a* d + c b),   (ca - b d*, a d + c* b),   (ca - b* d, d a* + b c).

The third is the opposite product, `(c, d) (a, b)`; the second is the doubling product over the
opposite algebra of the lower level; the first is its opposite. Taken in the order listed, they
become the Cayley-Dickson product under `(a, b) ↦ (a, -b*)`, `(a, b) ↦ (a*, b*)` and `x ↦ x*`.
The first two maps are involutions that commute with the star (`Tower.starHalves_involutive`,
`Tower.negStar_involutive`, `Tower.star_starHalves`, `Tower.star_negStar`), as the star is;
`Tower.seqIso_one` of `GororobaMath.CayleyDickson.DoublingSequences` shows that all three fix `1`.
Applied at every level, they give
the isomorphisms with values `±e_k` on the basis units that A5-799 finds for every sequence of the
four formulas; the induction over a sequence, which needs a definition of the mixed tower, is not
stated here, nor is the census that only these four of 256 formulas give a multiplicative norm.

## Main results

* `Tower.star_mk_opposite`: `(ca - b* d, d a* + b c)` under `x ↦ x*`.
* `Tower.starHalves_mk_conjugate`: `(ca - b d*, a d + c* b)` under `(a, b) ↦ (a*, b*)`.
* `Tower.negStar_mk_twisted`: `(ac - d b*, a* d + c b)` under `(a, b) ↦ (a, -b*)`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

variable {R : Type*} [NonAssocRing R] [StarRing R] {k : ℕ}

/-- The opposite product `(ca - b* d, d a* + b c)` becomes the doubling product under the star. -/
theorem star_mk_opposite (a b c d : Tower R k) :
    star (mk (c * a - star b * d) (d * star a + b * c)) = star (mk a b) * star (mk c d) := by
  rw [← star_mul, mk_mul_mk, add_comm (b * c)]

/-- The product `(ca - b d*, a d + c* b)` becomes the doubling product under
`(a, b) ↦ (a*, b*)`. -/
theorem starHalves_mk_conjugate (a b c d : Tower R k) :
    mk (star (c * a - b * star d)) (star (a * d + star c * b)) =
      mk (star a) (star b) * mk (star c) (star d) := by
  rw [mk_mul_mk, star_sub, star_mul, star_mul, star_star, star_add, star_mul, star_mul, star_star]

/-- The product `(ac - d b*, a* d + c b)` becomes the doubling product under
`(a, b) ↦ (a, -b*)`. -/
theorem negStar_mk_twisted (a b c d : Tower R k) :
    mk (a * c - d * star b) (-star (star a * d + c * b)) =
      mk a (-star b) * mk c (-star d) := by
  rw [mk_mul_mk, star_add, star_mul, star_mul, star_star, star_neg, star_star]
  congr 1
  · rw [neg_mul_neg]
  · rw [neg_mul, neg_add, neg_mul]

theorem starHalves_involutive (a b : Tower R k) :
    mk (star (star a)) (star (star b)) = mk a b := by
  rw [star_star, star_star]

theorem negStar_involutive (a b : Tower R k) : mk a (-star (-star b)) = mk a b := by
  rw [star_neg, star_star, neg_neg]

theorem star_starHalves (a b : Tower R k) :
    star (mk (star a) (star b)) = mk (star (star a)) (star (-b)) := by
  rw [star_mk, star_neg]

theorem star_negStar (a b : Tower R k) :
    star (mk a (-star b)) = mk (star a) (-star (-b)) := by
  rw [star_mk, star_neg, neg_neg]

end Tower

end CayleyDickson
