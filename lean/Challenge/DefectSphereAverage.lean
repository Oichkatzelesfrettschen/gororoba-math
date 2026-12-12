/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.SphereMoments
public import GororobaMath.CayleyDickson.EuclideanTower
public import GororobaMath.CayleyDickson.AlignedPairTotal
public import GororobaMath.CayleyDickson.GramQuarticCoordinates
public import GororobaMath.CayleyDickson.TwoTermGramMoment

/-!
# Challenge: the mean squared alternativity defect over the unit sphere

This file restates, with `sorry` as each proof, the headline theorems that
`GororobaMath.CayleyDickson.DefectSphereAverage` proves and that the "Lean library" table of
`README.md` names.
`lake comparator --config` with the JSON file beside this one checks that each named theorem of the
solution module has the statement written here and depends only on `propext`,
`Classical.choice` and `Quot.sound`. No library module imports this file, and the admission
gate does not build it.

The average over the unit sphere is the integral against `SphereMoment.sphereMeasure` divided by
its total mass; the pair average divides by the square of that mass.
-/

@[expose] public section

open MeasureTheory Metric Set

namespace CayleyDickson.Tower

/-- The quartic moment of the left-multiplication Gram matrix over the unit sphere at every level:
`d (d + 2) ∫ trace (M_a ^ 2) = σ (d ^ 3 + 2 d ^ 2 + 4 T)` with `d = 2 ^ k`, `T` the aligned-pair
total and `σ` the total mass. -/
theorem integral_sphere_trace_gram_mul_gram (k : ℕ) :
    (2 : ℝ) ^ k * (2 ^ k + 2) *
        ∫ a : sphere (0 : EuclideanSpace ℝ (BitVec k)) 1,
          (gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec k))) *
            gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec k)))).trace
          ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec k)) =
      (SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec k))).real univ *
        (((2 : ℝ) ^ k) ^ 3 + 2 * (2 ^ k) ^ 2 + 4 * (alignedPairTotal k : ℝ)) := by
  sorry

/-- The mean of `|a (a b) - (a a) b| ^ 2` over independent uniform unit vectors `a` and `b` of the
real tower at level `k + 1` is `(d - 2) (d - 4) (d - 8) / (d ^ 2 (d + 2))` with `d = 2 ^ (k + 1)`;
it is `0` at `d = 2, 4, 8` and `7 / 24` at `d = 16`. -/
theorem integral_sphere_alternativityDefect (k : ℕ) :
    (∫ a : sphere (0 : EuclideanSpace ℝ (BitVec (k + 1))) 1,
        ∫ b : sphere (0 : EuclideanSpace ℝ (BitVec (k + 1))) 1,
          dot (k + 1)
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1)))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1))))
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1)))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1))))
          ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1)))
        ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1)))) /
      (SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1)))).real univ ^ 2 =
    ((2 : ℝ) ^ (k + 1) - 2) * (2 ^ (k + 1) - 4) * (2 ^ (k + 1) - 8) /
      ((2 ^ (k + 1)) ^ 2 * (2 ^ (k + 1) + 2)) := by
  sorry

/-- At level zero the tower is the reals, whose product is associative, so the double integral of
the squared defect is `0`, and with it the mean. -/
theorem integral_sphere_alternativityDefect_zero :
    ∫ a : sphere (0 : EuclideanSpace ℝ (BitVec 0)) 1,
        ∫ b : sphere (0 : EuclideanSpace ℝ (BitVec 0)) 1,
          dot 0
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec 0))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec 0)))
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec 0))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec 0)))
          ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec 0))
        ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec 0)) = 0 := by
  sorry

end CayleyDickson.Tower
