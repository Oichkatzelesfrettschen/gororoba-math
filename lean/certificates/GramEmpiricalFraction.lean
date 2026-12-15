/- SPDX-License-Identifier: Apache-2.0 -/
import GramContact

open GramLimit MeasureTheory SphereMoment Filter Topology
open scoped Finset
namespace CayleyDickson.Tower.Projection.AllOrders

/-- Open-set lower semicontinuity suffices even if the cutoff carries an atom. -/
theorem empirical_fraction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (lawV : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      189464581932715 / 10^23 < (#{i | 4 <
        (gram_isHermitian (unitOperand n (v n x))).eigenvalues i} : ℝ) / 2 ^ n := by
  filter_upwards [empirical_limit v lawV] with x hx
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx
    (isOpen_Ioi (a := (4 : ℝ)))
  have lt : ENNReal.ofReal (189464581932715 / 10^23) < law (Set.Ioi 4) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr decimal22 |>.trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _))
  filter_upwards [eventually_lt_of_lt_liminf (lt.trans_le h)] with n hn
  let a := unitOperand n (v n x)
  change ENNReal.ofReal _ < gramMeasure a (Set.Ioi 4) at hn
  have ht := ENNReal.toReal_strict_mono (measure_ne_top _ _) hn
  rw [ENNReal.toReal_ofReal (by positivity), ← Measure.real,
    ← integral_indicator_one measurableSet_Ioi, gramMeasure_integral] at ht
  simpa [Set.indicator, Finset.sum_boole, a] using ht

#print axioms empirical_fraction
end CayleyDickson.Tower.Projection.AllOrders
