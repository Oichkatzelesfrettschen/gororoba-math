/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramAllOrders
public import GororobaMath.CayleyDickson.GramTail
public import GororobaMath.CayleyDickson.GramSecond
public import GororobaMath.CayleyDickson.GramThird
public import GororobaMath.CayleyDickson.GramFourthMean
public import GororobaMath.CayleyDickson.GramFifthMean
public import GororobaMath.CayleyDickson.GramSixthMean

/-!
# The rational upper enclosure of the limiting Gram mass beyond four

`AllOrders.represents` gives the limiting law `limitingLaw` every power moment as an integrable
function with integral `moments k`, and the limits of orders zero to six identify `moments k` with
1, 1, 2, 5, 2216/155, 87970/1953 and 63332348/413385. `GramLimit.gramUpper` then bounds the mass
beyond four by 5637793722697/195379853383612, about 0.0288556, which sharpens the decimal
`AllOrders.limiting_upper` (2886/100000) and uses no order above six.
-/

@[expose] public section

namespace CayleyDickson.Tower.Projection.AllOrders

open MeasureTheory Filter Topology GramLimit

theorem limiting_upper_exact :
    (limitingLaw : Measure ℝ).real (Set.Ioi 4) ≤ 5637793722697 / 195379853383612 := by
  have eq {k : ℕ} {a : ℝ} (h : Tendsto (target k) atTop (𝓝 a)) : moments k = a :=
    tendsto_nhds_unique (target_limit k).choose_spec h
  have small (k : ℕ) (hk : k ≤ 1) : moments k = 1 :=
    eq (tendsto_const_nhds.congr fun n => (target_small n k hk).symm)
  have r := represents
  exact gramUpper _ (fun k _ => r.finite k)
    ((r.moment 0).trans (small 0 (by decide))) ((r.moment 1).trans (small 1 le_rfl))
    ((r.moment 2).trans (eq second_limit)) ((r.moment 3).trans (eq Third.third_limit))
    ((r.moment 4).trans (eq Fourth.fourth_limit)) ((r.moment 5).trans (eq Fifth.fifth_limit))
    ((r.moment 6).trans (eq Sixth.sixth_limit))

end CayleyDickson.Tower.Projection.AllOrders
