/- SPDX-License-Identifier: Apache-2.0 -/
import GramFoldAll
import GororobaMath.CayleyDickson.GramFactorial
open MeasureTheory Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.AllOrders

/-! The same moment list feeds the strict-tail witness and both Hankel matrices. -/

theorem exact_moments :
    moments 0 = 1 ∧ moments 1 = 1 ∧ moments 2 = 2 ∧ moments 3 = 5 ∧
    moments 4 = 2216 / 155 ∧ moments 5 = 87970 / 1953 ∧
    moments 6 = 63332348 / 413385 ∧ moments 7 = 5019681961 / 9035415 := by
  have eq {k : ℕ} {a : ℝ} (h : Tendsto (target k) atTop (𝓝 a)) : moments k = a :=
    tendsto_nhds_unique (target_limit k).choose_spec h
  have small (k : ℕ) (hk : k ≤ 1) : moments k = 1 :=
    eq (tendsto_const_nhds.congr fun n => (target_small n k hk).symm)
  exact ⟨small 0 (by decide), small 1 le_rfl, eq second_limit, eq Third.third_limit,
    eq Fourth.fourth_limit, eq Fifth.fifth_limit, eq Sixth.sixth_limit,
    (eq Seventh.seventh_limit).trans Seventh.seventh_value⟩

end CayleyDickson.Tower.Projection.AllOrders
