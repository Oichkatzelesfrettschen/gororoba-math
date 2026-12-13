/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSixthCore
public import GororobaMath.CayleyDickson.GramSixthPartition

/-!
# Sixth uniform Gram moment

The seven independent assignments give 128 choices per bit. The surviving
sphere factor tends to one. The strict tail then needs one more limit.
-/

@[expose] public section

open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.Sixth

set_option maxRecDepth 4096 in
theorem lost (w : Word) (hw : w.Perm (labels6 ++ labels6)) (r : Fin 128)
    (hr : verifies w (.reject r) = true) :
    Tendsto (term w) atTop (𝓝 0) := by
  unfold verifies at hr
  obtain ⟨hc, hs, ht⟩ := of_decide_eq_true hr
  have h : (w.map axes).Perm (labels6.map axes ++ labels6.map axes) := by
    rw [← List.map_append]
    exact hw.map axes
  have sep : ∀ a : BitVec 7, a ≠ 0 → ∃ i, dot i a = true := by decide
  obtain ⟨x,hx,hz⟩ := paired_limit dot linear changeRow _ _ _ h hc false
    (fun a ha => sep a (hs a ha))
  rw [hz ⟨r, ht⟩] at hx
  exact hx.congr fun n => (term_row _ n).symm

theorem short_limit (v : Fifth.Word) (h : Fifth.verified v = true) :
    Tendsto (Fifth.term v) atTop
      (𝓝 (((Fifth.units (Fifth.route v) * 2667 : ℤ) : ℝ) / scale)) := by
  obtain ⟨hp, hv⟩ := Bool.and_eq_true_iff.mp h
  have eq (x : ℤ) : ((x * 2667 : ℤ) : ℝ) / scale = (x : ℝ) / Fifth.scale := by
    push_cast
    norm_num [scale, Fifth.scale]
    ring
  rw [eq]
  exact Fifth.route_limit _ (of_decide_eq_true hp) _ hv

theorem permutes_term (f : Fin 7 → Fin 7) (h : permutes f = true) (w : Word) (n : ℕ) :
    term (w.map f) n = term w n := by
  unfold permutes at h
  obtain ⟨zero, inj⟩ := of_decide_eq_true h
  exact rename w f (fun _ _ => inj _ _) zero n

theorem route_limit (w : Word) (hw : w.Perm (labels6 ++ labels6)) (a : Route)
    (h : verifies w a = true) :
    Tendsto (term w) atTop (𝓝 ((units a : ℝ) / scale)) := by
  cases a with
  | reject r => simpa [units] using lost w hw r h
  | shorten k f v =>
    unfold verifies at h
    obtain ⟨hf, eq, hv⟩ := of_decide_eq_true h
    refine (short_limit v hv).congr fun n => ?_
    rw [← turn w hw k, eq, permutes_term f hf, contract, lower]
  | full rev k f i =>
    unfold verifies at h
    obtain ⟨hf, eq⟩ := of_decide_eq_true h
    refine (full_limit i).congr fun n => ?_
    have perm : (if rev then w.reverse else w).Perm (labels6 ++ labels6) := by
      split
      · exact (List.reverse_perm _).trans hw
      · exact hw
    rw [← permutes_term f hf, ← eq, turn _ perm]
    split
    · exact mirror w hw n
    · rfl

theorem each_limit (i : Fin 11) (j : Fin 9) (k : Fin 7) (l : Fin 5) (m : Fin 3) :
    Tendsto (term (pairing i j k l m)) atTop
      (𝓝 ((units (route (pairing i j k l m)) : ℝ) / scale)) := by
  obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp (coverage i j k l m)
  exact route_limit _ (of_decide_eq_true hp) _ hr

theorem sixth_limit : Tendsto (target 6) atTop (𝓝 (63332348 / 413385)) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_finsetSum Finset.univ fun l _ =>
          tendsto_finsetSum Finset.univ fun m _ => each_limit i j k l m
  simp only [← Finset.sum_div, ← Int.cast_sum, numerator] at h
  rw [show ((3989937924 : ℤ) : ℝ) / scale = 63332348 / 413385 by norm_num [scale]] at h
  let f := fun t : ℝ => 1 / ((1 + 2*t) * (1 + 4*t) * (1 + 6*t) * (1 + 8*t) * (1 + 10*t))
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have ht := hc.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
  rw [show f 0 = 1 by norm_num [f]] at ht
  have hh := ht.mul h
  rw [one_mul] at hh
  refine hh.congr fun n => ?_
  rw [← expansion, target, mean_contractions]
  simp only [Function.comp_apply, f, sphereDen, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_zero, mul_zero, add_zero, one_mul, Nat.cast_one, mul_one, one_div, inv_pow]
  rw [show (128:ℝ)^n = (2^n)^7 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
  field_simp
  ring

end CayleyDickson.Tower.Projection.Sixth

namespace CayleyDickson.Tower
open MeasureTheory SphereMoment
open scoped Finset

theorem uniform_sixth_limit :
    Tendsto (fun n => ∫ x, (gram (unitOperand n x) ^ 6).trace / 2 ^ n
      ∂uniformSphere (Ambient n)) atTop (𝓝 (63332348 / 413385)) :=
  Projection.Sixth.sixth_limit.congr fun n => (uniform_mean n 6).symm

theorem almost_sure_sixth_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, Tendsto (fun n => (gram (unitOperand n (u n x)) ^ 6).trace / 2 ^ n)
      atTop (𝓝 (63332348 / 413385)) := by
  filter_upwards [trace_concentration u law] with x hx
  simpa only [Pi.add_apply, sub_add_cancel, zero_add] using
    (hx 6).add Projection.Sixth.sixth_limit

theorem tail_of_one_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n)))
    (h7 : Tendsto (target 7) atTop (𝓝 (5019681961 / 9035415))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (#{i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n := by
  exact tail_of_two_limits u law Projection.Sixth.sixth_limit h7

end CayleyDickson.Tower
