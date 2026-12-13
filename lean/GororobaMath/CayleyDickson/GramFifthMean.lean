/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFifthCore

/-!
# Fifth uniform Gram moment

The six independent assignments give 64 choices per bit. The surviving
sphere factor tends to one. The strict tail then needs two more limits.
-/

@[expose] public section

open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.Fifth

theorem lost (w : Word) (hw : w.Perm (labels5 ++ labels5)) (r : Fin 64)
    (hr : verifies w (.reject r) = true) :
    Tendsto (term w) atTop (𝓝 0) := by
  unfold verifies at hr
  obtain ⟨hc, hs, ht⟩ := of_decide_eq_true hr
  have h : (w.map axes).Perm (labels5.map axes ++ labels5.map axes) := by
    rw [← List.map_append]
    exact hw.map axes
  have sep : ∀ a : BitVec 6, a ≠ 0 → ∃ i, dot i a = true := by decide
  obtain ⟨x,hx,hz⟩ := paired_limit dot linear changeRow _ _ _ h hc false
    (fun a ha => sep a (hs a ha))
  rw [hz ⟨r, ht⟩] at hx
  exact hx.congr fun n => (term_row _ n).symm

theorem short_limit (v : List (Fin 5))
    (h : v ∈ Fourth.trivialWords ∨ v ∈ Fourth.triangles ∨ v ∈ Fourth.cores) :
    Tendsto (Fourth.term v) atTop (𝓝 (((Fourth.units v : ℤ) * 63 : ℤ) / (scale : ℝ))) := by
  unfold Fourth.units
  split
  next a => simpa [scale] using Fourth.trivial_limit v a
  next a =>
    split
    next b =>
      have eq : ((((23 : ℕ) : ℤ) * 63 : ℤ) : ℝ) / scale = 23 / 155 := by norm_num [scale]
      rw [eq]
      exact Fourth.core_limit v b
    next b =>
      have ht := (h.resolve_left a).resolve_right b
      simpa using Fourth.triangle_limit v ht

theorem permutes_term (f : Fin 6 → Fin 6) (h : permutes f = true) (w : Word) (n : ℕ) :
    term (w.map f) n = term w n := by
  unfold permutes at h
  obtain ⟨zero, inj⟩ := of_decide_eq_true h
  exact rename w f (fun _ _ => inj _ _) zero n

theorem route_limit (w : Word) (hw : w.Perm (labels5 ++ labels5)) (a : Route)
    (h : verifies w a = true) :
    Tendsto (term w) atTop (𝓝 ((units a : ℝ) / scale)) := by
  cases a with
  | reject r => simpa [units] using lost w hw r h
  | shorten k f v =>
    unfold verifies at h
    obtain ⟨hf, eq, hv⟩ := of_decide_eq_true h
    refine (short_limit v hv).congr fun n => ?_
    rw [← turn w hw k, eq, permutes_term f hf, contract, lower]
  | full k f i =>
    unfold verifies at h
    obtain ⟨hf, eq⟩ := of_decide_eq_true h
    refine (full_limit i).congr fun n => ?_
    rw [← turn w hw k, eq, permutes_term f hf]

theorem each_limit (i : Fin 9) (j : Fin 7) (k : Fin 5) (l : Fin 3) :
    Tendsto (term (pairing i j k l)) atTop
      (𝓝 ((units (route (pairing i j k l)) : ℝ) / scale)) := by
  obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp (coverage i j k l)
  exact route_limit _ (of_decide_eq_true hp) _ hr

theorem fifth_limit : Tendsto (target 5) atTop (𝓝 (87970 / 1953)) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_finsetSum Finset.univ fun l _ => each_limit i j k l
  simp only [← Finset.sum_div, ← Int.cast_sum, numerator] at h
  rw [show ((439850 : ℤ) : ℝ) / scale = 87970 / 1953 by norm_num [scale]] at h
  let f := fun t : ℝ => 1 / ((1 + 2*t) * (1 + 4*t) * (1 + 6*t) * (1 + 8*t))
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
  rw [show (64:ℝ)^n = (2^n)^6 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
  field_simp
  ring

end CayleyDickson.Tower.Projection.Fifth

namespace CayleyDickson.Tower
open MeasureTheory SphereMoment
open scoped Finset

theorem uniform_fifth_limit :
    Tendsto (fun n => ∫ x, (gram (unitOperand n x) ^ 5).trace / 2 ^ n
      ∂uniformSphere (Ambient n)) atTop (𝓝 (87970 / 1953)) :=
  Projection.Fifth.fifth_limit.congr fun n => (uniform_mean n 5).symm

theorem fifth_cap_gap :
    Tendsto (fun n => 5520797 / 120125 - target 5 n) atTop (𝓝 (6926461 / 7567875)) := by
  convert Projection.Fifth.fifth_limit.const_sub (5520797 / 120125) using 2
  norm_num

theorem tail_of_two_limits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n)))
    (h6 : Tendsto (target 6) atTop (𝓝 (63332348 / 413385)))
    (h7 : Tendsto (target 7) atTop (𝓝 (5019681961 / 9035415))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (#{i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n := by
  exact tail_of_three_limits u law Projection.Fifth.fifth_limit h6 h7

end CayleyDickson.Tower
