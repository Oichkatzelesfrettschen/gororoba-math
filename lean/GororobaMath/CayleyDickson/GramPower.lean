/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramDescent
public import GororobaMath.CayleyDickson.GramEmpirical

/-! # Higher trace powers at quartic equality

Two finite spectra agreeing on all clipped sums agree on every test
vanishing at zero. Interpolate on the union of their positive supports.
-/

@[expose] public section
open Finset CayleyDickson CayleyDickson.Tower
namespace GramClip

private theorem interpolate_tests (P : (ℝ → ℝ) → Prop) (hz : P (fun _ => 0))
    (step : ∀ g, P g → ∀ a b c : ℝ, 0 ≤ b → b < a →
      P (fun x => g x + c * (min x a - min x b)))
    (f : ℝ → ℝ) (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ g, P g ∧ g 0 = 0 ∧ ∀ x ∈ s, g x = f x := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨_, hz, rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, hg, h0, he⟩ := ih (fun x hx => hs x (mem_insert_of_mem hx))
    have hp := hs a (mem_insert_self _ _)
    have hn : (insert (0:ℝ) s).Nonempty := ⟨0, mem_insert_self _ _⟩
    let b := (insert (0:ℝ) s).max' hn
    have hb : 0 ≤ b := le_max' _ _ (mem_insert_self _ _)
    have hba : b < a := by
      rcases mem_insert.mp (max'_mem _ hn) with h|h
      · exact h.trans_lt hp
      · exact ha _ h
    refine ⟨_, step _ hg a b ((f a - g a)/(a-b)) hb hba, ?_, ?_⟩
    · simp [h0, min_eq_left hp.le, min_eq_left hb]
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [min_self, min_eq_right hba.le, div_mul_cancel₀ _ (sub_ne_zero.mpr hba.ne')]
      ring
    · have hxb : x ≤ b := le_max' _ _ (mem_insert_of_mem hx)
      rw [min_eq_left (ha x hx).le, min_eq_left hxb, he x hx]
      ring

theorem extremal_tests (n : ℕ) (a : Tower ℝ (n + 3)) (hu : dot _ a a = 1)
    (he : 12 * (gram a * gram a).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f ((gram_isHermitian a).eigenvalues i) =
      8 * f 1 + 4 * ∑ j ∈ range n, f (2^(j+1)) := by
  let ev := (gram_isHermitian a).eigenvalues
  let p := fun j : ℕ => (2:ℝ)^(j+1)
  let P := fun g : ℝ → ℝ => ∑ i, g (ev i) = 8 * g 1 + 4 * ∑ j ∈ range n, g (p j)
  have hp : (gram a).PosSemidef := by
    unfold gram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have clip (t : ℝ) (ht : 0 ≤ t) : P (fun x => min x t) := by
    rcases ht.eq_or_lt with rfl|ht
    · have h (i) : min (ev i) 0 = 0 := min_eq_right (hp.eigenvalues_nonneg i)
      have hh (j) : min (p j) 0 = 0 := min_eq_right (by unfold p; positivity)
      simp [P, h, hh]
    exact (quartic n a hu).2.mp he t ht
  have step : ∀ g, P g → ∀ a b c : ℝ, 0 ≤ b → b < a →
      P (fun x => g x + c * (min x a - min x b)) := by
    intro g hg r b c hb hr
    have h1 := clip r (hb.trans hr.le)
    have h2 := clip b hb
    unfold P at *
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    rw [hg, h1, h2]
    ring
  let s := insert 1 (univ.image ev ∪ (range n).image p)
  obtain ⟨g, hg, h0, hs⟩ := interpolate_tests P (by simp [P]) step f
    (s.filter (0 < ·)) (fun _ h => (mem_filter.mp h).2)
  have h (x) (hx : x ∈ s) (hn : 0 ≤ x) : g x = f x := by
    rcases hn.eq_or_lt with rfl|h'
    · exact h0.trans hf.symm
    exact hs _ (mem_filter.mpr ⟨hx, h'⟩)
  have hv (i) : g (ev i) = f (ev i) :=
    h _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
      (hp.eigenvalues_nonneg i)
  have hj : ∑ j ∈ range n, g (p j) = ∑ j ∈ range n, f (p j) :=
    sum_congr rfl fun j h' => h _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h')))
      (by unfold p; positivity)
  unfold P at hg
  simp only [hv, hj, h 1 (mem_insert_self _ _) (by norm_num)] at hg
  exact hg

theorem a5_power (a : Tower ℝ 5) (hu : dot _ a a = 1)
    (he : (gram a * gram a).trace = 88) (k : ℕ) (hk : k ≠ 0) :
    (gram a ^ k).trace = 4 * (2 + 2^k + 4^k : ℝ) := by
  have h := extremal_tests 2 a hu (by rw [he]; norm_num) (fun x => x^k) (zero_pow hk)
  have ht := gramMeasure_power a k
  rw [gramMeasure_integral, h] at ht
  norm_num [sum_range_succ] at ht
  linarith

end GramClip
