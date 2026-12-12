/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Error bound for signed binary transfers

Each row has equal probability. A state records forms whose low bits still vanish.
Use their count as the potential. Each surviving nonzero form vanishes on half
the next rows. Signs may cancel when rows have the same successor.
-/

@[expose] public section

namespace GramLimit

open Filter Topology

variable {S R : Type*} [Fintype R] [Nonempty R]

/-- A local certificate consists of signed row equations and the average loss of
potential. The initial error is measured after processing the terminal character. -/
structure Transfer (S R : Type*) [Fintype R] where
  child : S → R → S
  sign : S → R → ℝ
  weight : S → ℝ
  bound : ∀ s r, |sign s r| ≤ 1
  halve : ∀ s, 2 * ∑ r, weight (child s r) ≤ Fintype.card R * weight s

namespace Transfer

variable (t : Transfer S R)

/-- One row of the recurrence, before collecting equal children. -/
noncomputable def step (f : S → ℝ) (s : S) : ℝ :=
  (∑ r, t.sign s r * f (t.child s r)) / Fintype.card R

theorem step_bound (f g : S → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ s, |f s - g s| ≤ a * t.weight s) (s : S) :
    |t.step f s - t.step g s| ≤ a * (1 / 2) * t.weight s := by
  have hc : 0 < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [step, step, ← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r, |t.sign s r * f (t.child s r) - t.sign s r * g (t.child s r)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, a * t.weight (t.child s r) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (t.bound s r)).trans (h _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (t.halve s) ha]

/-- A verified fixed point determines the limit even when some signed row
sums vanish. The condition at weight zero forces exact initialization there. -/
theorem converges (f g : S → ℝ) (fixed : t.step g = g)
    (init : ∀ s, |f s - g s| ≤ 2 * t.weight s) (s : S) :
    Tendsto (fun n : ℕ => (t.step^[n] f) s) atTop (𝓝 (g s)) := by
  have err (n : ℕ) (u : S) :
      |(t.step^[n] f) u - g u| ≤ 2 * (1 / 2 : ℝ) ^ n * t.weight u := by
    induction n generalizing u with
    | zero => simpa using init u
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
      have he := t.step_bound (t.step^[n] f) g (2 * (1 / 2) ^ n)
        (by positivity) ih u
      rwa [fixed] at he
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => 2 * (1 / 2 : ℝ) ^ n * t.weight s)
    (fun _ => dist_nonneg) (fun n => ?_) ?_
  · rw [Real.dist_eq]
    exact err n s
  · simpa using (ht.const_mul 2).mul_const (t.weight s)

/-- A table satisfying the local equations is unique once its terminal value
is fixed, provided the initial error bound holds for both candidates. -/
theorem unique (f g h : S → ℝ) (hg : t.step g = g) (hh : t.step h = h)
    (ig : ∀ s, |f s - g s| ≤ 2 * t.weight s)
    (ih : ∀ s, |f s - h s| ≤ 2 * t.weight s) : g = h := by
  funext s
  exact tendsto_nhds_unique (t.converges f g hg ig s) (t.converges f h hh ih s)

variable {A : Type*}

omit [Nonempty R] in
/-- A change of row toggling the selected bit pairs the two halves. -/
theorem half_rows (keep : R → Bool) (toggle : Equiv.Perm R)
    (flip : ∀ r, keep (toggle r) = !(keep r)) :
    2 * (∑ r, if keep r then (1 : ℝ) else 0) = Fintype.card R := by
  let f := fun r => if keep r then (1 : ℝ) else 0
  have pair (r : R) : f r + f (toggle r) = 1 := by
    simp only [f, flip]
    cases keep r <;> norm_num
  change 2 * ∑ r, f r = _
  rw [two_mul]
  calc
    _ = (∑ r, f r) + ∑ r, f (toggle r) := by rw [Equiv.sum_comp toggle f]
    _ = _ := by rw [← Finset.sum_add_distrib]; simp [pair]

/-- Forms need not be independent. Each nonzero form only needs a single
row permutation that complements its value. -/
noncomputable def ofForms (keep : A → R → Bool) (toggle : A → Equiv.Perm R)
    (flip : ∀ a r, keep a (toggle a r) = !(keep a r))
    (sign : Finset A → R → ℝ) (bound : ∀ s r, |sign s r| ≤ 1) :
    Transfer (Finset A) R where
  child s r := s.filter fun a => keep a r
  weight s := s.card
  sign := sign
  bound := bound
  halve s := by
    have eq (r : R) : ((s.filter fun a => keep a r).card : ℝ) =
        ∑ a ∈ s, if keep a r then (1 : ℝ) else 0 := by simp
    simp only [eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [half_rows _ (toggle _) (flip _), Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (mul_comm _ _)

end Transfer

end GramLimit
