/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCertificate

/-!
# Rational limits of signed row averages

A row whose child equals the current state multiplies the current value
by its sign. Moving those rows to the left leaves the denominator
\`card R - c\`, where \`c\` sums their signs. Every other child is a strict
subset, so recursion on the number of surviving forms evaluates the limit
of every state in \`ℚ\`. A row that reads zero on every form has sign one,
so \`c\` exceeds \`-card R\`.
-/

@[expose] public section

open Filter Topology

namespace CayleyDickson.Tower.Projection

variable {A R : Type*} [DecidableEq A] [Fintype R]

/-- Signed count of the rows that remove no form of \`s\`. -/
def selfSign (w : List (Edge A)) (row : R → A → Bool) (s : Finset A) : ℤ :=
  ∑ r, if nextState row s r = s then factor w row s r else 0

/-- The fuel bounds the recursion depth; \`limitValue\` supplies one more
than the number of forms. -/
def limitAux (w : List (Edge A)) (row : R → A → Bool) : ℕ → Finset A → ℚ
  | 0, _ => 0
  | f + 1, s =>
    if selfSign w row s = Fintype.card R then 1 else
      (∑ r, if nextState row s r = s then 0 else
        (factor w row s r : ℚ) * limitAux w row f (nextState row s r)) /
        ((Fintype.card R : ℚ) - selfSign w row s)

def limitValue (w : List (Edge A)) (row : R → A → Bool) (s : Finset A) : ℚ :=
  limitAux w row (s.card + 1) s

/-- A contraction with factor \`c / N\` and converging forcing converges to
the fixed point of the limiting equation. -/
theorem affine_limit {x d : ℕ → ℝ} {c N D : ℝ} (hN : 0 < N) (hc : |c| < N)
    (hx : ∀ n, x (n + 1) = (c * x n + d n) / N) (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto x atTop (𝓝 (D / (N - c))) := by
  set L := D / (N - c) with hLdef
  have hNc : 0 < N - c := by linarith [le_abs_self c]
  set b := |c| / N with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b < 1 := (div_lt_one hN).mpr hc
  have hL : c * L + D = N * L := by
    rw [hLdef]
    field_simp
    ring
  have key (n : ℕ) : |x (n + 1) - L| ≤ b * |x n - L| + |d n - D| / N := by
    have e : x (n + 1) - L = (c * (x n - L) + (d n - D)) / N := by
      rw [hx n]
      field_simp
      linarith [hL]
    rw [e, abs_div, abs_of_pos hN, hbdef, div_mul_eq_mul_div, ← add_div]
    gcongr
    exact (abs_add_le _ _).trans (by rw [abs_mul])
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * (1 - b) * N / 2 := by
    have : 0 < 1 - b := by linarith
    positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hd _ hδ
  have hz (j : ℕ) : |x (M + j) - L| - ε / 2 ≤ b ^ j * |x M - L| := by
    induction j with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ j ih =>
      have h1 := key (M + j)
      have h2 : |d (M + j) - D| / N ≤ ε * (1 - b) / 2 := by
        have h3 := hM (M + j) (Nat.le_add_right M j)
        rw [Real.dist_eq] at h3
        rw [div_le_iff₀ hN]
        linarith
      have h4 := mul_le_mul_of_nonneg_left ih hb0
      rw [← Nat.add_assoc, pow_succ]
      nlinarith
  have hq : Tendsto (fun j => b ^ j * |x M - L|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).mul_const |x M - L|
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hq.eventually_lt_const (half_pos hε))
  refine ⟨M + J, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = M + j := ⟨n - M, by omega⟩
  rw [Real.dist_eq]
  have := hJ j (by omega)
  linarith [hz j]

variable (w : List (Edge A)) (row : R → A → Bool)

omit [Fintype R] in
theorem factor_zero (s : Finset A) (r : R) (hr : ∀ a, row r a = false) :
    factor w row s r = 1 := by
  have h (v : List (Edge A)) : parity (flip (fun a => decide (a ∈ s)) (row r)) v = false := by
    induction v with
    | nil => rfl
    | cons e v ih =>
      obtain ⟨a, b, c⟩ := e
      simp only [parity, flip, hr, ih]
      split_ifs <;> rfl
  simp only [factor, h, Bool.false_eq_true, ↓reduceIte]

theorem selfSign_le (s : Finset A) : selfSign w row s ≤ Fintype.card R := by
  unfold selfSign
  calc
    _ ≤ ∑ _r : R, (1 : ℤ) := Finset.sum_le_sum fun r _ => by
      unfold factor
      split_ifs <;> norm_num
    _ = _ := by simp

theorem selfSign_gt (s : Finset A) (zero : ∃ r, ∀ a, row r a = false) :
    -(Fintype.card R : ℤ) < selfSign w row s := by
  obtain ⟨r0, h0⟩ := zero
  let g := fun r => if nextState row s r = s then factor w row s r else 0
  have hg (r : R) : 0 ≤ g r + 1 := by
    simp only [g]
    unfold factor
    split_ifs <;> norm_num
  have g0 : g r0 = 1 := by
    have hs : nextState row s r0 = s := by
      unfold nextState
      exact Finset.filter_true_of_mem fun a _ => by simp [h0]
    simp only [g, hs, ↓reduceIte, factor_zero w row s r0 h0]
  have h2 : (2 : ℤ) ≤ ∑ r, (g r + 1) := by
    calc
      (2 : ℤ) = g r0 + 1 := by rw [g0]; norm_num
      _ ≤ _ := Finset.single_le_sum (f := fun r => g r + 1) (fun r _ => hg r)
        (Finset.mem_univ r0)
  rw [Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  change 2 ≤ selfSign w row s + _ at h2
  omega

theorem selfSign_eq (s : Finset A) (h : selfSign w row s = Fintype.card R) (r : R) :
    nextState row s r = s ∧ factor w row s r = 1 := by
  have hle : ∀ r ∈ Finset.univ,
      (if nextState row s r = s then factor w row s r else 0) ≤ (fun _ : R => (1 : ℤ)) r := by
    intro r _
    unfold factor
    split_ifs <;> norm_num
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by
    unfold selfSign at h
    rw [h]
    simp) r (Finset.mem_univ r)
  by_cases hs : nextState row s r = s
  · simp only [hs, ↓reduceIte] at heq
    exact ⟨hs, heq⟩
  · simp only [hs, ↓reduceIte] at heq
    exact absurd heq (by norm_num)

theorem split_step (F : Finset A → ℝ) (s : Finset A) :
    averageStep w row F s = ((selfSign w row s : ℝ) * F s +
      ∑ r, if nextState row s r = s then 0 else
        (factor w row s r : ℝ) * F (nextState row s r)) / Fintype.card R := by
  unfold averageStep selfSign
  congr 1
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · rw [h]
    ring
  · ring

theorem limitAux_tendsto (zero : ∃ r, ∀ a, row r a = false) :
    ∀ (f : ℕ) (s : Finset A), s.card < f →
      Tendsto (fun n => ((averageStep w row)^[n] (fun _ => 1)) s) atTop
        (𝓝 (limitAux w row f s : ℝ)) := by
  have hN : (0 : ℝ) < Fintype.card R := by
    obtain ⟨r0, _⟩ := zero
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨r0⟩
  intro f
  induction f with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro s hs
    by_cases hc : selfSign w row s = Fintype.card R
    · have all := selfSign_eq w row s hc
      have const (n : ℕ) : ((averageStep w row)^[n] (fun _ => 1)) s = 1 := by
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', averageStep]
          have e (r : R) : (factor w row s r : ℝ) *
              ((averageStep w row)^[n] (fun _ => 1)) (nextState row s r) = 1 := by
            rw [(all r).1, (all r).2, ihn]
            norm_num
          rw [Finset.sum_congr rfl fun r _ => e r]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          exact div_self hN.ne'
      rw [limitAux]
      simp only [hc, ↓reduceIte, Rat.cast_one]
      exact tendsto_const_nhds.congr fun n => (const n).symm
    · have hlt : |(selfSign w row s : ℝ)| < Fintype.card R := by
        have h1 := selfSign_le w row s
        have h2 := selfSign_gt w row s zero
        have h3 : selfSign w row s < Fintype.card R := lt_of_le_of_ne h1 hc
        rw [abs_lt]
        constructor
        · exact_mod_cast h2
        · exact_mod_cast h3
      have child (r : R) (h : nextState row s r ≠ s) : (nextState row s r).card < f := by
        have hsub : nextState row s r ⊂ s :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, h⟩
        have := Finset.card_lt_card hsub
        omega
      have hd := tendsto_finsetSum (Finset.univ : Finset R) fun r _ =>
        (show Tendsto (fun n => if nextState row s r = s then (0 : ℝ) else
            (factor w row s r : ℝ) * ((averageStep w row)^[n] (fun _ => 1)) (nextState row s r))
            atTop (𝓝 (if nextState row s r = s then (0 : ℝ) else
              (factor w row s r : ℝ) * (limitAux w row f (nextState row s r) : ℝ))) by
          by_cases h : nextState row s r = s
          · simp only [h, ↓reduceIte]
            exact tendsto_const_nhds
          · simp only [h, ↓reduceIte]
            exact (ih _ (child r h)).const_mul _)
      have lim := affine_limit (x := fun n => ((averageStep w row)^[n] (fun _ => 1)) s)
        hN hlt (fun n => by
          show ((averageStep w row)^[n + 1] (fun _ => 1)) s = _
          rw [Function.iterate_succ_apply']
          exact split_step w row _ s) hd
      convert lim using 2
      rw [limitAux]
      simp only [hc, ↓reduceIte]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp

theorem limitValue_tendsto (zero : ∃ r, ∀ a, row r a = false) (s : Finset A) :
    Tendsto (fun n => ((averageStep w row)^[n] (fun _ => 1)) s) atTop
      (𝓝 (limitValue w row s : ℝ)) :=
  limitAux_tendsto w row zero _ s (Nat.lt_succ_self _)

end CayleyDickson.Tower.Projection
