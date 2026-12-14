/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramNormal
public import GororobaMath.CayleyDickson.GramRetained

/-! # Mean square of the low-diagonal remainder in the Gaussian compression -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory CayleyDickson CayleyDickson.Tower Finset
namespace GramLimit.High

variable {k h : ℕ}
abbrev Draw (k h : ℕ) := BitVec k → Bits (h + 1) → ℝ

theorem gaussian_entry (a : BitVec k) (u : Bits (h + 1)) :
    Integrable (fun g : Draw k h => g a u ^ 2) (arrayLaw k h) ∧
    ∫ g : Draw k h, g a u ^ 2 ∂arrayLaw k h = 1 := by
  have he : MeasurePreserving (fun g : Draw k h => g a u) (arrayLaw k h)
      (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Bits (h + 1) => gaussianReal 0 1) u).comp
      (measurePreserving_eval (fun _ : BitVec k => normals h) a)
  have hx : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have hs : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := hx.integrable_sq
  refine ⟨(he.integrable_comp hs.aestronglyMeasurable).mpr hs, ?_⟩
  have hm := integral_map he.measurable.aemeasurable
    (f := fun x : ℝ => x ^ 2) (by rw [he.map_eq]; exact hs.aestronglyMeasurable)
  rw [he.map_eq] at hm
  rw [← hm]
  have eq := variance_eq_sub hx
  rw [variance_id_gaussianReal] at eq
  change (1 : NNReal) = (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) -
    (∫ x : ℝ, x ∂gaussianReal 0 1) ^ 2 at eq
  simpa [integral_id_gaussianReal] using eq.symm

def diagonalEntry (g : Draw k h) (c : BitVec k) (x v : Bits (h + 1)) : ℂ :=
  (sign (k + (h + 1)) (idx 0#k (h + 1) (x + v)) (idx c (h + 1) v) : ℂ) *
    ((g 0#k (x + v) : ℂ) / scale (k + (h + 1)))

theorem diagonal_sq (g : Draw k h) (c : BitVec k) (x v : Bits (h + 1)) :
    ‖diagonalEntry g c x v‖ ^ 2 = g 0#k (x + v) ^ 2 / 2 ^ (k + (h + 1)) := by
  have s {n : ℕ} (p q : BitVec n) : ‖(sign n p q : ℂ)‖ = 1 := by
    unfold sign
    split <;> simp
  rw [diagonalEntry, norm_mul, s, one_mul, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  simp [scale, Real.sq_sqrt]

theorem diagonal_column (c : BitVec k) (v : Bits (h + 1)) :
    ∫ g : Draw k h, ∑ x, ‖diagonalEntry g c x v‖ ^ 2 ∂arrayLaw k h =
      1 / (2 : ℝ) ^ k := by
  simp_rw [diagonal_sq]
  rw [integral_finsetSum _ (fun x _ => (gaussian_entry 0#k (x + v)).1.div_const _)]
  simp_rw [integral_div, (gaussian_entry _ _).2]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have card : Fintype.card (Bits (h + 1)) = 2^(h + 1) := by simp [Bits, ZMod.card]
  rw [card, Nat.cast_pow, Nat.cast_ofNat, pow_add _ k (h + 1)]
  field_simp

/-- Frobenius energy on a set of retained low labels. Each low diagonal
block has one column for each high label. -/
def diagonalEnergy (s : Finset (BitVec k)) (g : Draw k h) : ℝ :=
  ∑ c ∈ s, ∑ v, ∑ x, ‖diagonalEntry g c x v‖ ^ 2

theorem diagonal_mean (s : Finset (BitVec k)) (h : ℕ) :
    Integrable (diagonalEnergy (h := h) s) (arrayLaw k h) ∧
    ∫ g : Draw k h, diagonalEnergy s g ∂arrayLaw k h =
      s.card * (2 : ℝ) ^ (h + 1) / 2 ^ k := by
  have col (c : BitVec k) (v : Bits (h + 1)) :
      Integrable (fun g : Draw k h => ∑ x, ‖diagonalEntry g c x v‖ ^ 2) (arrayLaw k h) := by
    simp_rw [diagonal_sq]
    exact integrable_finsetSum _ fun x _ => (gaussian_entry 0#k (x + v)).1.div_const _
  have block (c : BitVec k) :
      Integrable (fun g : Draw k h => ∑ v, ∑ x, ‖diagonalEntry g c x v‖ ^ 2) (arrayLaw k h) :=
    integrable_finsetSum _ fun v _ => col c v
  refine ⟨integrable_finsetSum s (fun c _ => block c), ?_⟩
  unfold diagonalEnergy
  rw [integral_finsetSum s (fun c _ => block c)]
  simp_rw [integral_finsetSum univ (fun v _ => col _ v), diagonal_column]
  have card : Fintype.card (Bits (h + 1)) = 2^(h + 1) := by simp [Bits, ZMod.card]
  simp only [sum_const, card_univ, card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem retained_gaussian (a : Tower ℝ (k + (h + 1))) (g : Draw k h)
    (hg : ∀ u, coeff a 0#k u = (g 0#k u : ℂ) / scale (k + (h + 1)))
    (f : BitVec k → Bits (h + 1) → ℂ) (c : BitVec k) (hc : c ≠ 0#k) (x : Bits (h + 1)) :
    retained a f c x = slice (coeff a) f c x + ∑ v, diagonalEntry g c x v * f c v := by
  rw [retained_eq a f c hc]
  simp_rw [hg, diagonalEntry]

/-- The squared Frobenius bound controls a count whenever its threshold
cost is paid by the diagonal energy. -/
theorem diagonal_budget (s : Finset (BitVec k)) (η : ℝ) (hη : 0 < η)
    (count : Draw k h → ℝ) (hc : Integrable count (arrayLaw k h))
    (cost : ∀ g, η ^ 2 * count g ≤ diagonalEnergy s g) :
    ∫ g, count g ∂arrayLaw k h ≤ s.card * (2 : ℝ) ^ (h + 1) / (2 ^ k * η ^ 2) := by
  have hi := integral_mono (hc.const_mul (η ^ 2)) (diagonal_mean s h).1 cost
  rw [integral_const_mul, (diagonal_mean s h).2, mul_comm] at hi
  rw [← div_div, le_div_iff₀ (sq_pos_of_pos hη)]
  exact hi

theorem diagonal_threshold {ι : Type*} [Fintype ι] (s : Finset (BitVec k))
    (η : ℝ) (hη : 0 < η) (σ : Draw k h → ι → ℝ)
    (hm : ∀ i, Measurable (fun g => σ g i))
    (hs : ∀ g, ∑ i, σ g i ^ 2 = diagonalEnergy s g) :
    ∫ g, (∑ i, if η < σ g i then (1 : ℝ) else 0) ∂arrayLaw k h ≤
      s.card * (2 : ℝ) ^ (h + 1) / (2 ^ k * η ^ 2) := by
  apply diagonal_budget s η hη
  · apply integrable_finsetSum
    intro i _
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const (hm i))
  · intro g
    rw [← hs, mul_sum]
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      rw [mul_one]
      exact pow_le_pow_left₀ hη.le hi.le _
    · rw [mul_zero]
      exact sq_nonneg _

end GramLimit.High
end
