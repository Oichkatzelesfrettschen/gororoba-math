/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoCompact

/-!
# Linear recurrence for the compact endpoint coefficients

Each pole contributes a geometric sum and a weighted geometric sum.
The update consumes the preceding coefficient and four sums.
-/

@[expose] public section
open Finset
namespace GororobaMath.Cataldo
noncomputable section

def geometricHistory (a : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, r^(k+1) * a (n-1-k)

def weightedHistory (a : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, ((k : ℝ)+2) * r^(k+1) * a (n-1-k)

theorem history_step (a : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    geometricHistory a r (n+1) = r * (a n + geometricHistory a r n) ∧
    weightedHistory a r (n+1) =
      r * (2*a n + geometricHistory a r n + weightedHistory a r n) := by
  constructor
  · unfold geometricHistory
    rw [sum_range_succ', mul_add, mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_add, pow_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [show n - (k+1) = n-1-k by omega, pow_succ]
    ring
  · unfold weightedHistory geometricHistory
    rw [sum_range_succ', add_assoc, mul_add, ← sum_add_distrib, mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_one, Nat.cast_zero, zero_add]
    rw [add_comm]
    congr 1
    · ring
    apply sum_congr rfl
    intro k _
    rw [show n - (k+1) = n-1-k by omega, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

theorem history_convolution (a : ℕ → ℝ) (A B D E r : ℝ) (n : ℕ) :
    (∑ k ∈ range n, poleCoefficient A B D E r (k+1) * a (n-1-k)) =
      A * geometricHistory a 1 n + B * weightedHistory a 1 n +
      D * geometricHistory a r n + E * weightedHistory a r n := by
  unfold geometricHistory weightedHistory
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [poleCoefficient, Nat.cast_add, Nat.cast_one, one_pow]
  ring

theorem history_solution {a : ℕ → ℝ} {A B D E r s : ℝ}
    (h : CompactRecurrence s (poleCoefficient A B D E r) a) (n : ℕ)
    (hd : (n : ℝ) + 2 * s ≠ 0) :
    a (n+1) = (A * geometricHistory a 1 (n+1) + B * weightedHistory a 1 (n+1) +
      D * geometricHistory a r (n+1) + E * weightedHistory a r (n+1)) /
      ((n+1) * ((n : ℝ) + 2 * s)) := by
  rw [← history_convolution]
  have e := h.2 (n+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at e
  exact (eq_div_iff (mul_ne_zero (by positivity) hd)).mpr ((mul_comm _ _).trans e)

structure PoleState where
  coeff : ℝ
  simple : ℝ
  double : ℝ
  remoteSimple : ℝ
  remoteDouble : ℝ

def poleNext (A B D E r s : ℝ) (n : ℕ) (x : PoleState) : PoleState :=
  let g := x.coeff + x.simple
  let h := 2*x.coeff + x.simple + x.double
  let i := r * (x.coeff + x.remoteSimple)
  let j := r * (2*x.coeff + x.remoteSimple + x.remoteDouble)
  ⟨(A*g + B*h + D*i + E*j) / ((n+1) * ((n : ℝ)+2 * s)), g, h, i, j⟩

def poleWalk (A B D E r s : ℝ) : ℕ → PoleState
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | n+1 =>
    poleNext A B D E r s n (poleWalk A B D E r s n)

theorem pole_walk_exact {a : ℕ → ℝ} {A B D E r s : ℝ}
    (h : CompactRecurrence s (poleCoefficient A B D E r) a)
    (hd : ∀ n : ℕ, (n : ℝ) + 2 * s ≠ 0) (n : ℕ) :
    poleWalk A B D E r s n =
      ⟨a n, geometricHistory a 1 n, weightedHistory a 1 n,
        geometricHistory a r n, weightedHistory a r n⟩ := by
  induction n with
  | zero => simp [poleWalk, h.1, geometricHistory, weightedHistory]
  | succ n ih =>
    rw [poleWalk, ih, history_solution h n (hd n),
      (history_step a 1 n).1, (history_step a 1 n).2,
      (history_step a r n).1, (history_step a r n).2]
    simp only [poleNext, one_mul]

theorem pole_walk_coeff (A B D E r : ℝ) {s : ℝ} (hs : s = -1 / 4 ∨ 2 < s) (n : ℕ) :
    (poleWalk A B D E r s n).coeff = compactCoeff s (poleCoefficient A B D E r) n := by
  have hd (k : ℕ) : (k : ℝ) + 2 * s ≠ 0 := by
    rcases hs with h|h
    · rcases k with _|k
      · norm_num [h]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [pole_walk_exact (compact_recurrence hs _) hd]

structure CompactPrefix where
  state : PoleState
  value : ℝ
  moment : ℝ

def prefixWalk (A B D E r s : ℝ) : ℕ → CompactPrefix
  | 0 => ⟨poleWalk A B D E r s 0, 1, 0⟩
  | n+1 =>
    let old := prefixWalk A B D E r s n
    let u := poleNext A B D E r s n old.state
    let term := u.coeff * (1/2 : ℝ)^(n+1)
    ⟨u, old.value + term, old.moment + (n+1)*term⟩

theorem prefix_walk_exact (A B D E r : ℝ) {s : ℝ} (hs : s = -1 / 4 ∨ 2 < s) (n : ℕ) :
    let a := compactCoeff s (poleCoefficient A B D E r)
    prefixWalk A B D E r s n =
      ⟨poleWalk A B D E r s n,
        ∑ k ∈ range (n+1), a k * (1/2 : ℝ)^k,
        ∑ k ∈ range (n+1), (k : ℝ) * (a k * (1/2 : ℝ)^k)⟩ := by
  intro a
  induction n with
  | zero =>
    simp [prefixWalk, a, (compact_recurrence hs _).1]
  | succ n ih =>
    rw [prefixWalk, ih, sum_range_succ _ (n+1), sum_range_succ _ (n+1)]
    have step : poleNext A B D E r s n (poleWalk A B D E r s n) =
        poleWalk A B D E r s (n+1) := by rw [poleWalk]
    simp only [step, pole_walk_coeff A B D E r hs, Nat.cast_add, Nat.cast_one, a]


theorem prefix_enclosure (A B D E r : ℝ) {s K : ℝ} (hs : s = -1 / 4 ∨ 2 < s)
    (hp : ∀ n : ℕ, |poleCoefficient A B D E r n| ≤ 32 * ((n : ℝ)+1))
    (hk : ∀ n < 24, |(poleWalk A B D E r s n).coeff| * (3/4 : ℝ)^n ≤ K) (n : ℕ) :
    let a := compactCoeff s (poleCoefficient A B D E r)
    let u := prefixWalk A B D E r s n
    |midpointValue a - u.value| ≤ K * (2/3 : ℝ)^(n+1) * 3 ∧
    |midpointMoment a - u.moment| ≤ K * (2/3 : ℝ)^(n+1) * (6 + ((n : ℝ)+1)*3) := by
  intro a u
  have lower : -1/4 ≤ s := by rcases hs with h|h <;> linarith
  simp_rw [pole_walk_coeff A B D E r hs] at hk
  have bound := compact_majorant lower hp (compact_recurrence hs _) hk
  have err := compact_remainder bound (n+1)
  rw [Nat.cast_add, Nat.cast_one] at err
  unfold u
  rw [prefix_walk_exact A B D E r hs]
  exact err

def PrefixBox (u : CompactPrefix) (K : ℝ) (n : ℕ) (v d : ℝ) : Prop :=
  |v - u.value| ≤ K * (2/3 : ℝ)^(n+1) * 3 ∧
  |d - u.moment| ≤ K * (2/3 : ℝ)^(n+1) * (6 + ((n : ℝ) + 1) * 3)

def StreamedTest (A₁ B₁ D₁ E₁ r₁ s₁ A₂ B₂ D₂ E₂ r₂ s₂ σ : ℝ) : Prop :=
  ∃ (K L : ℝ) (n : ℕ),
    (∀ k < 24, |(poleWalk A₁ B₁ D₁ E₁ r₁ s₁ k).coeff| * (3/4 : ℝ)^k ≤ K) ∧
    (∀ k < 24, |(poleWalk A₂ B₂ D₂ E₂ r₂ s₂ k).coeff| * (3/4 : ℝ)^k ≤ L) ∧
    let u := prefixWalk A₁ B₁ D₁ E₁ r₁ s₁ n
    let v := prefixWalk A₂ B₂ D₂ E₂ r₂ s₂ n
    ∀ a b c d : ℝ,
      PrefixBox u K n a b →
      PrefixBox v L n c d →
      0 < σ * (-(a * (s₂ * c + d) + (s₁ * a + b) * c))

def StreamedEndpointTest (C σ : ℝ) : Prop :=
  StreamedTest
    (-(9*C^2 - 64*C + 3872)/288) ((C^2 - 8*C + 384)/64)
    ((13*C + 164)/36) (397/144) (1/4) (-1/4)
    ((6*C + 43)/96) (5/16)
    ((78*C + 587)/288) (397/144) (-1/3) (tailIndex C) σ

theorem prefix_box_of_moment_box (A B D E r : ℝ) {s K : ℝ}
    (hs : s = -1 / 4 ∨ 2 < s) (n : ℕ) {v d : ℝ}
    (h : MomentBox (compactCoeff s (poleCoefficient A B D E r)) K (n + 1) v d) :
    PrefixBox (prefixWalk A B D E r s n) K n v d := by
  rw [MomentBox, Nat.cast_add, Nat.cast_one] at h
  rw [PrefixBox, prefix_walk_exact A B D E r hs n]
  exact h

theorem endpoint_test_of_streamed {C σ : ℝ} (h : StreamedEndpointTest C σ) :
    EndpointTest C σ := by
  obtain ⟨K, L, n, hK, hL, hsign⟩ := h
  have h1 : (-1 / 4 : ℝ) = -1 / 4 ∨ 2 < (-1 / 4 : ℝ) := Or.inl rfl
  have h2 : tailIndex C = -1 / 4 ∨ 2 < tailIndex C := Or.inr (tail_index_gt C)
  refine ⟨K, L, n + 1, ?_, ?_, ?_⟩
  · intro k hk
    have := hK k hk
    rwa [pole_walk_coeff _ _ _ _ _ h1] at this
  · intro k hk
    have := hL k hk
    rwa [pole_walk_coeff _ _ _ _ _ h2] at this
  · intro a b c d hab hcd
    exact hsign a b c d
      (prefix_box_of_moment_box _ _ _ _ _ h1 n hab)
      (prefix_box_of_moment_box _ _ _ _ _ h2 n hcd)

end
end GororobaMath.Cataldo
