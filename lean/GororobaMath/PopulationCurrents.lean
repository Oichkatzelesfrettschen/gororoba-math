/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Invisible population currents

A labeled transition subtracts its current from its tail and adds it to its head.
Parallel labels count separately. The kernel counts unrestricted signed changes.
-/

public section

namespace PopulationCurrents

open Matrix Module LinearMap

variable {V E : Type*} [Fintype V] [DecidableEq V]

def incidence (a b : E → V) : Matrix V E ℝ :=
  Matrix.of fun v e => (if v = b e then 1 else 0) - (if v = a e then 1 else 0)

theorem difference (a b : E → V) (x : V → ℝ) (e : E) :
    ((incidence a b)ᵀ *ᵥ x) e = x (b e) - x (a e) := by
  simp [incidence, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

variable [Fintype E] [DecidableEq E]

/-- Every label joins adjacent vertices and every adjacency has at least one label. -/
theorem dimensions (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : E → V) (edges : ∀ u v, G.Adj u v ↔
      ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u)) :
    (incidence a b).rank + Fintype.card G.ConnectedComponent = Fintype.card V ∧
    finrank ℝ (incidence a b).toLin'.ker + Fintype.card V =
      Fintype.card E + Fintype.card G.ConnectedComponent := by
  have eq : (incidence a b)ᵀ.toLin'.ker = (G.lapMatrix ℝ).toLin'.ker := by
    ext x
    rw [mem_ker, mem_ker, toLin'_apply', toLin'_apply', mulVecLin_apply, mulVecLin_apply,
      SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    constructor
    · intro h u v huv
      obtain ⟨e, he⟩ := (edges u v).mp huv
      have t := congrFun h e
      rw [difference, Pi.zero_apply, sub_eq_zero] at t
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact t.symm
      · exact t
    · intro h
      funext e
      rw [difference, Pi.zero_apply, sub_eq_zero]
      exact h _ _ ((edges _ _).mpr ⟨e, Or.inr ⟨rfl, rfl⟩⟩)
  have hv := (incidence a b)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have he := (incidence a b).mulVecLin.finrank_range_add_finrank_ker
  rw [toLin'_apply', toLin'_apply'] at eq
  rw [eq, ← G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix, finrank_range_mulVecLin,
    finrank_pi] at hv
  rw [finrank_range_mulVecLin, finrank_pi] at he
  rw [rank_transpose] at hv
  rw [toLin'_apply']
  exact ⟨hv, by omega⟩

/-- Node observations hide any added boundary current in a chain complex. -/
theorem boundary_invisible {R X Y Z : Type*} [Semiring R]
    [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
    [Module R X] [Module R Y] [Module R Z]
    (d : Y →ₗ[R] Z) (c : X →ₗ[R] Y) (chain : d.comp c = 0)
    (j : Y) (z : X) : d (j + c z) = d j := by
  have h : d (c z) = 0 := LinearMap.congr_fun chain z
  rw [map_add, h, add_zero]

/-- On a one-dimensional grid the increments leave a single boundary value free. -/
def changes {A : Type*} [Sub A] (j : ℕ → A) (i : ℕ) := j (i + 1) - j i

theorem boundary_recovery {A : Type*} [AddGroup A] :
    ∀ j k : ℕ → A, (changes j, j 0) = (changes k, k 0) → j = k := by
  intro j k h
  funext n
  induction n with
  | zero => exact congrArg Prod.snd h
  | succ n ih =>
    have t : changes j n = changes k n := congrFun (congrArg Prod.fst h) n
    unfold changes at t
    rw [ih] at t
    simpa using congrArg (fun u => u + k n) t

theorem missing_boundary {A : Type*} [AddGroup A] [Nontrivial A] :
    ¬ (∀ j k : ℕ → A, changes j = changes k → j = k) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  have e := h (fun _ => x) (fun _ => y) (by funext i; simp [changes])
  exact hxy (congrFun e 0)

omit [DecidableEq E] in
/-- A scalar potential difference pairs to zero with every invisible current. -/
theorem orthogonal (a b : E → V) (x : V → ℝ) (j : E → ℝ)
    (h : incidence a b *ᵥ j = 0) :
    dotProduct ((incidence a b)ᵀ *ᵥ x) j = 0 := by
  rw [mulVec_transpose, ← dotProduct_mulVec, h, dotProduct_zero]

/-- The directed large-to-middle, middle-to-small, large-to-small example
has zero nonnegative kernel although two feasible currents can differ. -/
theorem directed_zero (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : (-a - c, a - b, b + c) = ((0 : ℝ), (0 : ℝ), (0 : ℝ))) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, _⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

end PopulationCurrents
