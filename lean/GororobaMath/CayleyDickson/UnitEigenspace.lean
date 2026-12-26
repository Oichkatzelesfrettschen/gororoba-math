/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.StiefelSpectrumPoint
public import GororobaMath.CayleyDickson.StiefelSupport
public import GororobaMath.CayleyDickson.CzComplexKernel
public import GororobaMath.CayleyDickson.NormMultiplicativeSubspace
public import GororobaMath.CayleyDickson.SingularKernel
public import GororobaMath.CayleyDickson.AlternativityDefect

/-!
# The unit eigenspace of left multiplication

Convention: the product of `Tower ℝ k` is that of `GororobaMath.CayleyDickson.Tower`, `(p, q) (c,
d) = (p c - star d q, d p + q star c)`, and `e_i` is `Tower.e ℝ k` at index `i`, the basis index of
`cd_core.cd_sign`; `u = (0, 1)` is `Tower.newest`, `e_16` at level 5.

For a doubly pure element `a` of level `k + 1`, with `u` the newest doubling unit and `|a|² = dot a
a`, the span `H_a` of `1`, `a`, `a * u` and `u` lies in the eigenspace `a * (a * x) = -|a|² x` of
the square of left multiplication (`Tower.mul_mul_eq_of_mem_unitPlane`). The trace of the square of
left multiplication by a pure element `a` of level `j` is `-2^j |a|²`
(`Tower.trace_mulLeft_comp_mulLeft_of_re_eq_zero`).

For `a = e_1 + e_2 + e_12 + e_25` of level 5 the eigenspace is `H_a` and no larger. Moreno,
math/0512517, Theorem 3.5, states that every nonzero doubly pure `a` of level `n ≥ 3` has a nonzero
`x` orthogonal to `H_a` with `a * (a * x) = -|a|² x`; it fails at `n = 5` for this `a`, and with it
the bound `8 ≤ dim` of Corollary 3.6, since the dimension is `4`. The proof of the theorem passes
from a symmetric map `S` without kernel on the orthogonal complement of `H_a` to `⟪S x, x⟫ ≠ 0` for
every nonzero `x` there; an indefinite `S` has nonzero `x` with `⟪S x, x⟫ = 0`. The step of the
proof of Corollary 4.5 that makes `(a/|a|, -e_16)`, whose double is `(a, -2 e_16)` here, a zero
divisor of level 6 fails as well: left multiplication by `(a, ±2 e_16)` is injective, and so is it
by the pair `(r a + 2 s u, s a - 2 r u)` with `r² + s² = 1`, since that pair is `r z + s (z u₆)`
for `z = (a, -2 u)` and the newest unit `u₆` of level 6. This refutes the proof of Corollary 4.5
and not its statement. Biss, Christensen, Dugger and Isaksen, arXiv 0905.2987, Question 9.2, report
from a computer calculation another element of level 5 whose eigenspace has dimension `4`.

The certificate is an identity of integer matrices of order 32: with `L` the matrix of `L_a`, `S =
L² + 4` and `b = a * u`, a matrix `T` satisfies `T S = 16 - 4 (a aᵀ + b bᵀ + 4 e₀ e₀ᵀ + 4 e₁₆
e₁₆ᵀ)`. The entries of `L` sit at four index shifts and those of `T` at eight. The kernel makes
five checks of 1024 entries: the matrix of `L_a`, the zero entries of two tables, and two products.
The tables pack ten bits an entry. The level-6 statement needs no further table.

## Main results

* `Tower.finrank_unitPlane`: `H_a` has dimension `4` for doubly pure `a ≠ 0`.
* `Tower.UnitEigenspace.mul_mul_eq_iff_mem_unitPlane`: the eigenspace of `a` at level 5 is `H_a`.
* `Tower.UnitEigenspace.exists_doublyPure_without_perp_eigenvector`: Theorem 3.5 fails.
* `Tower.UnitEigenspace.finrank_unit_eigenspace`: the eigenspace has dimension `4`.
* `Tower.injective_mulLeft_mk_smul_newest`: if the eigenspace of a doubly pure `a ≠ 0` is `H_a`,
  then `(a, s u)` with `s² = |a|²` is left regular.
* `Tower.UnitEigenspace.injective_mulLeft_level_six`: `(a, ±2 u)` is left regular.
* `Tower.UnitEigenspace.injective_mulLeft_rotated_pair`: so is `(r a + 2 s u, s a - 2 r u)`.
-/

@[expose] public section

open Module Matrix

namespace CayleyDickson

namespace Tower

section Plane

variable {k : ℕ}

/-- The span `H_a` of `1`, `a`, `a * u` and `u`, with `u` the newest doubling unit. -/
def unitPlane (a : Tower ℝ (k + 1)) : Submodule ℝ (Tower ℝ (k + 1)) :=
  Submodule.span ℝ {1, a, a * newest ℝ k, newest ℝ k}

/-- A doubly pure element has pure halves. -/
theorem pureHalves_of_doublyPure {a : Tower ℝ (k + 1)} (ha : DoublyPure a) : PureHalves a := by
  obtain ⟨p, q⟩ := a
  have h := (doublyPure_mk_iff p q).1 ha
  rw [repr_zero_eq_re, repr_zero_eq_re] at h
  exact pureHalves_mk.2 h

/-- The newest unit of `StiefelSupport` is the adjoined unit of `NormMultiplicativeSubspace`. -/
theorem newest_eq_adj : newest ℝ k = adj k := rfl

private theorem dot_one_one_level (j : ℕ) : dot j (1 : Tower ℝ j) 1 = 1 := by
  rw [← e_zero (R := ℝ) j, dot_e_e, ite_eq_left rfl]

/-- The pairwise products of `1`, `a`, `a * u` and `u` for doubly pure `a`. -/
theorem dot_unitPlane_generators {a : Tower ℝ (k + 1)} (ha : DoublyPure a) :
    dot (k + 1) 1 a = 0 ∧ dot (k + 1) 1 (a * newest ℝ k) = 0 ∧
      dot (k + 1) 1 (newest ℝ k) = 0 ∧ dot (k + 1) a (a * newest ℝ k) = 0 ∧
      dot (k + 1) a (newest ℝ k) = 0 ∧ dot (k + 1) (a * newest ℝ k) (newest ℝ k) = 0 ∧
      dot (k + 1) (a * newest ℝ k) (a * newest ℝ k) = dot (k + 1) a a := by
  have h := pureHalves_of_doublyPure ha
  change _ ∧ dot (k + 1) 1 (turn a) = 0 ∧ _ ∧ dot (k + 1) a (turn a) = 0 ∧ _ ∧
    dot (k + 1) (turn a) (newest ℝ k) = 0 ∧ dot (k + 1) (turn a) (turn a) = _
  have h1 : ∀ x : Tower ℝ (k + 1), dot (k + 1) 1 x = re (k + 1) x := fun x => by
    rw [dot_comm, dot_one_right]
  rw [newest_eq_adj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, dot_turn_turn a a⟩
  · rw [h1, h.1]
  · rw [h1, h.2]
  · rw [h1, re_adj]
  · rw [dot_comm, dot_turn_self]
  · have e := re_turn a
    rw [h.2] at e
    exact neg_eq_zero.1 e.symm
  · rw [← turn_one, dot_turn_turn, dot_one_right, h.1]

/-- On `1`, `a`, `a * u` and `u` the square of left multiplication by a doubly pure `a` is
`-|a|²`. -/
theorem mul_mul_eq_of_mem_unitPlane {a x : Tower ℝ (k + 1)} (ha : DoublyPure a)
    (hx : x ∈ unitPlane a) : a * (a * x) = -(dot (k + 1) a a • x) := by
  have hra : re (k + 1) a = 0 := by
    rw [← dot_one_right, dot_comm]
    exact (dot_unitPlane_generators ha).1
  have haa : a * a = -(dot (k + 1) a a • (1 : Tower ℝ (k + 1))) :=
    mul_self_eq_neg_smul_of_re_eq_zero hra
  have hu : a * (a * newest ℝ k) = -(dot (k + 1) a a • newest ℝ k) :=
    mul_turn_self (pureHalves_of_doublyPure ha)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [mul_one, haa]
    · rw [haa, mul_neg, mul_smul_comm', mul_one]
    · rw [hu, mul_neg, mul_smul_comm']
    · exact hu
  | zero => rw [mul_zero, mul_zero, smul_zero, neg_zero]
  | add x y _ _ hx hy => rw [mul_add, mul_add, hx, hy, smul_add, neg_add]
  | smul r x _ hx => rw [mul_smul_comm', mul_smul_comm', hx, smul_neg, smul_comm]

/-- The four generators of `H_a` are orthogonal and nonzero, so `H_a` has dimension `4`. -/
theorem finrank_unitPlane {a : Tower ℝ (k + 1)} (ha : DoublyPure a) (h0 : a ≠ 0) :
    finrank ℝ (unitPlane a) = 4 := by
  obtain ⟨h1a, h1b, h1u, hab, hau, hbu, hbb⟩ := dot_unitPlane_generators ha
  have hN : dot (k + 1) a a ≠ 0 := dot_self_ne_zero mul_self_nonneg h0
  have hli : LinearIndependent ℝ ![1, a, a * newest ℝ k, newest ℝ k] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
    have key : ∀ z : Tower ℝ (k + 1), g 0 * dot (k + 1) 1 z + g 1 * dot (k + 1) a z +
        g 2 * dot (k + 1) (a * newest ℝ k) z + g 3 * dot (k + 1) (newest ℝ k) z = 0 := fun z => by
      have := congrArg (fun w => dot (k + 1) w z) hg
      simpa only [dot_add_left, dot_smul_left, dot_zero_left] using this
    have k0 := key 1
    have k1 := key a
    have k2 := key (a * newest ℝ k)
    have k3 := key (newest ℝ k)
    rw [dot_one_one_level, dot_comm _ a 1, h1a, dot_comm _ (a * _) 1, h1b,
      dot_comm _ (newest ℝ k) 1, h1u] at k0
    rw [h1a, dot_comm _ (a * _) a, hab, dot_comm _ (newest ℝ k) a, hau] at k1
    rw [h1b, hab, hbb, dot_comm _ (newest ℝ k) (a * _), hbu] at k2
    rw [h1u, hau, hbu, newest_eq_adj, ← turn_one, dot_turn_turn, dot_one_one_level] at k3
    simp only [mul_zero, mul_one, add_zero, zero_add] at k0 k1 k2 k3
    intro i
    fin_cases i
    · exact k0
    · exact (mul_eq_zero.1 k1).resolve_right hN
    · exact (mul_eq_zero.1 k2).resolve_right hN
    · exact k3
  have hs : unitPlane a = Submodule.span ℝ (Set.range ![1, a, a * newest ℝ k, newest ℝ k]) := by
    rw [unitPlane]
    congr 1
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [hs, finrank_span_eq_card hli, Fintype.card_fin]

/-- If the eigenspace `a * (a * x) = -|a|² x` of a doubly pure `a ≠ 0` is `H_a`, then left
multiplication by `(a, s u)` with `s² = |a|²` is injective one level up. -/
theorem injective_mulLeft_mk_smul_newest {a : Tower ℝ (k + 1)} (ha : DoublyPure a) (h0 : a ≠ 0)
    (hE : ∀ x, a * (a * x) = -(dot (k + 1) a a • x) → x ∈ unitPlane a) {s : ℝ}
    (hs : s * s = dot (k + 1) a a) :
    Function.Injective (mulLeft ℝ (k + 2) (mk a (s • newest ℝ k))) := by
  set N := dot (k + 1) a a with hNdef
  set u := newest ℝ k with hudef
  have hN : N ≠ 0 := dot_self_ne_zero mul_self_nonneg h0
  have hs0 : s ≠ 0 := fun h => hN (by rw [← hs, h, mul_zero])
  obtain ⟨h1a, h1b, h1u, hab, hau, hbu, hbb⟩ := dot_unitPlane_generators ha
  have hra : re (k + 1) a = 0 := by rw [← dot_one_right, dot_comm]; exact h1a
  have hsa : star a = -a := star_eq_neg_of_re_eq_zero hra
  have huu : ∀ z : Tower ℝ (k + 1), z * u * u = -z := turn_turn
  have hinj : ∀ z : Tower ℝ (k + 1), z * u = 0 → z = 0 := fun z hz => by
    have := huu z
    rwa [hz, zero_mul, eq_comm, neg_eq_zero] at this
  have mem1 : (1 : Tower ℝ (k + 1)) ∈ unitPlane a := Submodule.subset_span (by simp)
  have mema : a ∈ unitPlane a := Submodule.subset_span (by simp)
  have memb : a * u ∈ unitPlane a := Submodule.subset_span (by simp [hudef])
  have memu : u ∈ unitPlane a := Submodule.subset_span (by simp [hudef])
  have haa : a * a = -(N • (1 : Tower ℝ (k + 1))) := mul_self_eq_neg_smul_of_re_eq_zero hra
  have hau' : a * (a * u) = -(N • u) := mul_mul_eq_of_mem_unitPlane ha memu
  have h2 : u * u = -1 := by rw [hudef, newest]; exact unit_mul_unit
  -- On the generators of `H_a`: stability under `L_a` and `R_u`, and `a ((a h) u) = -N (h u)`.
  have gen : ∀ h ∈ unitPlane a, a * h ∈ unitPlane a ∧ h * u ∈ unitPlane a ∧
      a * (a * h * u) = -(N • (h * u)) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [mul_one, one_mul]
        exact ⟨mema, memu, hau'⟩
      · refine ⟨?_, memb, ?_⟩
        · rw [haa]
          exact neg_mem (Submodule.smul_mem _ _ mem1)
        · rw [haa, neg_mul, smul_mul_assoc', one_mul, mul_neg, mul_smul_comm']
      · refine ⟨?_, ?_, ?_⟩
        · rw [hau']
          exact neg_mem (Submodule.smul_mem _ _ memu)
        · rw [huu]
          exact neg_mem mema
        · rw [hau', neg_mul, smul_mul_assoc', h2, huu]
          simp only [smul_neg, neg_neg, mul_smul_comm', mul_one]
      · refine ⟨memb, ?_, ?_⟩
        · rw [h2]
          exact neg_mem mem1
        · rw [huu, mul_neg, haa, h2, smul_neg]
    | zero => simp only [mul_zero, zero_mul, zero_mem, smul_zero, neg_zero, and_self]
    | add x y _ _ hx hy =>
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_add]; exact add_mem hx.1 hy.1
      · rw [add_mul]; exact add_mem hx.2.1 hy.2.1
      · rw [mul_add, add_mul, mul_add, hx.2.2, hy.2.2, add_mul, smul_add, neg_add]
    | smul r x _ hx =>
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_smul_comm']; exact Submodule.smul_mem _ _ hx.1
      · rw [smul_mul_assoc']; exact Submodule.smul_mem _ _ hx.2.1
      · rw [mul_smul_comm', smul_mul_assoc', mul_smul_comm', hx.2.2, smul_mul_assoc', smul_neg,
          smul_comm]
  -- The kernel.
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, z⟩ := y
  change mk a (s • u) * mk x z = 0 at hy
  change mk x z = 0
  rw [mk_mul_mk, zero_eq_mk, mk_inj] at hy
  obtain ⟨E1, E2⟩ := hy
  have F1 : a * x = s • (star z * u) := by
    rw [sub_eq_zero] at E1
    rw [E1, mul_smul_comm']
  have F2 : a * star z = -(s • (x * u)) := by
    have hsu' : star (s • u) = -(s • u) := star_eq_neg_of_re_eq_zero (by
      rw [← dot_one_right, dot_smul_left, dot_one_right, hudef, re_newest, mul_zero])
    have := congrArg star E2
    rw [star_add, star_mul, star_mul, star_star, star_zero, hsa, hsu', neg_mul, mul_neg,
      mul_smul_comm', ← neg_add, neg_eq_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have F3 : a * (a * x * u) = N • (x * u) := by
    rw [F1, smul_mul_assoc', huu, smul_neg, mul_neg, mul_smul_comm', F2, smul_neg, neg_neg,
      smul_smul, hs]
  -- Split `x` into its part in `H_a` and the orthogonal part.
  obtain ⟨h, hh, w, rfl, w1, wa, wb, wu⟩ : ∃ h ∈ unitPlane a, ∃ w, x = h + w ∧
      dot (k + 1) w 1 = 0 ∧ dot (k + 1) w a = 0 ∧ dot (k + 1) w (a * u) = 0 ∧
      dot (k + 1) w u = 0 := by
    set h := dot (k + 1) x 1 • (1 : Tower ℝ (k + 1)) + (dot (k + 1) x a / N) • a +
      (dot (k + 1) x (a * u) / N) • (a * u) + dot (k + 1) x u • u with hhdef
    have huu1 : dot (k + 1) u u = 1 := by
      rw [hudef, newest_eq_adj, ← turn_one, dot_turn_turn, dot_one_one_level]
    refine ⟨h, ?_, x - h, (add_sub_cancel h x).symm, ?_, ?_, ?_, ?_⟩
    · exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ mem1) (Submodule.smul_mem _ _ mema))
        (Submodule.smul_mem _ _ memb)) (Submodule.smul_mem _ _ memu)
    all_goals rw [dot_sub_left, hhdef]; simp only [dot_add_left, dot_smul_left]
    · rw [dot_one_one_level, dot_comm _ a 1, h1a, dot_comm _ (a * u) 1, h1b, dot_comm _ u 1, h1u]
      ring
    · rw [h1a, ← hNdef, dot_comm _ (a * u) a, hab, dot_comm _ u a, hau]
      field_simp
      ring
    · rw [h1b, hab, hbb, dot_comm _ u (a * u), hbu]
      field_simp
      ring
    · rw [h1u, hau, hbu, huu1]
      ring
  obtain ⟨_, hhu, hFh⟩ := gen h hh
  -- `a w` and `a (a w)` stay orthogonal to `H_a`.
  have perp : ∀ v : Tower ℝ (k + 1), (∀ g ∈ unitPlane a, dot (k + 1) v g = 0) →
      ∀ g ∈ unitPlane a, dot (k + 1) (a * v) g = 0 := fun v hv g hg => by
    rw [dot_mul_left_of_star_eq_neg hsa, hv _ (gen g hg).1, neg_zero]
  have wperp : ∀ g ∈ unitPlane a, dot (k + 1) w g = 0 := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      exacts [w1, wa, wb, wu]
    | zero => exact dot_zero_right _ _
    | add x y _ _ hx hy => rw [dot_add_right, hx, hy, add_zero]
    | smul r x _ hx => rw [dot_smul_right, hx, mul_zero]
  have awperp := perp w wperp
  have aawperp := perp (a * w) awperp
  have anti : a * (a * w * u) = -(a * (a * w) * u) := by
    have hv : PureHalves (a * w) :=
      ⟨by rw [← dot_one_right]; exact awperp _ mem1, by
        rw [re_turn, ← newest_eq_adj, ← hudef, awperp _ memu, neg_zero]⟩
    refine mul_turn (pureHalves_of_doublyPure ha) hv ?_ ?_
    · rw [dot_comm]; exact awperp _ mema
    · have e := dot_turn_left a (a * w)
      rw [dot_comm, show turn a = a * u from rfl, awperp _ memb] at e
      exact neg_eq_zero.1 e.symm
  have sum : (N • h + N • h + (a * (a * w) + N • w)) * u = 0 := by
    have e := F3
    rw [mul_add, add_mul, mul_add, add_mul, hFh, anti, smul_add] at e
    rw [add_mul, add_mul, add_mul, smul_mul_assoc', smul_mul_assoc']
    refine neg_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 e))
    abel
  have sum0 := hinj _ sum
  have hh0 : h = 0 := by
    have := congrArg (fun v => dot (k + 1) v h) sum0
    simp only [dot_add_left, dot_smul_left, dot_zero_left, aawperp h hh, wperp h hh, mul_zero,
      add_zero] at this
    refine eq_zero_of_dot_self_eq_zero mul_self_nonneg ?_
    exact (mul_eq_zero.1 (show (N + N) * dot (k + 1) h h = 0 by rw [add_mul]; exact this)
      ).resolve_left (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hN)
  have hw0 : w = 0 := by
    rw [hh0, smul_zero, add_zero, zero_add] at sum0
    have hw := hE w (eq_neg_of_add_eq_zero_left sum0)
    exact eq_zero_of_dot_self_eq_zero mul_self_nonneg (wperp w hw)
  have hx0 : h + w = 0 := by rw [hh0, hw0, add_zero]
  have hz : star z = 0 := by
    refine hinj _ ?_
    rw [hx0, mul_zero, eq_comm, smul_eq_zero] at F1
    exact F1.resolve_left hs0
  rw [hx0, star_eq_zero.1 hz]
  rfl

/-- If left multiplication by `z` is injective, then so is left multiplication by
`r z + s (z u)` for `(r, s) ≠ (0, 0)`. -/
theorem injective_mulLeft_smul_add_smul_turn {z : Tower ℝ (k + 2)}
    (hinj : Function.Injective (mulLeft ℝ (k + 2) z)) {r s : ℝ} (hrs : r * r + s * s ≠ 0) :
    Function.Injective (mulLeft ℝ (k + 2) (r • z + s • turn z)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [mulLeft_apply] at hx
  by_contra hx0
  have hy0 : r • z + s • turn z ≠ 0 := fun h => by
    have hz0 : z = 0 := by
      have h' := congrArg (fun w => dot (k + 2) w w) h
      simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_zero_left,
        dot_turn_turn, dot_turn_self, dot_comm _ z (turn z), mul_zero, add_zero, zero_add] at h'
      refine eq_zero_of_dot_self_eq_zero mul_self_nonneg ((mul_eq_zero.1 ?_).resolve_left hrs)
      linear_combination h'
    exact hx0 (hinj (by rw [hz0, mulLeft_apply, mulLeft_apply, zero_mul, zero_mul]))
  obtain ⟨x1, x2⟩ := x
  change (r • z + s • turn z) * mk x1 x2 = 0 at hx
  have hp : PureHalves (mk x1 x2) := by
    obtain ⟨p, q, hpq⟩ : ∃ p q : Tower ℝ (k + 1), r • z + s • turn z = mk p q := ⟨_, _, rfl⟩
    rw [hpq] at hx hy0
    exact pureHalves_of_doublyPure (doublyPure_of_mk_mul_eq_zero (Or.inl hx) hy0 hx0).2
  set x := mk x1 x2
  rw [add_mul, smul_mul_assoc', smul_mul_assoc', turn_mul z hp, smul_neg] at hx
  have hw : z * x = 0 := by
    have h' := congrArg (fun w => dot (k + 2) w w) hx
    simp only [← sub_eq_add_neg, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
      dot_zero_left, dot_turn_turn, dot_turn_self, dot_comm _ (z * x) (turn (z * x)), mul_zero,
      sub_zero, zero_sub] at h'
    refine eq_zero_of_dot_self_eq_zero mul_self_nonneg ((mul_eq_zero.1 ?_).resolve_left hrs)
    linear_combination h'
  exact hx0 (hinj (hw.trans (mul_zero z).symm))

/-- The pair `(r a + s v, s a - r v)` is `r z + s (z u)` for `z = (a, -v)`. -/
theorem mk_rotated_pair (a v : Tower ℝ (k + 1)) (r s : ℝ) :
    mk (r • a + s • v) (s • a - r • v) = r • mk a (-v) + s • turn (mk a (-v)) := by
  rw [turn_mk, neg_neg, smul_mk, smul_mk, add_mk, smul_neg, neg_add_eq_sub]

/-- If left multiplication by `(a, -v)` is injective, then so is left multiplication by
`(r a + s v, s a - r v)` for `(r, s) ≠ (0, 0)`. -/
theorem injective_mulLeft_mk_rotated_pair {a v : Tower ℝ (k + 1)}
    (hinj : Function.Injective (mulLeft ℝ (k + 2) (mk a (-v)))) {r s : ℝ}
    (hrs : r * r + s * s ≠ 0) :
    Function.Injective (mulLeft ℝ (k + 2) (mk (r • a + s • v) (s • a - r • v))) := by
  rw [mk_rotated_pair]
  exact injective_mulLeft_smul_add_smul_turn hinj hrs

end Plane

section Trace

universe v

variable {R : Type v} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The trace of the square of left multiplication by a pure element is `-2^k dot a a`. -/
theorem trace_mulLeft_comp_mulLeft_of_re_eq_zero {a : Tower R k} (ha : re k a = 0) :
    LinearMap.trace R (Tower R k) (mulLeft R k a ∘ₗ mulLeft R k a) = -(2 ^ k * dot k a a) := by
  have h : (LinearMap.toMatrix (basis R k) (basis R k) (mulLeft R k a)).transpose =
      -LinearMap.toMatrix (basis R k) (basis R k) (mulLeft R k a) := by
    have hn : mulLeft R k (-a) = -mulLeft R k a := by
      ext x
      simp only [mulLeft_apply, LinearMap.neg_apply, neg_mul]
    rw [← toMatrix_mulLeft_star, star_eq_neg_of_re_eq_zero ha, hn, _root_.map_neg]
  rw [LinearMap.trace_eq_matrix_trace R (basis R k), LinearMap.toMatrix_comp _ (basis R k),
    ← trace_transpose_mul_toMatrix_mulLeft a, h, Matrix.neg_mul, Matrix.trace_neg, neg_neg]

end Trace

namespace UnitEigenspace

open SpectrumPoint

/-- The coordinates of `a`. -/
def coordinate (m : BitVec 5) : ℤ := if m = 1#5 ∨ m = 2#5 ∨ m = 12#5 ∨ m = 25#5 then 1 else 0

/-- The coordinates of `a * u`. -/
def newestCoordinate (m : BitVec 5) : ℤ :=
  if m = 9#5 then -1 else if m = 17#5 ∨ m = 18#5 ∨ m = 28#5 then 1 else 0

/-- The matrix of left multiplication by `a`. -/
def pointTable : List ℕ := [
  0x8020080200802007fe008020080200802008020080200801ff80200802008020080200801ff7fe00,
  0x8020080200802008020180200802008020080200802007fe00802008020080200802008060080201,
  0x80200802007fe008020080200802008020080200801ff80200802008020080200802007fe0080201,
  0x80200802008020180200802008020080200802007fe008020080200802008020080200802017fe00,
  0x802007fe00802008020080200802008020080200802008020080200801ff801ff7fe008020080200,
  0x8020080201802008020080200802008020080200802008020080200806007fe00802018020080200,
  0x80600802008020080200802008020080200802008020080200802018020080600802018020080200,
  0x801ff8020080200802008020080200802008020080200802008060080200801ff806008020080200,
  0x802008020080200802008020080200802007fe008020080200801ff7fe0080200802018020080200,
  0x80200802008020080200802008020080200801ff80200802007fe0080201802007fe008020080200,
  0x8020080200802008020080200802007fe008020080200802008060080201801ff802008020080200,
  0x80200802008020080200802008020080201802008020080200801ff806007fe00802008020080200,
  0x80200802008020080200802007fe0080200802008020180600802008020080200802008020080201,
  0x802008020080200802008020080201802008020080600801ff802008020080200802008020080600,
  0x80200802008020080200806008020080200802007fe00801ff802008020080200802008020180200,
  0x80200802008020080200801ff802008020080200802017fe00802008020080200802008060080200,
  0x80200801ff80200802008020080200801ff7fe008020080200802008060080200802008020080200,
  0x8020080600802008020080200802007fe00802018020080200802008020180200802008020080200,
  0x802018020080200802008020080200806008020180200802007fe008020080200802008020080200,
  0x806008020080200802008020080200801ff806008020080200802018020080200802008020080200,
  0x8020080200802008020180201806008020080200802007fe00802008020080200802008020080200,
  0x8020080200802007fe0080600801ff80200802008020080201802008020080200802008020080200,
  0x8020080200801ff802007fe00801ff80200802008060080200802008020080200802008020080200,
  0x80200802007fe0080200802017fe008020080200801ff80200802008020080200802008020080200,
  0x8020080200802018060080200801ff8020080200802008020080200802008020080200802007fe00,
  0x802008020080600801ff802008060080200802008020080200802008020080200802008020080201,
  0x80200802007fe00801ff802018020080200802008020080200802008020080200802007fe0080200,
  0x8020080200802017fe00806008020080200802008020080200802008020080200802008020180200,
  0x801ff7fe0080200802008020080200802008020180200802008020080200802007fe008020080200,
  0x7fe008020180200802008020080200802007fe008020080200802008020080200802018020080200,
  0x806008020180200802008020080200801ff802008020080200802008020080600802008020080200,
  0x801ff80600802008020080200802007fe008020080200802008020080200801ff802008020080200]

/-- The matrix `S = L_a² + 4`. -/
def squareTable : List ℕ := [
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x8020080200802028020080200801fe80200802007fa0080200802008020080200802008020080200,
  0x8020080200801fe802007fa0080200802008020080a0080200802008020080200802008020080200,
  0x80200802007fa00801fe80202802008020080200801fe80a00802008020080200802008020080200,
  0x80200801fe802008020080200802008020080a008020080200802008020080200802008020080200,
  0x802007fa0080200802008020080200802008020080200802007fa008020080200802008020080200,
  0x801fe80200802008020080200802007fa0080200802008020080a008020080200802008020080200,
  0x7fa00802008020080200802008020080202802008020080200801fe80a0080200802008020080200,
  0x802007fa008020080200802008020080a00802008020080200802008020080200802008020080200,
  0x80200802008020080200802008020080200802008020080200802008020080a00802008020080200,
  0x7fa008020080200802008020080200802027fa00802008020080200802007fa00802008020080200,
  0x80202802008020080200802008020080a008020080200802008020080200802027fa008020080200,
  0x80200802008020080200802008020280200802008020080200802008020080200802008020080200,
  0x802008020080200802028020080a00802008020080200802008020080200802008020080a0080200,
  0x80200802007fa0080200802028020080200802008020080200802008020080200802007fa0080200,
  0x8020080200802028020080a00802008020080200802008020080200802008020080200802027fa00,
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x7fa00802008020080200802008020080200802008020080200801fe8020080200802028020080200,
  0x80a00802008020080200802008020080200802008020080200802028020080a00802008020080200,
  0x801fe80a00802008020080200802008020080200802008020080a0080202801fe802008020080200,
  0x8020080200802008020080200802008020080200802008020280200802008020080200802007fa00,
  0x80200802007fa0080200802008020080200802008020080a00802008020080200802008020080200,
  0x802008020080a00802008020080200802008020080202802008020080200802008020080a0080200,
  0x8020080200801fe80a008020080200802008020080a008020080200802008020080200801fe80200,
  0x80200802008020080200802008020080200802008020080a00802008020080200802007fa0080200,
  0x8020080200802008020080a008020080200802008020080200802008020080200802008020080200,
  0x802008020080200802007fa0080200802008020080a008020080200802008020080200801fe80a00,
  0x80200802008020080200802027fa008020080200801fe80200802008020080200802007fa0080200,
  0x80200802008020080200802008020080200802008020080200802008020080200801fe8020080200,
  0x80200802008020080200802008020080a0080200802008020080200801fe802007fa008020080200,
  0x8020080200802008020080200802007fa0080200802008020080a0080200801fe802008020080200,
  0x802008020080200802008020080200802027fa008020080200801fe802007fa00802008020080200]

/-- The cofactor `T`. -/
def cofactorTable : List ℕ := [
  0x802008020080200802008020080200802008020080200802008020080200802008020080200801fc,
  0x80200802008020280a007fa00801fe80200802007fa00801fe80200802008020080200801fe7fa00,
  0x8020080200801fe7fa007fa00801fe802008020080a00801fe80200802008020080200802027fa00,
  0x802008020080600801fc8020280e008020080200801fe80600802008020080200802008060080200,
  0x80200801fa802008020080200802008020280a008020080200802007fa0080200802008020080200,
  0x801fe7f600802008020080200802007f6008020080200802007ee0080204801fe7e6008020080200,
  0x801fc7fa00802008020080200802007fa0080200802008020080a0080200802047fa008020080200,
  0x8020080202802008020080200802008020280a0080200802008020081a0080200802008020080200,
  0x802007f2008020080200802008020081200802008020080200812008020080200812008020080200,
  0x7fa00801fe80200802008020080200802027fa008020080200801fe7ea0081a00801fe8020080200,
  0x7f200801fe80200802008020080200802027fa008020080200802047fa0080200802008020080200,
  0x802027fe00802008020080200802007fe008020080200802008060080204802027ee008020080200,
  0x80200802008020280a007fa008020680200802007fa00801fe80200802008020080200801fe7fa00,
  0x802008020080600802048020280e008020080200801fe80600802008020080200802008060080200,
  0x80200802007fa00802008020480a008020080200802047fa00802008020080200802007fa0080200,
  0x80200802008020480a008020080200802008020081200801fe80200802008020080200802027fa00,
  0x80200802008020080200802008020080200801fc8020080200802008020080200802008020080200,
  0x7fa00801fe80200802008020080200801fe7fa008020080200801fe7fa0080a00802028020080200,
  0x80a00801fe80200802008020080200802027fa0080200802008020280a0080a00802028020080200,
  0x801fe8060080200802008020080200806008020080200802007fe0080204801fe7f6008020080200,
  0x8020080200802007fa0080200802008020080200802008020680200802008020080200801fe7fa00,
  0x80200802007ee0080204801fe7e60080200802008020280e008020080200802008020080e0080200,
  0x802008020080a0080200802047fa0080200802008020480a008020080200802008020080a0080200,
  0x80200802008020081a008020080200802008020080200801fe80200802008020080200801fe7fa00,
  0x80200802008120080200802008120080200802008020081200802008020080200802007f20080200,
  0x8020080200801fe7ea0081a00801fe802008020080a008020280200802008020080200801fe80a00,
  0x8020080200802047fa0080200802008020080200812008020280200802008020080200801fe80a00,
  0x80200802008060080204802027ee008020080200801fe80600802008020080200802008060080200,
  0x7fa00801fe80200802008020080200801fe7fa008020080200801fe7fa0080a00801fa8020080200,
  0x801fe8060080200802008020080200806008020080200802007fe00801fc801fe7f6008020080200,
  0x802047fa00802008020080200802007fa0080200802008020080a0080200801fc7fa008020080200,
  0x81200801fe80200802008020080200802027fa008020080200801fc7fa0080200802008020080200]

/-- The element `a = e_1 + e_2 + e_12 + e_25`. -/
noncomputable def point : Tower ℝ 5 := e ℝ 5 1#5 + e ℝ 5 2#5 + e ℝ 5 12#5 + e ℝ 5 25#5

/-- The matrix of `L_a` is the table. The kernel checks 1024 entries in 1.18 s
(`trace.profiler`, `Elab.async=false`, one run, Lean 4.38.0-rc2). -/
theorem borderedMatrix_coordinate :
    borderedMatrix coordinate coordinate = tableMatrix pointTable := by
  have h : ∀ i j : Fin 32, borderedBV coordinate coordinate (BitVec.ofFin i) (BitVec.ofFin j) =
      entry pointTable i j := by decide +kernel
  ext i j
  exact h i.toFin j.toFin

/-- `L_a` has entries at four index shifts alone. The kernel checks 1024 entries in 0.21 s
(`trace.profiler`, `Elab.async=false`, one run, Lean 4.38.0-rc2). -/
theorem pointTable_shift : ∀ i c : BitVec 5, c ∉ ({1#5, 2#5, 12#5, 25#5} : Finset (BitVec 5)) →
    tableMatrix pointTable i (i ^^^ c) = 0 := by
  have h : ∀ i c : Fin 32, BitVec.ofFin (w := 5) c ∉ ({1#5, 2#5, 12#5, 25#5} : Finset (BitVec 5)) →
      entry pointTable i (i.val ^^^ c.val) = 0 := by decide +kernel
  intro i c hc
  exact (congrArg (entry pointTable i.toNat) (BitVec.toNat_xor i c)).trans (h i.toFin c.toFin hc)

/-- `T` has entries at eight index shifts alone. The kernel checks 1024 entries in 0.22 s
(`trace.profiler`, `Elab.async=false`, one run, Lean 4.38.0-rc2). -/
theorem cofactorTable_shift : ∀ i c : BitVec 5,
    c ∉ ({0#5, 3#5, 13#5, 14#5, 21#5, 22#5, 24#5, 27#5} : Finset (BitVec 5)) →
    tableMatrix cofactorTable i (i ^^^ c) = 0 := by
  have h : ∀ i c : Fin 32, BitVec.ofFin (w := 5) c ∉
      ({0#5, 3#5, 13#5, 14#5, 21#5, 22#5, 24#5, 27#5} : Finset (BitVec 5)) →
      entry cofactorTable i (i.val ^^^ c.val) = 0 := by decide +kernel
  intro i c hc
  exact (congrArg (entry cofactorTable i.toNat) (BitVec.toNat_xor i c)).trans
    (h i.toFin c.toFin hc)

/-- One entry of `L_a²` as a sum over the four shifts. -/
def leftSum (i j : ℕ) : ℤ :=
  entry pointTable i (i ^^^ 1) * entry pointTable (i ^^^ 1) j +
    (entry pointTable i (i ^^^ 2) * entry pointTable (i ^^^ 2) j +
      (entry pointTable i (i ^^^ 12) * entry pointTable (i ^^^ 12) j +
        entry pointTable i (i ^^^ 25) * entry pointTable (i ^^^ 25) j))

/-- One entry of `T S` as a sum over the eight shifts. -/
def cofactorSum (i j : ℕ) : ℤ :=
  entry cofactorTable i (i ^^^ 0) * entry squareTable (i ^^^ 0) j +
    (entry cofactorTable i (i ^^^ 3) * entry squareTable (i ^^^ 3) j +
      (entry cofactorTable i (i ^^^ 13) * entry squareTable (i ^^^ 13) j +
        (entry cofactorTable i (i ^^^ 14) * entry squareTable (i ^^^ 14) j +
          (entry cofactorTable i (i ^^^ 21) * entry squareTable (i ^^^ 21) j +
            (entry cofactorTable i (i ^^^ 22) * entry squareTable (i ^^^ 22) j +
              (entry cofactorTable i (i ^^^ 24) * entry squareTable (i ^^^ 24) j +
                entry cofactorTable i (i ^^^ 27) * entry squareTable (i ^^^ 27) j))))))

/-- `L_a² = S - 4`. The kernel checks 1024 entries in 0.77 s
(`trace.profiler`, `Elab.async=false`, one run, Lean 4.38.0-rc2). -/
theorem left_mul_left : tableMatrix pointTable * tableMatrix pointTable =
    tableMatrix squareTable - (4 : ℤ) • (1 : Matrix (BitVec 5) (BitVec 5) ℤ) := by
  have h : ∀ i j : Fin 32, leftSum i j = entry squareTable i j - 4 * if i = j then 1 else 0 := by
    decide +kernel
  have hm : ∀ i j : BitVec 5,
      (tableMatrix pointTable * tableMatrix pointTable) i j = leftSum i.toNat j.toNat := by
    intro i j
    rw [mul_apply_of_shift _ _ _ pointTable_shift, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [tableMatrix_apply, BitVec.toNat_xor]
    rfl
  ext i j
  refine (hm i j).trans ((h i.toFin j.toFin).trans ?_)
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left (congrArg BitVec.toFin hij)]
    rfl
  · rw [ite_eq_right hij, ite_eq_right fun e => hij (BitVec.eq_of_toFin_eq e)]
    rfl

/-- The certificate `T S = 16 - 4 (a aᵀ + b bᵀ + 4 e₀ e₀ᵀ + 4 e₁₆ e₁₆ᵀ)`, entry by entry.
The kernel checks 1024 entries in 1.54 s
(`trace.profiler`, `Elab.async=false`, one run, Lean 4.38.0-rc2). -/
theorem cofactor_mul_square (i j : BitVec 5) :
    (tableMatrix cofactorTable * tableMatrix squareTable) i j =
      16 * (if i = j then 1 else 0) -
        4 * (coordinate i * coordinate j + newestCoordinate i * newestCoordinate j +
          4 * (if i = 0#5 ∧ j = 0#5 then 1 else 0) +
          4 * (if i = 16#5 ∧ j = 16#5 then 1 else 0)) := by
  have h : ∀ i j : Fin 32, cofactorSum i j =
      16 * (if BitVec.ofFin (w := 5) i = BitVec.ofFin j then 1 else 0) -
        4 * (coordinate (BitVec.ofFin i) * coordinate (BitVec.ofFin j) +
          newestCoordinate (BitVec.ofFin i) * newestCoordinate (BitVec.ofFin j) +
          4 * (if BitVec.ofFin (w := 5) i = 0#5 ∧ BitVec.ofFin (w := 5) j = 0#5 then 1 else 0) +
          4 * (if BitVec.ofFin (w := 5) i = 16#5 ∧ BitVec.ofFin (w := 5) j = 16#5 then 1
            else 0)) := by
    decide +kernel
  have hm : (tableMatrix cofactorTable * tableMatrix squareTable) i j =
      cofactorSum i.toNat j.toNat := by
    rw [mul_apply_of_shift _ _ _ cofactorTable_shift, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [tableMatrix_apply, BitVec.toNat_xor]
    rfl
  exact hm.trans (h i.toFin j.toFin)

theorem ofVector_coordinate : ofVector (fun m => (coordinate m : ℝ)) = point := by
  refine (basis ℝ 5).ext_elem fun m => ?_
  have h : ∀ m : BitVec 5, coordinate m = (if 1#5 = m then 1 else 0) +
      (if 2#5 = m then 1 else 0) + (if 12#5 = m then 1 else 0) + (if 25#5 = m then 1 else 0) := by
    decide
  rw [repr_ofVector, h]
  simp only [point, _root_.map_add, _root_.add_apply, repr_e, Int.cast_add, Int.cast_ite,
    Int.cast_one,
    Int.cast_zero]

theorem point_mul_newest :
    point * newest ℝ 4 = ofVector (fun m => (newestCoordinate m : ℝ)) := by
  have hu : newest ℝ 4 = e ℝ 5 16#5 := by
    rw [newest_eq_e]
    rfl
  have h1 : negSign 5 1#5 16#5 = false := by decide
  have h2 : negSign 5 2#5 16#5 = false := by decide
  have h12 : negSign 5 12#5 16#5 = false := by decide
  have h25 : negSign 5 25#5 16#5 = true := by decide
  have hb : point * newest ℝ 4 =
      e ℝ 5 17#5 + e ℝ 5 18#5 + e ℝ 5 28#5 + -e ℝ 5 9#5 := by
    rw [hu, point, add_mul, add_mul, add_mul, e_mul_e, e_mul_e, e_mul_e, e_mul_e, h1, h2, h12,
      h25]
    rfl
  refine (basis ℝ 5).ext_elem fun m => ?_
  have h : ∀ m : BitVec 5, newestCoordinate m = (if 17#5 = m then 1 else 0) +
      (if 18#5 = m then 1 else 0) + (if 28#5 = m then 1 else 0) +
      -(if 9#5 = m then 1 else 0) := by
    decide
  rw [repr_ofVector, h, hb]
  simp only [_root_.map_add, _root_.map_neg, _root_.add_apply, _root_.neg_apply,
    repr_e, Int.cast_add,
    Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero]

theorem doublyPure_point : DoublyPure point := by
  refine ⟨?_, ?_⟩
  · rw [← ofVector_coordinate, repr_ofVector, show coordinate 0#5 = 0 by decide, Int.cast_zero]
  · rw [← ofVector_coordinate, repr_ofVector,
      show coordinate (BitVec.cons true 0#4) = 0 by decide, Int.cast_zero]

theorem dot_point : dot 5 point point = 4 := by
  simp +decide only [point, dot_add_left, dot_add_right, dot_e_e, ↓reduceIte]
  norm_num

theorem point_ne_zero : point ≠ 0 := fun h => by
  have := dot_point
  rw [h, dot_zero_left] at this
  norm_num at this

/-- The certificate: the eigenspace of `a` for `-4` lies in `H_a`. -/
theorem mem_unitPlane_of_mul_mul {x : Tower ℝ 5} (h : point * (point * x) = -((4 : ℝ) • x)) :
    x ∈ unitPlane (k := 4) point := by
  let c : ℤ →+* ℝ := Int.castRingHom ℝ
  let v : BitVec 5 → ℝ := (basis ℝ 5).repr x
  have hA : (tableMatrix pointTable).map c =
      LinearMap.toMatrix (basis ℝ 5) (basis ℝ 5) (mulLeft ℝ 5 point) := by
    rw [← ofVector_coordinate, ← borderedMatrix_self (fun m => (coordinate m : ℝ))
      (by simp [coordinate]), ← borderedMatrix_coordinate]
    ext i j
    exact map_borderedBV c coordinate coordinate i j
  have h1 : (tableMatrix pointTable).map c *ᵥ ((tableMatrix pointTable).map c *ᵥ v) =
      -((4 : ℝ) • v) := by
    rw [hA, LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, mulLeft_apply,
      mulLeft_apply, h, _root_.map_neg, _root_.map_smul]
    rfl
  have h2 : (tableMatrix squareTable).map c *ᵥ v = 0 := by
    have h3 := congrArg (fun M : Matrix (BitVec 5) (BitVec 5) ℤ => M.map c *ᵥ v) left_mul_left
    simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at h3
    rw [h1] at h3
    have h4 : (tableMatrix squareTable - (4 : ℤ) • (1 : Matrix (BitVec 5) (BitVec 5) ℤ)).map c =
        (tableMatrix squareTable).map c - (4 : ℝ) • (1 : Matrix (BitVec 5) (BitVec 5) ℝ) := by
      ext i j
      rw [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp [c]
    rw [h4, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h3
    have h5 := congrArg (fun w => w + (4 : ℝ) • v) h3
    simpa only [neg_add_cancel, sub_add_cancel] using h5.symm
  set α : ℝ := ∑ j, (coordinate j : ℝ) * v j with hα
  set β : ℝ := ∑ j, (newestCoordinate j : ℝ) * v j with hβ
  have hv : ∀ i, v i = α / 4 * coordinate i + β / 4 * newestCoordinate i +
      v 0#5 * (if 0#5 = i then 1 else 0) + v 16#5 * (if 16#5 = i then 1 else 0) := by
    intro i
    have h6 : ((tableMatrix cofactorTable * tableMatrix squareTable).map c *ᵥ v) i = 0 := by
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero, Pi.zero_apply]
    have h7 : ∀ j, (tableMatrix cofactorTable * tableMatrix squareTable).map c i j * v j =
        16 * (if i = j then v j else 0) - 4 * (coordinate i : ℝ) * ((coordinate j : ℝ) * v j) -
          4 * (newestCoordinate i : ℝ) * ((newestCoordinate j : ℝ) * v j) -
          16 * (if j = 0#5 then (if i = 0#5 then v j else 0) else 0) -
          16 * (if j = 16#5 then (if i = 16#5 then v j else 0) else 0) := by
      intro j
      rw [Matrix.map_apply, cofactor_mul_square]
      simp only [c, eq_intCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ite,
        Int.cast_one, Int.cast_zero, Int.cast_ofNat, ite_and]
      split_ifs <;> ring
    simp only [Matrix.mulVec, dotProduct, h7, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← hα, ← hβ] at h6
    have e0 : (if i = 0#5 then v 0#5 else 0) = v 0#5 * (if 0#5 = i then 1 else 0) := by
      rw [mul_ite, mul_one, mul_zero]
      exact if_congr eq_comm rfl rfl
    have e16 : (if i = 16#5 then v 16#5 else 0) = v 16#5 * (if 16#5 = i then 1 else 0) := by
      rw [mul_ite, mul_one, mul_zero]
      exact if_congr eq_comm rfl rfl
    rw [e0, e16] at h6
    linear_combination h6 / 16
  have hx : x = (α / 4) • point + (β / 4) • (point * newest ℝ 4) + v 0#5 • (1 : Tower ℝ 5) +
      v 16#5 • newest ℝ 4 := by
    have hu : newest ℝ 4 = e ℝ 5 16#5 := by
      rw [newest_eq_e]
      rfl
    refine (basis ℝ 5).ext_elem fun i => ?_
    rw [point_mul_newest, ← ofVector_coordinate, ← e_zero (R := ℝ) 5, hu]
    simp only [_root_.map_add, _root_.map_smul, _root_.add_apply, _root_.smul_apply,
      repr_ofVector, repr_e,
      smul_eq_mul]
    exact hv i
  rw [hx]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

/-- The eigenspace of `a = e_1 + e_2 + e_12 + e_25` for `-|a|²` is `H_a`. -/
theorem mul_mul_eq_iff_mem_unitPlane (x : Tower ℝ 5) :
    point * (point * x) = -((4 : ℝ) • x) ↔ x ∈ unitPlane (k := 4) point := by
  refine ⟨mem_unitPlane_of_mul_mul, fun h => ?_⟩
  rw [← dot_point]
  exact mul_mul_eq_of_mem_unitPlane doublyPure_point h

/-- Moreno, math/0512517, Theorem 3.5, fails at level 5: a nonzero doubly pure element without a
unit eigenvector orthogonal to `1`, `a`, `a * u` and `u`. -/
theorem exists_doublyPure_without_perp_eigenvector :
    ∃ a : Tower ℝ 5, a ≠ 0 ∧ DoublyPure (k := 4) a ∧ ¬∃ x : Tower ℝ 5, x ≠ 0 ∧
      dot 5 x 1 = 0 ∧ dot 5 x a = 0 ∧ dot 5 x (a * newest ℝ 4) = 0 ∧
      dot 5 x (newest ℝ 4) = 0 ∧ a * (a * x) = -(dot 5 a a • x) := by
  refine ⟨point, point_ne_zero, doublyPure_point, ?_⟩
  rintro ⟨x, hx, h1, ha, hb, hu, he⟩
  rw [dot_point] at he
  have hperp : ∀ g ∈ unitPlane (k := 4) point, dot 5 x g = 0 := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      exacts [h1, ha, hb, hu]
    | zero => exact dot_zero_right _ _
    | add y z _ _ hy hz => rw [dot_add_right, hy, hz, add_zero]
    | smul r y _ hy => rw [dot_smul_right, hy, mul_zero]
  exact hx (eq_zero_of_dot_self_eq_zero mul_self_nonneg
    (hperp x (mem_unitPlane_of_mul_mul he)))

/-- The eigenspace has dimension `4`, below the bound `8` of Corollary 3.6. -/
theorem finrank_unit_eigenspace :
    finrank ℝ (LinearMap.ker (mulLeft ℝ 5 point ∘ₗ mulLeft ℝ 5 point +
      (4 : ℝ) • (LinearMap.id : Tower ℝ 5 →ₗ[ℝ] Tower ℝ 5))) = 4 := by
  have h : LinearMap.ker (mulLeft ℝ 5 point ∘ₗ mulLeft ℝ 5 point +
      (4 : ℝ) • (LinearMap.id : Tower ℝ 5 →ₗ[ℝ] Tower ℝ 5)) = unitPlane (k := 4) point := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, mulLeft_apply, mulLeft_apply, add_eq_zero_iff_eq_neg,
      mul_mul_eq_iff_mem_unitPlane]
  rw [h]
  exact finrank_unitPlane doublyPure_point point_ne_zero

/-- Left multiplication by `(a, 2 u)` and by `(a, -2 u)` is injective at level 6. -/
theorem injective_mulLeft_level_six {s : ℝ} (hs : s = 2 ∨ s = -2) :
    Function.Injective (mulLeft ℝ 6 (mk point (s • newest ℝ 4))) := by
  refine injective_mulLeft_mk_smul_newest (k := 4) doublyPure_point point_ne_zero
    (fun x hx => ?_) ?_
  · rw [dot_point] at hx
    exact mem_unitPlane_of_mul_mul hx
  · rw [dot_point]
    rcases hs with rfl | rfl <;> norm_num

/-- The pair built by the proof of Corollary 4.5 from `a` and `2 u`, `(r a + 2 s u, s a - 2 r u)`,
is left regular at level 6. -/
theorem injective_mulLeft_rotated_pair {r s : ℝ} (hrs : r * r + s * s = 1) :
    Function.Injective (mulLeft ℝ 6 (mk (r • point + s • ((2 : ℝ) • newest ℝ 4))
      (s • point - r • ((2 : ℝ) • newest ℝ 4)))) := by
  refine injective_mulLeft_mk_rotated_pair (k := 4) ?_ (by rw [hrs]; exact one_ne_zero)
  rw [← neg_smul]
  exact injective_mulLeft_level_six (Or.inr rfl)

end UnitEigenspace

end Tower

end CayleyDickson
