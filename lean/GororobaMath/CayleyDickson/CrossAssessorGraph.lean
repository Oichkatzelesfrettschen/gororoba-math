/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.TwoTermRecursion
public import GororobaMath.CayleyDickson.TowerModule
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# The Laplacian spectrum of the cross-assessor graphs

At level `w + 1` the diagonal two-term elements `e (0 i) ± e (1 (i ^^^ s))` of one label `s ≠ 0`
form a graph on the `n = 2 ^ w - 2` indices `i ∉ {0, s}`: two indices are joined when some
choice of the two signs gives the product zero (`Tower.crossGraph_adj_iff_mul_eq_zero`).
`Tower.crossMis` reads the adjacency from the signs of level `w`, and two rules on the top bit
of the label determine it:

* a label with top bit `0` keeps the relation of the low parts (`Tower.crossMis_cons_false`);
* a label with top bit `1` and low part `r ≠ 0` reverses the relation of the low parts, except
  where `0`, `r` or a coincidence modulo `r` occurs, and there it holds
  (`Tower.crossMis_cons_true`).

Write the label as `t` zeros, a one and `r : BitVec p`. For `r = 0` or `p ≤ 2` the graph is
complete multipartite with parts `{i, i ^^^ s}`. For `r ≠ 0` and `3 ≤ p` the indices with low
part in `{0, r}` are joined to all others, and the remaining indices split into two nonempty
sets with no edge between them. The spectrum follows from that partition alone.

## Main results

* `Tower.crossGraph_isGreatest`: the greatest Laplacian eigenvalue is `n`, for every label at
  every `w ≥ 3`.
* `Tower.crossGraph_isLeast`, `Tower.crossGraph_isLeast_degree`: for `r ≠ 0` and `3 ≤ p` the
  least eigenvalue on the vectors of sum zero is `2 ^ (t + 2) - 2`, and the least degree is
  twice that number.
* `Tower.crossGraph_isLeast_of_multipartite`: in the complete multipartite case that eigenvalue
  is `n - 2`.
* `Tower.two_le_of_crossGraph_eigenvalue`, `Tower.exists_crossGraph_isLeast_two`: over the
  labels of one level `w ≥ 4` the least such eigenvalue is `2`, so the least gap ratio
  is `2 / n`.
-/

@[expose] public section

namespace SimpleGraph

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Laplacian at a vertex is the sum of the differences along its edges. -/
theorem lapMatrix_mulVec_eq_sum (v : V → ℝ) (i : V) :
    (G.lapMatrix ℝ *ᵥ v) i = ∑ j, if G.Adj i j then v i - v j else 0 := by
  rw [lapMatrix_mulVec_apply, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- The eigenvalues of the Laplacian. -/
def lapEigenvalues : Set ℝ := {μ | ∃ v : V → ℝ, v ≠ 0 ∧ G.lapMatrix ℝ *ᵥ v = μ • v}

/-- The eigenvalues of the Laplacian on the vectors of sum zero. The least of them is the second
smallest Laplacian eigenvalue, counted with multiplicity. -/
def lapEigenvaluesSumZero : Set ℝ :=
  {μ | ∃ v : V → ℝ, v ≠ 0 ∧ ∑ i, v i = 0 ∧ G.lapMatrix ℝ *ᵥ v = μ • v}

theorem two_mul_eigenvalue_mul {v : V → ℝ} {μ : ℝ} (h : G.lapMatrix ℝ *ᵥ v = μ • v) :
    2 * (μ * ∑ i, v i ^ 2) = ∑ i, ∑ j, if G.Adj i j then (v i - v j) ^ 2 else 0 := by
  have h1 : μ * ∑ i, v i ^ 2 = ∑ i, ∑ j, if G.Adj i j then v i * (v i - v j) else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 := congrFun h i
    rw [lapMatrix_mulVec_eq_sum, Pi.smul_apply, smul_eq_mul] at h2
    calc μ * v i ^ 2 = v i * (μ * v i) := by ring
      _ = _ := by rw [← h2, mul_sum]; exact sum_congr rfl fun j _ => by split <;> simp
  have h3 : μ * ∑ i, v i ^ 2 = ∑ i, ∑ j, if G.Adj i j then v j * (v j - v i) else 0 := by
    rw [h1, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm]
  rw [two_mul]
  nth_rewrite 1 [h1]
  rw [h3, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> ring

omit [DecidableEq V] in
theorem sum_sq_pos {v : V → ℝ} (h : v ≠ 0) : 0 < ∑ i, v i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩

/-- A Laplacian eigenvalue is at most the number of vertices. -/
theorem le_card_of_mem_lapEigenvalues {μ : ℝ} (h : μ ∈ G.lapEigenvalues) :
    μ ≤ Fintype.card V := by
  obtain ⟨v, hv, he⟩ := h
  have h1 := G.two_mul_eigenvalue_mul he
  have h2 : (∑ i, ∑ j, if G.Adj i j then (v i - v j) ^ 2 else 0) ≤ ∑ i, ∑ j, (v i - v j) ^ 2 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> [exact le_rfl; positivity]
  have h3 : ∑ i, ∑ j, (v i - v j) ^ 2 =
      2 * ((Fintype.card V : ℝ) * ∑ i, v i ^ 2) - 2 * (∑ i, v i) ^ 2 := by
    have : ∀ i j, (v i - v j) ^ 2 = v i ^ 2 + v j ^ 2 - 2 * (v i * v j) := fun i j => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul]
    ring
  have h4 := sum_sq_pos hv
  have h5 : μ * ∑ i, v i ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, v i ^ 2 := by nlinarith [sq_nonneg (∑
      i, v i)]
  exact le_of_mul_le_mul_right h5 h4

variable (A : Finset V)

/-- When every vertex of `A` is joined to every vertex outside `A`, the vector that is constant
on both sides and has sum zero is an eigenvector for the number of vertices. -/
theorem isGreatest_lapEigenvalues_of_join (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (h : ∀ i ∈ A, ∀ j ∉ A, G.Adj i j) : IsGreatest G.lapEigenvalues (Fintype.card V) := by
  refine ⟨⟨fun i => if i ∈ A then (Aᶜ.card : ℝ) else -A.card, ?_, ?_⟩,
    fun μ hμ => G.le_card_of_mem_lapEigenvalues hμ⟩
  · obtain ⟨a, ha⟩ := hA
    refine Function.ne_iff.2 ⟨a, ?_⟩
    simpa [ha] using hB.card_pos.ne'
  · have hc : (Fintype.card V : ℝ) = A.card + Aᶜ.card := by
      rw [← Nat.cast_add, card_add_card_compl]
    funext i
    rw [lapMatrix_mulVec_eq_sum, Pi.smul_apply, smul_eq_mul, hc]
    by_cases hi : i ∈ A
    · have : ∀ j, (if G.Adj i j then (if i ∈ A then (Aᶜ.card : ℝ) else -A.card) -
          (if j ∈ A then (Aᶜ.card : ℝ) else -A.card) else 0) =
          if j ∈ Aᶜ then ((A.card : ℝ) + Aᶜ.card) else 0 := fun j => by
        by_cases hj : j ∈ A
        · simp [hi, hj]
        · simp [hi, hj, h i hi j hj, add_comm]
      rw [sum_congr rfl fun j _ => this j, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
          ite_eq_left hi]
      ring
    · have : ∀ j, (if G.Adj i j then (if i ∈ A then (Aᶜ.card : ℝ) else -A.card) -
          (if j ∈ A then (Aᶜ.card : ℝ) else -A.card) else 0) =
          if j ∈ A then -((A.card : ℝ) + Aᶜ.card) else 0 := fun j => by
        by_cases hj : j ∈ A
        · simp only [hi, hj, (h j hj i hi).symm, ite_true, ite_false]; ring
        · simp [hi, hj]
      rw [sum_congr rfl fun j _ => this j, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
          ite_eq_right hi]
      ring

/-- When every vertex of `A` is joined to every vertex outside `A` and `A` is the smaller side,
an eigenvalue on the vectors of sum zero is at least the size of `A`. -/
theorem card_le_of_mem_lapEigenvaluesSumZero (hle : A.card ≤ Aᶜ.card)
    (h : ∀ i ∈ A, ∀ j ∉ A, G.Adj i j) {μ : ℝ} (hμ : μ ∈ G.lapEigenvaluesSumZero) :
    (A.card : ℝ) ≤ μ := by
  obtain ⟨v, hv, h0, he⟩ := hμ
  have h1 := G.two_mul_eigenvalue_mul he
  have key : ∀ i j, (if i ∈ A then (if j ∈ A then 0 else (v i - v j) ^ 2) else 0) +
      (if j ∈ A then (if i ∈ A then 0 else (v j - v i) ^ 2) else 0) ≤
      if G.Adj i j then (v i - v j) ^ 2 else 0 := fun i j => by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp only [hi, hj, ite_true, add_zero]; split <;> positivity
    · simp [hi, hj, h i hi j hj]
    · simp only [hi, hj, (h j hj i hi).symm, ite_true, ite_false, zero_add]; exact (by ring : _ =
        _).le
    · simp only [hi, hj, ite_false, add_zero]; split <;> positivity
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => key i j
  simp only [sum_add_distrib] at h2
  rw [sum_comm (f := fun i j => if j ∈ A then (if i ∈ A then 0 else (v j - v i) ^ 2) else 0)] at h2
  have h3 : (∑ i, ∑ j, if i ∈ A then (if j ∈ A then 0 else (v i - v j) ^ 2) else 0) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (v i - v j) ^ 2 := by
    rw [← sum_subset (subset_univ A) fun i _ hi => by simp [hi]]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_subset (subset_univ Aᶜ) fun j _ hj => by simp [hi, not_not.1 (mt mem_compl.2 hj)]]
    exact sum_congr rfl fun j hj => by simp [hi, mem_compl.1 hj]
  have h4 : ∑ i ∈ A, ∑ j ∈ Aᶜ, (v i - v j) ^ 2 =
      (Aᶜ.card : ℝ) * ∑ i ∈ A, v i ^ 2 + A.card * ∑ j ∈ Aᶜ, v j ^ 2 -
        2 * ((∑ i ∈ A, v i) * ∑ j ∈ Aᶜ, v j) := by
    have : ∀ i j, (v i - v j) ^ 2 = v i ^ 2 + v j ^ 2 - 2 * (v i * v j) := fun i j => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        ← sum_mul]
  have h5 : ∑ j ∈ Aᶜ, v j = -∑ i ∈ A, v i := by
    have := sum_add_sum_compl A v
    linarith
  have h6 := sum_add_sum_compl A fun i => v i ^ 2
  have h7 : (A.card : ℝ) ≤ Aᶜ.card := by exact_mod_cast hle
  have h8 : 0 ≤ ∑ i ∈ A, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [h3, h4, h5] at h2
  rw [← h1] at h2
  have h9 : (A.card : ℝ) * ∑ i, v i ^ 2 ≤ μ * ∑ i, v i ^ 2 := by
    rw [← h6]
    rw [← h6] at h2
    nlinarith [sq_nonneg (∑ i ∈ A, v i), mul_le_mul_of_nonneg_right h7 h8]
  exact le_of_mul_le_mul_right h9 (sum_sq_pos hv)

/-- The second smallest Laplacian eigenvalue of a join whose larger side is disconnected is the
size of the smaller side. -/
theorem isLeast_lapEigenvaluesSumZero_of_join (B : Finset V) (hle : A.card ≤ Aᶜ.card)
    (hAB : Disjoint A B) (hB : B.Nonempty) (hC : (A ∪ B)ᶜ.Nonempty)
    (h : ∀ i ∈ A, ∀ j ∉ A, G.Adj i j) (hBC : ∀ i ∈ B, ∀ j ∈ (A ∪ B)ᶜ, ¬G.Adj i j) :
    IsLeast G.lapEigenvaluesSumZero A.card := by
  refine ⟨?_, fun μ hμ => G.card_le_of_mem_lapEigenvaluesSumZero A hle h hμ⟩
  set C := (A ∪ B)ᶜ with hCdef
  have mC : ∀ i, i ∈ C ↔ i ∉ A ∧ i ∉ B := fun i => by simp [hCdef]
  have dB : ∀ i ∈ B, i ∉ A := fun i hi ha => Finset.disjoint_left.1 hAB ha hi
  let v : V → ℝ := fun i => if i ∈ B then (C.card : ℝ) else if i ∈ C then -B.card else 0
  have vB : ∀ i ∈ B, v i = C.card := fun i hi => by simp [v, hi]
  have vC : ∀ i ∈ C, v i = -B.card := fun i hi => by simp [v, ((mC i).1 hi).2, hi]
  have vA : ∀ i ∈ A, v i = 0 := fun i hi => by
    have h1 : i ∉ B := fun hb => dB i hb hi
    have h2 : i ∉ C := fun hc => ((mC i).1 hc).1 hi
    simp [v, h1, h2]
  have s0 : ∑ i, v i = 0 := by
    have h1 : ∀ i, v i = (if i ∈ B then (C.card : ℝ) else 0) + if i ∈ C then -(B.card : ℝ) else 0
        := by
      intro i
      by_cases hi : i ∈ B
      · have : i ∉ C := fun hc => ((mC i).1 hc).2 hi
        simp [v, hi, this]
      · simp [v, hi]
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter,
      univ_inter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  refine ⟨v, ?_, s0, ?_⟩
  · obtain ⟨b, hb⟩ := hB
    refine Function.ne_iff.2 ⟨b, ?_⟩
    rw [vB b hb]
    simpa using hC.card_pos.ne'
  · funext i
    rw [lapMatrix_mulVec_eq_sum, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ A
    · have h1 : ∀ j, (if G.Adj i j then v i - v j else 0) = -v j := fun j => by
        by_cases hj : j ∈ A
        · simp [vA j hj, vA i hi]
        · simp [h i hi j hj, vA i hi]
      rw [sum_congr rfl fun j _ => h1 j, sum_neg_distrib, s0, vA i hi, neg_zero, mul_zero]
    · have h1 : ∀ j, (if G.Adj i j then v i - v j else 0) = if j ∈ A then v i else 0 := fun j => by
        by_cases hj : j ∈ A
        · simp [hj, (h j hj i hi).symm, vA j hj]
        · rw [ite_eq_right hj]
          by_cases hb : i ∈ B <;> by_cases hb' : j ∈ B
          · simp [vB i hb, vB j hb']
          · rw [ite_eq_right (hBC i hb j ((mC j).2 ⟨hj, hb'⟩))]
          · rw [ite_eq_right fun e => hBC j hb' i ((mC i).2 ⟨hi, hb⟩) e.symm]
          · simp [vC i ((mC i).2 ⟨hi, hb⟩), vC j ((mC j).2 ⟨hj, hb'⟩)]
      rw [sum_congr rfl fun j _ => h1 j, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

/-- The second smallest Laplacian eigenvalue of a complete multipartite graph with parts of two
vertices. -/
theorem isLeast_lapEigenvaluesSumZero_of_twin (τ : V → V) (h1 : ∀ i, τ i ≠ i) (h2 : ∀ i, τ (τ i) =
    i)
    (h : ∀ i j, G.Adj i j ↔ j ≠ i ∧ j ≠ τ i) [Nonempty V] :
    IsLeast G.lapEigenvaluesSumZero ((Fintype.card V : ℝ) - 2) := by
  have key : ∀ (v : V → ℝ), ∑ i, v i = 0 → ∀ i,
      (G.lapMatrix ℝ *ᵥ v) i = ((Fintype.card V : ℝ) - 1) * v i + v (τ i) := by
    intro v h0 i
    rw [lapMatrix_mulVec_eq_sum]
    have h3 : ∀ j, (if G.Adj i j then v i - v j else 0) =
        (v i - v j) - if j = τ i then v i - v (τ i) else 0 := fun j => by
      by_cases hj : j = τ i
      · simp [h, hj]
      · by_cases hk : j = i
        · simp [hk, (h1 i).symm]
        · simp [h, hj, hk]
    rw [sum_congr rfl fun j _ => h3 j, sum_sub_distrib, sum_sub_distrib, h0, sum_const, card_univ,
      nsmul_eq_mul, sum_ite_eq' univ (τ i)]
    simp only [mem_univ, ite_true]
    ring
  constructor
  · obtain ⟨a⟩ := ‹Nonempty V›
    let v : V → ℝ := fun i => (if i = a then 1 else 0) - if i = τ a then 1 else 0
    have s0 : ∑ i, v i = 0 := by simp [v]
    refine ⟨v, Function.ne_iff.2 ⟨a, by simp [v, (h1 a).symm]⟩, s0, ?_⟩
    funext i
    rw [key v s0 i, Pi.smul_apply, smul_eq_mul]
    have h4 : v (τ i) = -v i := by
      have e1 : τ i = a ↔ i = τ a := ⟨fun e => by rw [← e, h2], fun e => by rw [e, h2]⟩
      have e2 : τ i = τ a ↔ i = a := ⟨fun e => by rw [← h2 i, e, h2], fun e => by rw [e]⟩
      simp only [v, e1, e2]; ring
    rw [h4]; ring
  · rintro μ ⟨v, hv, h0, he⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have e1 := congrFun he i
    have e2 := congrFun he (τ i)
    rw [key v h0, Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [h2] at e2
    have hi' : v i ≠ 0 := hi
    have e3 : (μ - Fintype.card V + 1) ^ 2 = 1 := by
      have : ((μ - Fintype.card V + 1) ^ 2 - 1) * v i = 0 := by linear_combination (-(μ -
          Fintype.card V + 1)) * e1 - e2
      rcases mul_eq_zero.1 this with h5 | h5
      · linarith
      · exact absurd h5 hi'
    nlinarith

end SimpleGraph

namespace CayleyDickson

namespace Tower

variable {k : ℕ}

theorem xor_twin_twin (a c : BitVec k) : (a ^^^ c) ^^^ c = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- `true` when the indices `i` and `x` are joined under the label `s`, away from the
coincidences `x = i` and `x = i ^^^ s`. -/
def crossMis (k : ℕ) (s i x : BitVec k) : Bool := misaligned k i (i ^^^ s) x

theorem crossMis_twin (s i x : BitVec k) : crossMis k s i (x ^^^ s) = crossMis k s i x := by
  have h : x ^^^ s = partner i (i ^^^ s) x := by
    unfold partner
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc i i s, BitVec.xor_self, BitVec.zero_xor]
  unfold crossMis
  rw [h, misaligned_partner]

theorem crossMis_twin_left (s i x : BitVec k) : crossMis k s (i ^^^ s) x = crossMis k s i x := by
  unfold crossMis
  rw [xor_twin_twin i s, misaligned_comm]

/-- The coincidences at which the relation holds for every label `s ≠ 0`. -/
def CrossSpecial (s i x : BitVec k) : Prop :=
  i = 0#k ∨ i = s ∨ x = 0#k ∨ x = s ∨ x = i ∨ x = i ^^^ s

instance (s i x : BitVec k) : Decidable (CrossSpecial s i x) := by
  unfold CrossSpecial; infer_instance

theorem crossSpecial_of_left {s i : BitVec k} (h : i = 0#k ∨ i = s) (x : BitVec k) :
    CrossSpecial s i x := h.imp id Or.inl

theorem crossMis_zero_left {s : BitVec k} (hs : s ≠ 0#k) (x : BitVec k) :
    crossMis k s 0#k x = true := by
  have hp : partner 0#k s x = s ^^^ x := by simp [partner, BitVec.xor_comm]
  unfold crossMis misaligned
  rw [BitVec.zero_xor, hp, negSign_xor_right]
  simp only [negSign_zero_left, ne_eq, hs, not_false_eq_true, decide_true]
  cases negSign k s x <;> rfl

theorem crossMis_of_special {s i x : BitVec k} (hs : s ≠ 0#k) (h : CrossSpecial s i x) :
    crossMis k s i x = true := by
  by_cases h0 : i = 0#k
  · rw [h0, crossMis_zero_left hs]
  by_cases h1 : i = s
  · rw [← crossMis_twin_left, h1, BitVec.xor_self, crossMis_zero_left hs]
  have h2 : i ^^^ s ≠ 0#k := fun e => h1 (BitVec.xor_eq_zero_iff.1 e)
  have h3 : i ≠ i ^^^ s := fun e => hs ((self_eq_xor_left_iff i s).1 e)
  refine (misaligned_special h0 h2 h3 ?_).1
  have h4 : i ^^^ (i ^^^ s) = s := by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [h4]
  rcases h with h | h | h | h | h | h
  · exact absurd h h0
  · exact absurd h h1
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem setWidth_cons (b : Bool) (a : BitVec k) : (BitVec.cons b a).setWidth k = a := by
  cases b
  · simp
  · simp

theorem cons_xor_cons (I J : Bool) (a b : BitVec k) :
    BitVec.cons I a ^^^ BitVec.cons J b = BitVec.cons (I ^^ J) (a ^^^ b) := by simp

/-- A label with top bit `0` keeps the relation of the low parts. -/
theorem crossMis_cons_false (I X : Bool) (s a y : BitVec k) :
    crossMis (k + 1) (BitVec.cons false s) (BitVec.cons I a) (BitVec.cons X y) =
      crossMis k s a y := by
  unfold crossMis
  rw [cons_xor_cons, Bool.xor_false, misaligned_cons_same]

/-- A label with top bit `1` and low part `0` joins every pair of indices. -/
theorem crossMis_cons_true_zero (I X : Bool) (a y : BitVec k) :
    crossMis (k + 1) (BitVec.cons true 0#k) (BitVec.cons I a) (BitVec.cons X y) = true := by
  have base : ∀ b z : BitVec k,
      crossMis (k + 1) (BitVec.cons true 0#k) (BitVec.cons false b) (BitVec.cons false z) = true
          := by
    intro b z
    unfold crossMis
    rw [cons_xor_cons, Bool.false_xor]
    exact misaligned_cons_degenerate (Or.inr (Or.inr (BitVec.xor_zero).symm)) z
  have hx : ∀ b z : BitVec k,
      crossMis (k + 1) (BitVec.cons true 0#k) (BitVec.cons false b) (BitVec.cons X z) = true := by
    intro b z
    cases X
    · exact base b z
    · rw [← crossMis_twin, cons_xor_cons, Bool.xor_self]
      exact base b _
  cases I
  · exact hx a y
  · rw [← crossMis_twin_left, cons_xor_cons, Bool.xor_self]
    exact hx _ y

/-- A label with top bit `1` and low part `r ≠ 0` holds at the coincidences modulo `r` and
reverses the relation of the low parts elsewhere. -/
theorem crossMis_cons_true (I X : Bool) {r : BitVec k} (hr : r ≠ 0#k) (a y : BitVec k) :
    crossMis (k + 1) (BitVec.cons true r) (BitVec.cons I a) (BitVec.cons X y) =
      if CrossSpecial r a y then true else !crossMis k r a y := by
  have base : ∀ b z : BitVec k,
      crossMis (k + 1) (BitVec.cons true r) (BitVec.cons false b) (BitVec.cons false z) =
        if CrossSpecial r b z then true else !crossMis k r b z := by
    intro b z
    have hb : b ^^^ (b ^^^ r) = r := by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have e0 : b ^^^ r = 0#k ↔ b = r := BitVec.xor_eq_zero_iff
    have e1 : b = b ^^^ r ↔ r = 0#k := self_eq_xor_left_iff b r
    unfold crossMis
    rw [cons_xor_cons, Bool.false_xor]
    by_cases h0 : b = 0#k ∨ b ^^^ r = 0#k
    · rw [misaligned_cons_degenerate (h0.imp id Or.inl), ite_eq_left]
      exact h0.elim Or.inl fun h => Or.inr (Or.inl (e0.1 h))
    · obtain ⟨h1, h2⟩ := not_or.1 h0
      split
      · rename_i h
        refine (misaligned_special h1 h2 (fun e => hr (e1.1 e)) ?_).2
        rw [hb]
        rcases h with h | h | h | h | h | h
        · exact absurd h h1
        · exact absurd (e0.2 h) h2
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rename_i h
        simp only [CrossSpecial, not_or] at h
        exact misaligned_cons_mixed h1 h2 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
          (by rw [hb]; exact h.2.2.2.1)
  have sx : ∀ b z : BitVec k, CrossSpecial r b (z ^^^ r) ↔ CrossSpecial r b z := by
    intro b z
    have h1 : z ^^^ r = 0#k ↔ z = r := BitVec.xor_eq_zero_iff
    have h2 : z ^^^ r = r ↔ z = 0#k := xor_right_eq_self_iff
    have h3 : z ^^^ r = b ↔ z = b ^^^ r :=
      ⟨fun e => by rw [← e, xor_twin_twin], fun e => by rw [e, xor_twin_twin]⟩
    have h4 : z ^^^ r = b ^^^ r ↔ z = b := by rw [BitVec.xor_left_inj]
    unfold CrossSpecial
    rw [h1, h2, h3, h4]
    tauto
  have si : ∀ b z : BitVec k, CrossSpecial r (b ^^^ r) z ↔ CrossSpecial r b z := by
    intro b z
    have h1 : b ^^^ r = 0#k ↔ b = r := BitVec.xor_eq_zero_iff
    have h2 : b ^^^ r = r ↔ b = 0#k := xor_right_eq_self_iff
    unfold CrossSpecial
    rw [h1, h2, xor_twin_twin]
    tauto
  have hx : ∀ b z : BitVec k,
      crossMis (k + 1) (BitVec.cons true r) (BitVec.cons false b) (BitVec.cons X z) =
        if CrossSpecial r b z then true else !crossMis k r b z := by
    intro b z
    cases X
    · exact base b z
    · rw [← crossMis_twin, cons_xor_cons, Bool.xor_self, base, crossMis_twin]
      simp only [sx]
  cases I
  · exact hx a y
  · rw [← crossMis_twin_left, cons_xor_cons, Bool.xor_self, hx, crossMis_twin_left]
    simp only [si]

/-- The relation is symmetric in the two indices. -/
theorem crossMis_comm {s : BitVec k} (hs : s ≠ 0#k) (i x : BitVec k) :
    crossMis k s i x = crossMis k s x i := by
  by_cases h : CrossSpecial s i x
  · have h' : CrossSpecial s x i := by
      have e : x = i ^^^ s ↔ i = x ^^^ s :=
        ⟨fun e => by rw [e, xor_twin_twin], fun e => by rw [e, xor_twin_twin]⟩
      unfold CrossSpecial at h ⊢
      rw [e, eq_comm (a := x) (b := i)] at h
      tauto
    rw [crossMis_of_special hs h, crossMis_of_special hs h']
  · simp only [CrossSpecial, not_or] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have p1 : partner i (i ^^^ s) x = x ^^^ s := by
      unfold partner
      rw [BitVec.xor_assoc, ← BitVec.xor_assoc i i s, BitVec.xor_self, BitVec.zero_xor]
    have p2 : partner x (x ^^^ s) i = i ^^^ s := by
      unfold partner
      rw [BitVec.xor_assoc, ← BitVec.xor_assoc x x s, BitVec.xor_self, BitVec.zero_xor]
    have i0 : i ^^^ s ≠ 0#k := fun e => h2 (BitVec.xor_eq_zero_iff.1 e)
    have x0 : x ^^^ s ≠ 0#k := fun e => h4 (BitVec.xor_eq_zero_iff.1 e)
    have a1 : i ≠ x ^^^ s := fun e => h6 (by rw [e, xor_twin_twin])
    have a2 : i ^^^ s ≠ x ^^^ s := fun e => h5 ((BitVec.xor_left_inj s).1 e).symm
    unfold crossMis misaligned
    rw [p1, p2, negSign_swap k i x h1 h3 (Ne.symm h5), negSign_swap k i (x ^^^ s) h1 x0 a1,
      negSign_swap k (i ^^^ s) x i0 h3 (Ne.symm h6), negSign_swap k (i ^^^ s) (x ^^^ s) i0 x0 a2]
    cases negSign k i x <;> cases negSign k i (x ^^^ s) <;> cases negSign k (i ^^^ s) x <;>
      cases negSign k (i ^^^ s) (x ^^^ s) <;> rfl

/-- Leading zeros of the label leave the relation of the low parts. -/
theorem crossMis_setWidth (m : ℕ) (s : BitVec m) : ∀ (t : ℕ) (i x : BitVec (m + t)),
    crossMis (m + t) (s.setWidth (m + t)) i x = crossMis m s (i.setWidth m) (x.setWidth m)
  | 0, i, x => by simp
  | t + 1, i, x => by
    have hs : s.setWidth (m + (t + 1)) = BitVec.cons false (s.setWidth (m + t)) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : s.toNat < 2 ^ m := s.isLt
      have h2 : 2 ^ m ≤ 2 ^ (m + t) := Nat.pow_le_pow_right two_pos (by omega)
      have h3 : 2 ^ m ≤ 2 ^ (m + (t + 1)) := Nat.pow_le_pow_right two_pos (by omega)
      simp [BitVec.toNat_cons, Nat.mod_eq_of_lt (h1.trans_le h2), Nat.mod_eq_of_lt (h1.trans_le h3)]
    have hi : ∀ z : BitVec (m + (t + 1)), (z.setWidth (m + t)).setWidth m = z.setWidth m := fun z =>
      BitVec.setWidth_setWidth_of_le z (by omega)
    have e := crossMis_cons_false i.msb x.msb (s.setWidth (m + t)) (i.setWidth (m + t))
        (x.setWidth (m + t))
    rw [crossMis_setWidth m s t, hi, hi] at e
    have ci : BitVec.cons i.msb (i.setWidth (m + t)) = i := BitVec.cons_msb_setWidth i
    have cx : BitVec.cons x.msb (x.setWidth (m + t)) = x := BitVec.cons_msb_setWidth x
    rw [ci, cx, ← hs] at e
    exact e

/-- Every label `s ≠ 0` is a run of zeros, a one and a low part. -/
theorem exists_leading_one : ∀ (w : ℕ) (s : BitVec w), s ≠ 0#w →
    ∃ (p t : ℕ) (h : p + 1 + t = w) (r : BitVec p), s = ((BitVec.cons true r).setWidth (p + 1 +
        t)).cast h
  | 0, s, h => absurd (Subsingleton.elim s 0#0) h
  | w + 1, s, h => by
    cases hm : s.msb
    · have hl : s.setWidth w ≠ 0#w := fun e => h (by
        rw [← BitVec.cons_msb_setWidth s, hm, e]; simp)
      obtain ⟨p, t, rfl, r, hr⟩ := exists_leading_one w _ hl
      refine ⟨p, t + 1, rfl, r, ?_⟩
      rw [← BitVec.cons_msb_setWidth s, hm, hr]
      apply BitVec.eq_of_toNat_eq
      have h1 := (BitVec.cons true r).isLt
      have h2 : 2 ^ (p + 1) ≤ 2 ^ (p + 1 + t) := Nat.pow_le_pow_right two_pos (by omega)
      have h3 : 2 ^ (p + 1) ≤ 2 ^ (p + 1 + (t + 1)) := Nat.pow_le_pow_right two_pos (by omega)
      rw [BitVec.toNat_cons, BitVec.toNat_cast, BitVec.toNat_cast, BitVec.toNat_setWidth,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (h1.trans_le h2), Nat.mod_eq_of_lt (h1.trans_le h3)]
      simp
    · refine ⟨w, 0, rfl, s.setWidth w, ?_⟩
      have := BitVec.cons_msb_setWidth s
      rw [hm] at this
      simp [this]

/-! ### The graph of one label -/

/-- The indices of the graph of the label `s`. -/
abbrev CrossVertex (s : BitVec k) := {i : BitVec k // i ≠ 0#k ∧ i ≠ s}

/-- Two indices are joined when they differ, differ modulo `s`, and `crossMis` holds. -/
def crossGraph (s : BitVec k) : SimpleGraph (CrossVertex s) where
  Adj i x := x.1 ≠ i.1 ∧ x.1 ≠ i.1 ^^^ s ∧ crossMis k s i.1 x.1 = true
  symm := ⟨fun i x h => by
    obtain ⟨h1, h2, h3⟩ := h
    have hs : s ≠ 0#k := by
      rintro rfl
      unfold crossMis misaligned at h3
      rw [BitVec.xor_zero] at h3
      revert h3
      cases negSign k i.1 x.1 <;> cases negSign k i.1 (partner i.1 i.1 x.1) <;> decide
    exact ⟨h1.symm, fun e => h2 (by rw [e, xor_twin_twin]), by rw [← crossMis_comm hs]; exact h3⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (s : BitVec k) : DecidableRel (crossGraph s).Adj := fun i x =>
  inferInstanceAs (Decidable (x.1 ≠ i.1 ∧ x.1 ≠ i.1 ^^^ s ∧ crossMis k s i.1 x.1 = true))

theorem crossGraph_adj {s : BitVec k} {i x : CrossVertex s} :
    (crossGraph s).Adj i x ↔ x.1 ≠ i.1 ∧ x.1 ≠ i.1 ^^^ s ∧ crossMis k s i.1 x.1 = true := Iff.rfl

/-- The diagonal two-term element `e (0 i) ± e (1 (i ^^^ s))` of level `k + 1`. -/
def crossElt (s : BitVec k) (d : Bool) (i : BitVec k) : Tower ℝ (k + 1) :=
  e ℝ (k + 1) (BitVec.cons false i) +
    if d then -e ℝ (k + 1) (BitVec.cons true (i ^^^ s)) else e ℝ (k + 1) (BitVec.cons true (i ^^^
        s))

/-- Two indices are joined exactly when two of their diagonal elements have product zero. -/
theorem crossGraph_adj_iff_mul_eq_zero {s : BitVec k} (hs : s ≠ 0#k) (i x : CrossVertex s) :
    (crossGraph s).Adj i x ↔ ∃ c d : Bool, crossElt s c i.1 * crossElt s d x.1 = 0 := by
  obtain ⟨i, hi0, his⟩ := i
  obtain ⟨x, hx0, hxs⟩ := x
  rw [crossGraph_adj]
  have h1 : (x ≠ i ∧ x ≠ i ^^^ s ∧ crossMis k s i x = true) ↔
      crossMis (k + 1) (BitVec.cons true s) (BitVec.cons false i) (BitVec.cons false x) = false :=
          by
    rw [crossMis_cons_true false false hs]
    have h2 : CrossSpecial s i x ↔ x = i ∨ x = i ^^^ s := by simp [CrossSpecial, hi0, his, hx0, hxs]
    by_cases h3 : x = i ∨ x = i ^^^ s
    · rw [ite_eq_left (h2.2 h3)]
      simp only [Bool.true_eq_false, iff_false]
      rintro ⟨a, b, -⟩
      exact h3.elim a b
    · rw [ite_eq_right (mt h2.1 h3)]
      obtain ⟨a, b⟩ := not_or.1 h3
      simp [a, b]
  have p1 : partner (BitVec.cons false i) (BitVec.cons true (i ^^^ s)) (BitVec.cons false x) =
      BitVec.cons true (x ^^^ s) := by
    rw [partner_cons]
    unfold partner
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc i i s, BitVec.xor_self, BitVec.zero_xor]
    rfl
  have e1 : BitVec.cons true (i ^^^ s) ^^^ BitVec.cons true (x ^^^ s) =
      BitVec.cons false i ^^^ BitVec.cons false x := by
    rw [cons_xor_cons, cons_xor_cons, Bool.xor_self, Bool.xor_self, BitVec.xor_comm x s,
      ← BitVec.xor_assoc, xor_twin_twin]
  have e2 : BitVec.cons true (i ^^^ s) ^^^ BitVec.cons false x =
      BitVec.cons false i ^^^ BitVec.cons true (x ^^^ s) := by
    rw [cons_xor_cons, cons_xor_cons, BitVec.xor_assoc, BitVec.xor_comm s x]
    rfl
  have ne : BitVec.cons false i ^^^ BitVec.cons true (x ^^^ s) ≠
      BitVec.cons false i ^^^ BitVec.cons false x := by
    rw [cons_xor_cons, cons_xor_cons]
    intro h
    simpa using congrArg BitVec.msb h
  rw [h1]
  unfold crossMis misaligned
  rw [cons_xor_cons, Bool.false_xor, p1]
  unfold crossElt
  generalize BitVec.cons false i = I at *
  generalize BitVec.cons true (i ^^^ s) = I' at *
  generalize BitVec.cons false x = X at *
  generalize BitVec.cons true (x ^^^ s) = X' at *
  have m1 := e_mul_e (R := ℝ) (k + 1) I X
  have m2 := e_mul_e (R := ℝ) (k + 1) I X'
  have m3 := e_mul_e (R := ℝ) (k + 1) I' X
  have m4 := e_mul_e (R := ℝ) (k + 1) I' X'
  rw [e2] at m3
  rw [e1] at m4
  generalize I ^^^ X = P at *
  generalize I ^^^ X' = Q at *
  have f1 : (basis ℝ (k + 1)).repr (e ℝ (k + 1) P) P = 1 := by
    rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have f2 : (basis ℝ (k + 1)).repr (e ℝ (k + 1) P) Q = 0 := by
    rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne ne]
  have f3 : (basis ℝ (k + 1)).repr (e ℝ (k + 1) Q) P = 0 := by
    rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne ne.symm]
  have f4 : (basis ℝ (k + 1)).repr (e ℝ (k + 1) Q) Q = 1 := by
    rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  constructor
  · intro h
    refine ⟨!(negSign (k + 1) I X ^^ negSign (k + 1) I' X'), false, ?_⟩
    revert h m1 m2 m3 m4
    cases negSign (k + 1) I X <;> cases negSign (k + 1) I X' <;> cases negSign (k + 1) I' X <;>
      cases negSign (k + 1) I' X' <;> intro m1 m2 m3 m4 h <;>
      simp only [Bool.xor_self, Bool.xor_true, Bool.xor_false,
        Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false]
        at h m1 m2 m3 m4 ⊢ <;>
      rw [mul_add, add_mul, add_mul] <;> simp only [neg_mul, m1, m2, m3, m4] <;> abel
  · rintro ⟨c, d, h⟩
    have g1 := congrArg (fun z => (basis ℝ (k + 1)).repr z P) h
    have g2 := congrArg (fun z => (basis ℝ (k + 1)).repr z Q) h
    revert g1 g2 m1 m2 m3 m4
    cases negSign (k + 1) I X <;> cases negSign (k + 1) I X' <;> cases negSign (k + 1) I' X <;>
      cases negSign (k + 1) I' X' <;> cases c <;> cases d <;> intro m1 m2 m3 m4 g1 g2 <;>
      first
      | rfl
      | (exfalso
         simp only [Bool.false_eq_true, ite_true, ite_false, mul_add, add_mul, neg_mul, mul_neg,
           neg_neg, m1, m2, m3, m4, map_add, map_neg, map_zero, add_apply,
           neg_apply, zero_apply, f1, f2, f3, f4] at g1 g2
         first
         | (norm_num at g1; done)
         | (norm_num at g2))

/-- Counting indices through the vertex type is counting in `BitVec k` away from `0` and `s`. -/
theorem card_filter_crossVertex (s : BitVec k) (q : BitVec k → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i : CrossVertex s => q i.1).card =
      (Finset.univ.filter fun x : BitVec k => (x ≠ 0#k ∧ x ≠ s) ∧ q x).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- A set of indices that holds `0` and `s` has two elements fewer on the vertices. -/
theorem card_filter_crossVertex_add_two {s : BitVec k} (hs : s ≠ 0#k) (q : BitVec k → Prop)
    [DecidablePred q] (h0 : q 0#k) (h1 : q s) :
    (Finset.univ.filter fun i : CrossVertex s => q i.1).card + 2 = (Finset.univ.filter q).card := by
  have h : Finset.univ.filter q = insert 0#k (insert s
      (Finset.univ.filter fun x : BitVec k => (x ≠ 0#k ∧ x ≠ s) ∧ q x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx
      by_cases a : x = 0#k
      · exact Or.inl a
      · by_cases b : x = s
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr ⟨⟨a, b⟩, hx⟩)
    · rintro (rfl | rfl | ⟨-, hx⟩)
      exacts [h0, h1, hx]
  rw [card_filter_crossVertex, h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · simp
  · simp [hs.symm]

theorem card_crossVertex {s : BitVec k} (hs : s ≠ 0#k) :
    Fintype.card (CrossVertex s) + 2 = 2 ^ k := by
  have h := card_filter_crossVertex_add_two hs (fun _ => True) trivial trivial
  simpa [card_bitVec] using h

/-- An index that is joined to every other one, apart from its twin. -/
theorem exists_hub : ∀ (k : ℕ) (_ : 2 ≤ k) (s : BitVec k), s ≠ 0#k →
    ∃ h, h ≠ 0#k ∧ h ≠ s ∧ ∀ x, crossMis k s h x = true
  | 0, hk, _, _ => absurd hk (by omega)
  | k + 1, hk, s, hs => by
    have cs := BitVec.cons_msb_setWidth s
    have top : BitVec.cons true 0#k ≠ 0#(k + 1) := fun h => by simpa using congrArg BitVec.msb h
    by_cases hr : s.setWidth k = 0#k
    · cases hm : s.msb
      · exact absurd (by rw [← cs, hm, hr]; simp) hs
      · have one : 1#k ≠ 0#k := fun h => by
          have := congrArg BitVec.toNat h
          have h2 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
          simp [Nat.mod_eq_of_lt h2] at this
        refine ⟨BitVec.cons false 1#k, fun h => one ?_, fun h => ?_, fun x => ?_⟩
        · simpa using congrArg (BitVec.setWidth k) h
        · simpa [hm] using congrArg BitVec.msb h
        · rw [← cs, hm, hr, ← BitVec.cons_msb_setWidth x]
          exact crossMis_cons_true_zero _ _ _ _
    · refine ⟨BitVec.cons true 0#k, top, fun h => hr ?_, fun x => ?_⟩
      · rw [← h, setWidth_cons]
      · rw [← cs, ← BitVec.cons_msb_setWidth x]
        cases s.msb
        · rw [crossMis_cons_false, crossMis_zero_left hr]
        · rw [crossMis_cons_true _ _ hr, ite_eq_left (crossSpecial_of_left (Or.inl rfl) _)]

/-- A hub and its twin, as a set of vertices. -/
theorem exists_hub_pair (hk : 3 ≤ k) {s : BitVec k} (hs : s ≠ 0#k) :
    ∃ A : Finset (CrossVertex s), A.card = 2 ∧ 2 ≤ Aᶜ.card ∧
      ∀ i ∈ A, ∀ j ∉ A, (crossGraph s).Adj i j := by
  obtain ⟨h, h0, h1, hx⟩ := exists_hub k (by omega) s hs
  have t0 : h ^^^ s ≠ 0#k := fun e => h1 (BitVec.xor_eq_zero_iff.1 e)
  have t1 : h ^^^ s ≠ s := fun e => h0 (xor_right_eq_self_iff.1 e)
  have t2 : h ≠ h ^^^ s := fun e => hs ((self_eq_xor_left_iff h s).1 e)
  let a : CrossVertex s := ⟨h, h0, h1⟩
  let b : CrossVertex s := ⟨h ^^^ s, t0, t1⟩
  have hab : a ≠ b := fun e => t2 (congrArg Subtype.val e)
  have hc : ({a, b} : Finset (CrossVertex s)).card = 2 := Finset.card_pair hab
  refine ⟨{a, b}, hc, ?_, ?_⟩
  · have h2 := card_crossVertex hs
    have h3 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
    rw [Finset.card_compl, hc]
    omega
  · intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
    have j1 : j.1 ≠ h := fun e => hj.1 (Subtype.ext e)
    have j2 : j.1 ≠ h ^^^ s := fun e => hj.2 (Subtype.ext e)
    rcases hi with rfl | rfl
    · exact ⟨j1, j2, hx _⟩
    · exact ⟨j2, by rw [xor_twin_twin]; exact j1, by rw [crossMis_twin_left]; exact hx _⟩

/-- The greatest Laplacian eigenvalue of every cross-assessor graph is its number of vertices. -/
theorem crossGraph_isGreatest (hk : 3 ≤ k) {s : BitVec k} (hs : s ≠ 0#k) :
    IsGreatest (crossGraph s).lapEigenvalues ((2 : ℝ) ^ k - 2) := by
  obtain ⟨A, h1, h2, h3⟩ := exists_hub_pair hk hs
  have h := (crossGraph s).isGreatest_lapEigenvalues_of_join A (Finset.card_pos.1 (by omega))
    (Finset.card_pos.1 (by omega)) h3
  have hc : (Fintype.card (CrossVertex s) : ℝ) = 2 ^ k - 2 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_crossVertex hs
  rwa [hc] at h

/-- On the vectors of sum zero no cross-assessor graph has a Laplacian eigenvalue below `2`. -/
theorem two_le_of_crossGraph_eigenvalue (hk : 3 ≤ k) {s : BitVec k} (hs : s ≠ 0#k) {μ : ℝ}
    (hμ : μ ∈ (crossGraph s).lapEigenvaluesSumZero) : 2 ≤ μ := by
  obtain ⟨A, h1, h2, h3⟩ := exists_hub_pair hk hs
  have h := (crossGraph s).card_le_of_mem_lapEigenvaluesSumZero A (by omega) h3 hμ
  rw [h1] at h
  exact_mod_cast h

/-- When `crossMis` holds throughout, the graph is complete multipartite with parts `{i, i ^^^
s}` and its second smallest Laplacian eigenvalue is two below the number of vertices. -/
theorem crossGraph_isLeast_of_multipartite (hk : 2 ≤ k) {s : BitVec k} (hs : s ≠ 0#k)
    (h : ∀ i x, crossMis k s i x = true) :
    IsLeast (crossGraph s).lapEigenvaluesSumZero ((2 : ℝ) ^ k - 4) := by
  obtain ⟨a, a0, a1, -⟩ := exists_hub k hk s hs
  have : Nonempty (CrossVertex s) := ⟨⟨a, a0, a1⟩⟩
  have t := (crossGraph s).isLeast_lapEigenvaluesSumZero_of_twin
    (fun i => ⟨i.1 ^^^ s, fun e => i.2.2 (BitVec.xor_eq_zero_iff.1 e),
      fun e => i.2.1 (xor_right_eq_self_iff.1 e)⟩)
    (fun i e => hs ((self_eq_xor_left_iff i.1 s).1 (congrArg Subtype.val e).symm))
    (fun i => Subtype.ext (xor_twin_twin i.1 s))
    (fun i j => by
      rw [crossGraph_adj]
      simp only [h, and_true, ne_eq, Subtype.ext_iff])
  have hc : (Fintype.card (CrossVertex s) : ℝ) = 2 ^ k - 2 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_crossVertex hs
  rw [hc] at t
  convert t using 1
  ring

/-! ### Labels by their leading one -/

/-- The label of `t` zeros, a one and the low part `r`. -/
def leadLabel {p : ℕ} (t : ℕ) (r : BitVec p) : BitVec (p + 1 + t) :=
  (BitVec.cons true r).setWidth (p + 1 + t)

/-- The low `p` bits of an index. -/
def labelLow (p t : ℕ) (x : BitVec (p + 1 + t)) : BitVec p := x.setWidth p

variable {p t : ℕ}

theorem labelLow_eq (x : BitVec (p + 1 + t)) :
    labelLow p t x = (x.setWidth (p + 1)).setWidth p :=
  (BitVec.setWidth_setWidth_of_le x (by omega)).symm

theorem labelLow_zero : labelLow p t 0#(p + 1 + t) = 0#p := by simp [labelLow]

theorem labelLow_xor (x y : BitVec (p + 1 + t)) :
    labelLow p t (x ^^^ y) = labelLow p t x ^^^ labelLow p t y := BitVec.setWidth_xor

theorem labelLow_leadLabel (r : BitVec p) : labelLow p t (leadLabel t r) = r := by
  have h : ((BitVec.cons true r).setWidth (p + 1 + t)).setWidth (p + 1) = BitVec.cons true r := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  rw [labelLow_eq, leadLabel, h, setWidth_cons]

theorem labelLow_setWidth (c : BitVec p) : labelLow p t (c.setWidth (p + 1 + t)) = c := by
  rw [labelLow, BitVec.setWidth_setWidth_of_le _ (by omega)]
  simp

theorem leadLabel_ne_zero (r : BitVec p) : leadLabel t r ≠ 0#(p + 1 + t) := by
  intro h
  have h1 := congrArg (BitVec.setWidth (p + 1)) h
  rw [leadLabel, BitVec.setWidth_setWidth_of_le _ (by omega)] at h1
  have h2 := congrArg BitVec.msb h1
  simp at h2

theorem crossMis_leadLabel {r : BitVec p} (hr : r ≠ 0#p) (i x : BitVec (p + 1 + t)) :
    crossMis (p + 1 + t) (leadLabel t r) i x =
      if CrossSpecial r (labelLow p t i) (labelLow p t x) then true
      else !crossMis p r (labelLow p t i) (labelLow p t x) := by
  rw [leadLabel, crossMis_setWidth, labelLow_eq, labelLow_eq, ← crossMis_cons_true (i.setWidth (p +
      1)).msb
    (x.setWidth (p + 1)).msb hr, BitVec.cons_msb_setWidth, BitVec.cons_msb_setWidth]

/-- A label with one nonzero bit gives a complete multipartite graph. -/
theorem crossMis_leadLabel_zero (i x : BitVec (p + 1 + t)) :
    crossMis (p + 1 + t) (leadLabel t 0#p) i x = true := by
  rw [leadLabel, crossMis_setWidth, ← BitVec.cons_msb_setWidth (i.setWidth (p + 1)),
    ← BitVec.cons_msb_setWidth (x.setWidth (p + 1))]
  exact crossMis_cons_true_zero _ _ _ _

/-- A label below `8` gives a complete multipartite graph. -/
theorem crossMis_leadLabel_of_le (hp : p ≤ 2) (r : BitVec p) (i x : BitVec (p + 1 + t)) :
    crossMis (p + 1 + t) (leadLabel t r) i x = true := by
  by_cases hr : r = 0#p
  · rw [hr, crossMis_leadLabel_zero]
  · rw [crossMis_leadLabel hr, ite_eq_left]
    have key : ∀ (p : ℕ) (_ : p ≤ 2) (r a b : BitVec p), r ≠ 0#p → CrossSpecial r a b := by
      intro p hp
      interval_cases p <;> decide
    exact key p hp r _ _ hr

theorem card_setWidth_eq (m : ℕ) (a : BitVec m) : ∀ n : ℕ,
    (Finset.univ.filter fun x : BitVec (m + n) => x.setWidth m = a).card = 2 ^ n
  | 0 => by
    have : (Finset.univ.filter fun x : BitVec (m + 0) => x.setWidth m = a) = {a} := by
      ext x
      simp
    rw [this]
    simp
  | n + 1 => by
    have h := card_filter_cons (k := m + n) fun x => !decide (x.setWidth m = a)
    have h1 : ∀ (b : Bool) (y : BitVec (m + n)), (BitVec.cons b y).setWidth m = y.setWidth m :=
        fun b y => by
      have := BitVec.setWidth_setWidth_of_le (BitVec.cons b y) (show m ≤ m + n by omega)
      rw [← this]
      simp
    simp only [h1, Bool.not_eq_false', decide_eq_true_eq] at h
    rw [card_setWidth_eq m a n] at h
    rw [pow_succ, mul_two]
    exact h

theorem card_labelLow (a : BitVec p) :
    (Finset.univ.filter fun x : BitVec (p + 1 + t) => labelLow p t x = a).card = 2 ^ (t + 1) := by
  have key : ∀ w, w = p + (t + 1) →
      (Finset.univ.filter fun x : BitVec w => x.setWidth p = a).card = 2 ^ (t + 1) := by
    rintro w rfl
    exact card_setWidth_eq p a (t + 1)
  exact key _ (by omega)

/-- The indices whose low part is `c` or `c ^^^ r`. -/
def lowClass (t : ℕ) (r c : BitVec p) : Finset (BitVec (p + 1 + t)) :=
  Finset.univ.filter fun x => labelLow p t x = c ∨ labelLow p t x = c ^^^ r

theorem mem_lowClass {r c : BitVec p} {x : BitVec (p + 1 + t)} :
    x ∈ lowClass t r c ↔ labelLow p t x = c ∨ labelLow p t x = c ^^^ r := by simp [lowClass]

theorem card_lowClass {r : BitVec p} (hr : r ≠ 0#p) (c : BitVec p) :
    (lowClass t r c).card = 2 ^ (t + 2) := by
  unfold lowClass
  rw [Finset.filter_or, Finset.card_union_of_disjoint, card_labelLow, card_labelLow]
  · ring
  · rw [Finset.disjoint_filter]
    exact fun x _ h1 h2 => hr ((self_eq_xor_left_iff c r).1 (h1.symm.trans h2))

theorem card_lowClass_union {r c : BitVec p} (hr : r ≠ 0#p) (h0 : c ≠ 0#p) (h1 : c ≠ r) :
    (lowClass t r 0#p ∪ lowClass t r c).card = 2 ^ (t + 3) := by
  rw [Finset.card_union_of_disjoint, card_lowClass hr, card_lowClass hr]
  · ring
  · rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_lowClass] at hx hy
    rw [BitVec.zero_xor] at hx
    have h2 : c ^^^ r ≠ 0#p := fun e => h1 (BitVec.xor_eq_zero_iff.1 e)
    have h3 : c ^^^ r ≠ r := fun e => h0 (xor_right_eq_self_iff.1 e)
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx] at hy
    exacts [h0 hy.symm, h2 hy.symm, h1 hy.symm, h3 hy.symm]

/-- A low part outside `{0, r}` gives a vertex. -/
def liftVertex (t : ℕ) {r c : BitVec p} (h0 : c ≠ 0#p) (h1 : c ≠ r) : CrossVertex (leadLabel t r) :=
  ⟨c.setWidth (p + 1 + t), fun e => h0 (by rw [← labelLow_setWidth (t := t) c, e, labelLow_zero]),
    fun e => h1 (by rw [← labelLow_setWidth (t := t) c, e, labelLow_leadLabel])⟩

theorem labelLow_liftVertex {r c : BitVec p} (h0 : c ≠ 0#p) (h1 : c ≠ r) :
    labelLow p t (liftVertex t h0 h1).1 = c := labelLow_setWidth c

theorem exists_ne_four (hp : 3 ≤ p) (a b c d : BitVec p) : ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  by_contra h
  push Not at h
  have h1 : (Finset.univ : Finset (BitVec p)) ⊆ {a, b, c, d} := fun x _ => by
    have := h x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h2 := Finset.card_le_card h1
  have h3 : ({a, b, c, d} : Finset (BitVec p)).card ≤ 4 := Finset.card_le_four
  have h4 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right two_pos hp
  rw [Finset.card_univ, card_bitVec] at h2
  omega

/-- Outside the complete multipartite labels the second smallest Laplacian eigenvalue is `2 ^ (t
+ 2) - 2`. -/
theorem crossGraph_isLeast (hp : 3 ≤ p) {r : BitVec p} (hr : r ≠ 0#p) :
    IsLeast (crossGraph (leadLabel t r)).lapEigenvaluesSumZero ((2 : ℝ) ^ (t + 2) - 2) := by
  obtain ⟨g, g0, g1, hg⟩ := exists_hub p (by omega) r hr
  obtain ⟨c, c0, c1, c2, c3⟩ := exists_ne_four hp 0#p r g (g ^^^ r)
  let lo : CrossVertex (leadLabel t r) → BitVec p := fun i => labelLow p t i.1
  let A : Finset (CrossVertex (leadLabel t r)) := Finset.univ.filter fun i => lo i = 0#p ∨ lo i = r
  let B : Finset (CrossVertex (leadLabel t r)) := Finset.univ.filter fun i => lo i = g ∨ lo i = g
      ^^^ r
  have mA : ∀ i, i ∈ A ↔ lo i = 0#p ∨ lo i = r := fun i => by simp [A]
  have mB : ∀ i, i ∈ B ↔ lo i = g ∨ lo i = g ^^^ r := fun i => by simp [B]
  have k2 : g ^^^ r ≠ 0#p := fun e => g1 (BitVec.xor_eq_zero_iff.1 e)
  have k3 : g ^^^ r ≠ r := fun e => g0 (xor_right_eq_self_iff.1 e)
  have cA : A.card + 2 = 2 ^ (t + 2) := by
    have h := card_filter_crossVertex_add_two (leadLabel_ne_zero (t := t) r)
      (fun x => labelLow p t x = 0#p ∨ labelLow p t x = r) (Or.inl labelLow_zero)
      (Or.inr (labelLow_leadLabel r))
    have h2 := card_lowClass (t := t) hr 0#p
    unfold lowClass at h2
    simp only [BitVec.zero_xor] at h2
    rw [h2] at h
    exact h
  have cV := card_crossVertex (leadLabel_ne_zero (t := t) r)
  have cw : 2 ^ (t + 4) ≤ 2 ^ (p + 1 + t) := Nat.pow_le_pow_right two_pos (by omega)
  have e4 : 2 ^ (t + 4) = 4 * 2 ^ (t + 2) := by ring
  have cle : A.card ≤ Aᶜ.card := by
    rw [Finset.card_compl]
    omega
  have h := (crossGraph (leadLabel t r)).isLeast_lapEigenvaluesSumZero_of_join A B cle ?_ ?_ ?_ ?_
      ?_
  · have hc : (A.card : ℝ) = 2 ^ (t + 2) - 2 := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast cA
    rwa [hc] at h
  · rw [Finset.disjoint_left]
    intro i hi hj
    rw [mA] at hi
    rw [mB] at hj
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi] at hj
    exacts [g0 hj.symm, k2 hj.symm, g1 hj.symm, k3 hj.symm]
  · exact ⟨liftVertex t g0 g1, (mB _).2 (Or.inl (labelLow_liftVertex g0 g1))⟩
  · refine ⟨liftVertex t c0 c1, ?_⟩
    have hl : lo (liftVertex t c0 c1) = c := labelLow_liftVertex c0 c1
    rw [Finset.mem_compl, Finset.mem_union, mA, mB, hl]
    tauto
  · intro i hi j hj
    rw [mA] at hi hj
    refine ⟨fun e => hj ?_, fun e => hj ?_, ?_⟩
    · change labelLow p t j.1 = _ ∨ labelLow p t j.1 = _
      rw [e]; exact hi
    · change labelLow p t j.1 = _ ∨ labelLow p t j.1 = _
      rw [e, labelLow_xor, labelLow_leadLabel]
      rcases hi with hi | hi
      · right; rw [show labelLow p t i.1 = 0#p from hi, BitVec.zero_xor]
      · left; rw [show labelLow p t i.1 = r from hi, BitVec.xor_self]
    · rw [crossMis_leadLabel hr, ite_eq_left (crossSpecial_of_left hi _)]
  · intro i hi j hj hadj
    rw [mB] at hi
    rw [Finset.mem_compl, Finset.mem_union, mA, mB] at hj
    have h3 := hadj.2.2
    rw [crossMis_leadLabel hr] at h3
    change labelLow p t i.1 = _ ∨ labelLow p t i.1 = _ at hi
    change ¬((labelLow p t j.1 = _ ∨ labelLow p t j.1 = _) ∨ labelLow p t j.1 = _ ∨ labelLow p t j.1 =
        _) at hj
    have h4 : crossMis p r (labelLow p t i.1) (labelLow p t j.1) = true := by
      rcases hi with hi | hi <;> rw [hi]
      · exact hg _
      · rw [crossMis_twin_left]; exact hg _
    have h5 : ¬CrossSpecial r (labelLow p t i.1) (labelLow p t j.1) := by
      unfold CrossSpecial
      rcases hi with hi | hi <;> rw [hi]
      · tauto
      · rw [xor_twin_twin]; tauto
    rw [ite_eq_right h5, h4] at h3
    exact absurd h3 (by decide)

/-- The four indices that are not neighbors of `i`: `0`, the label, `i` and its twin. -/
def crossFour (s i : BitVec k) : Finset (BitVec k) := {0#k, s, i, i ^^^ s}

theorem mem_crossFour {s i x : BitVec k} :
    x ∈ crossFour s i ↔ x = 0#k ∨ x = s ∨ x = i ∨ x = i ^^^ s := by simp [crossFour]

theorem card_crossFour {s i : BitVec k} (hs : s ≠ 0#k) (h0 : i ≠ 0#k) (h1 : i ≠ s) :
    (crossFour s i).card = 4 := by
  have a1 : i ^^^ s ≠ 0#k := fun e => h1 (BitVec.xor_eq_zero_iff.1 e)
  have a2 : i ^^^ s ≠ s := fun e => h0 (xor_right_eq_self_iff.1 e)
  have a3 : i ≠ i ^^^ s := fun e => hs ((self_eq_xor_left_iff _ _).1 e)
  unfold crossFour
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair a3]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1.symm, a2.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hs.symm, h0.symm, a1.symm⟩

/-- The degree of a vertex counts the indices outside `crossFour` at which `crossMis` holds. -/
theorem crossGraph_degree (s : BitVec k) (i : CrossVertex s) :
    (crossGraph s).degree i =
      ((Finset.univ.filter fun x => crossMis k s i.1 x = true) \ crossFour s i.1).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  refine (card_filter_crossVertex s fun x =>
    x ≠ i.1 ∧ x ≠ i.1 ^^^ s ∧ crossMis k s i.1 x = true).trans (congrArg Finset.card ?_)
  ext x
  rw [Finset.mem_sdiff, mem_crossFour, Finset.mem_filter, Finset.mem_filter, not_or, not_or, not_or]
  constructor
  · rintro ⟨-, ⟨a, b⟩, c, d, e⟩
    exact ⟨⟨Finset.mem_univ x, e⟩, a, b, c, d⟩
  · rintro ⟨⟨-, e⟩, a, b, c, d⟩
    exact ⟨Finset.mem_univ x, ⟨a, b⟩, c, d, e⟩

/-- `crossMis` holds on the class of `0` and on the class of the low part of the first index. -/
theorem crossMis_of_mem_lowClass {r c : BitVec p} (hr : r ≠ 0#p) {i x : BitVec (p + 1 + t)}
    (hi : labelLow p t i = c ∨ labelLow p t i = 0#p ∨ labelLow p t i = r)
    (hx : x ∈ lowClass t r 0#p ∪ lowClass t r c) :
    crossMis (p + 1 + t) (leadLabel t r) i x = true := by
  rw [crossMis_leadLabel hr, ite_eq_left]
  rcases hi with hi | hi
  · rw [Finset.mem_union, mem_lowClass, mem_lowClass, BitVec.zero_xor, ← hi] at hx
    rcases hx with (h | h) | (h | h)
    exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))]
  · exact crossSpecial_of_left hi _

/-- At a hub of the low part `crossMis` holds on the two classes alone. -/
theorem filter_crossMis_of_hub {r g : BitVec p} (hr : r ≠ 0#p) (g0 : g ≠ 0#p) (g1 : g ≠ r)
    (hg : ∀ x, crossMis p r g x = true) {i : BitVec (p + 1 + t)} (li : labelLow p t i = g) :
    (Finset.univ.filter fun x => crossMis (p + 1 + t) (leadLabel t r) i x = true) =
      lowClass t r 0#p ∪ lowClass t r g := by
  ext x
  refine ⟨fun h => ?_, fun h => Finset.mem_filter.2
    ⟨Finset.mem_univ x, crossMis_of_mem_lowClass hr (Or.inl li) h⟩⟩
  have h1 := (Finset.mem_filter.1 h).2
  rw [crossMis_leadLabel hr, li, hg] at h1
  rw [Finset.mem_union, mem_lowClass, mem_lowClass, BitVec.zero_xor]
  by_cases h2 : CrossSpecial r g (labelLow p t x)
  · rcases h2 with h | h | h | h | h | h
    exacts [absurd h g0, absurd h g1, Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inl h),
      Or.inr (Or.inr h)]
  · rw [ite_eq_right h2] at h1
    exact absurd h1 (by decide)

/-- Outside the complete multipartite labels the least degree is twice the second smallest
eigenvalue. -/
theorem crossGraph_isLeast_degree (hp : 2 ≤ p) {r : BitVec p} (hr : r ≠ 0#p) :
    IsLeast (Set.range fun i => (crossGraph (leadLabel t r)).degree i) (2 * (2 ^ (t + 2) - 2)) := by
  obtain ⟨g, g0, g1, hg⟩ := exists_hub p hp r hr
  have hs := leadLabel_ne_zero (t := t) r
  have e3 : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by ring
  constructor
  · refine ⟨liftVertex t g0 g1, ?_⟩
    have li : labelLow p t (liftVertex t g0 g1).1 = g := labelLow_liftVertex g0 g1
    have i0 := (liftVertex t g0 g1).2
    simp only [crossGraph_degree]
    generalize (liftVertex t g0 g1).1 = i at li i0 ⊢
    have sub : crossFour (leadLabel t r) i ⊆ lowClass t r 0#p ∪ lowClass t r g := by
      intro x hx
      rw [Finset.mem_union, mem_lowClass, mem_lowClass, BitVec.zero_xor]
      rcases mem_crossFour.1 hx with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl labelLow_zero)
      · exact Or.inl (Or.inr (labelLow_leadLabel r))
      · exact Or.inr (Or.inl li)
      · exact Or.inr (Or.inr (by rw [labelLow_xor, li, labelLow_leadLabel]))
    rw [filter_crossMis_of_hub hr g0 g1 hg li, Finset.card_sdiff_of_subset sub,
      card_crossFour hs i0.1 i0.2, card_lowClass_union hr g0 g1]
    omega
  · rintro _ ⟨i, rfl⟩
    obtain ⟨c, c0, c1, hi⟩ : ∃ c, c ≠ 0#p ∧ c ≠ r ∧
        (labelLow p t i.1 = c ∨ labelLow p t i.1 = 0#p ∨ labelLow p t i.1 = r) := by
      by_cases h : labelLow p t i.1 = 0#p ∨ labelLow p t i.1 = r
      · exact ⟨g, g0, g1, Or.inr h⟩
      · exact ⟨_, (not_or.1 h).1, (not_or.1 h).2, Or.inl rfl⟩
    have sub : (lowClass t r 0#p ∪ lowClass t r c) ⊆
        Finset.univ.filter fun x => crossMis (p + 1 + t) (leadLabel t r) i.1 x = true :=
      fun x h => Finset.mem_filter.2 ⟨Finset.mem_univ x, crossMis_of_mem_lowClass hr hi h⟩
    have h1 := Finset.card_le_card (Finset.sdiff_subset_sdiff sub
      (Finset.Subset.refl (crossFour (leadLabel t r) i.1)))
    have h2 := Finset.le_card_sdiff (crossFour (leadLabel t r) i.1)
      (lowClass t r 0#p ∪ lowClass t r c)
    rw [card_lowClass_union hr c0 c1, card_crossFour hs i.2.1 i.2.2] at h2
    simp only [crossGraph_degree]
    omega

/-- Every level `k ≥ 4` has a label whose second smallest Laplacian eigenvalue is `2`. -/
theorem exists_crossGraph_isLeast_two (hk : 4 ≤ k) :
    ∃ s : BitVec k, s ≠ 0#k ∧ IsLeast (crossGraph s).lapEigenvaluesSumZero 2 := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have one : 1#p ≠ 0#p := fun h => by
    have := congrArg BitVec.toNat h
    have h2 : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
    simp [Nat.mod_eq_of_lt h2] at this
  have h := crossGraph_isLeast (t := 0) (by omega : 3 ≤ p) one
  refine ⟨leadLabel 0 1#p, leadLabel_ne_zero _, ?_⟩
  norm_num at h
  exact h

/-- The spectrum rule over all labels: the greatest eigenvalue is the number `n` of vertices,
and either the graph is complete multipartite with second eigenvalue `n - 2`, or the second
eigenvalue is half the least degree. -/
theorem crossGraph_spectrum (hk : 4 ≤ k) (s : BitVec k) (hs : s ≠ 0#k) :
    IsGreatest (crossGraph s).lapEigenvalues (Fintype.card (CrossVertex s)) ∧
      (((∀ i x, (crossGraph s).Adj i x ↔ x.1 ≠ i.1 ∧ x.1 ≠ i.1 ^^^ s) ∧
          IsLeast (crossGraph s).lapEigenvaluesSumZero (Fintype.card (CrossVertex s) - 2)) ∨
        ∃ d : ℕ, IsLeast (Set.range fun i => (crossGraph s).degree i) (2 * d) ∧
          IsLeast (crossGraph s).lapEigenvaluesSumZero d) := by
  have hc : (Fintype.card (CrossVertex s) : ℝ) = 2 ^ k - 2 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_crossVertex hs
  refine ⟨by rw [hc]; exact crossGraph_isGreatest (by omega) hs, ?_⟩
  have multi : (∀ i x, crossMis k s i x = true) →
      (∀ i x, (crossGraph s).Adj i x ↔ x.1 ≠ i.1 ∧ x.1 ≠ i.1 ^^^ s) ∧
          IsLeast (crossGraph s).lapEigenvaluesSumZero (Fintype.card (CrossVertex s) - 2) := fun h
              =>
    ⟨fun i x => by rw [crossGraph_adj, h]; simp, by
      rw [hc]
      convert crossGraph_isLeast_of_multipartite (by omega) hs h using 1
      ring⟩
  obtain ⟨p, t, rfl, r, rfl⟩ := exists_leading_one k s hs
  change _ ∨ ∃ d : ℕ, IsLeast (Set.range fun i => (crossGraph (leadLabel t r)).degree i) (2 * d) ∧
    IsLeast (crossGraph (leadLabel t r)).lapEigenvaluesSumZero d
  by_cases hr : r = 0#p
  · subst hr
    exact Or.inl (multi crossMis_leadLabel_zero)
  by_cases hp : p ≤ 2
  · exact Or.inl (multi (crossMis_leadLabel_of_le hp r))
  refine Or.inr ⟨2 ^ (t + 2) - 2, crossGraph_isLeast_degree (by omega) hr, ?_⟩
  have h4 : 2 ≤ 2 ^ (t + 2) := by
    have : 0 < 2 ^ t := by positivity
    have : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
    omega
  rw [Nat.cast_sub h4]
  push_cast
  exact crossGraph_isLeast (by omega) hr

end Tower

end CayleyDickson
