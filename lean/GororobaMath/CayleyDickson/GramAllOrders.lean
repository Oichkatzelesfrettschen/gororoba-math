/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Probability.ProductMeasure
public import GororobaMath.CayleyDickson.GramPassage
public import GororobaMath.CayleyDickson.GramUpper
public import GororobaMath.CayleyDickson.GramOverlap

/-!
# All sphere moments and a common empirical Gram law

The trace start takes coordinate zero. Each pair insertion takes one
more coordinate. The argument sums the limits without computing them.
-/

@[expose] public section

open Filter Topology GramLimit MeasureTheory
namespace CayleyDickson.Tower.Projection.AllOrders

variable {m : ℕ}

abbrev Row (m : ℕ) := Fin m → Bool

def axis (i : Fin m) := BitVec.ofNat m (2 ^ i.val)

def scan (r : Row m) (a : BitVec m) : List (Fin m) → Bool
  | [] => false
  | i :: l => (a[i.val] && r i) ^^ scan r a l

def readRow (r : Row m) (a : BitVec m) := scan r a (List.finRange m)

theorem mix : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  decide

theorem linear (r : Row m) (a b : BitVec m) :
    readRow r (a ^^^ b) = (readRow r a ^^ readRow r b) := by
  unfold readRow
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    simp only [scan, BitVec.getElem_xor, Bool.and_xor_distrib_right, ih]
    exact mix _ _ _ _

theorem changeRow (i : Row m) : ∃ e : Equiv.Perm (Row m),
    ∀ r a, readRow (e r) a = (readRow i a ^^ readRow r a) := by
  let t : Row m → Row m := fun r x => i x ^^ r x
  have ht : Function.Involutive t := by intro r; funext x; simp [t]
  refine ⟨⟨t,t,ht,ht⟩, ?_⟩
  intro r a
  unfold readRow
  induction List.finRange m with
  | nil => rfl
  | cons j l ih =>
    rw [scan, ih, scan, scan]
    change ((a[j.val] && (i j ^^ r j)) ^^ _) = _
    rw [Bool.and_xor_distrib_left, mix]

theorem bit (i j : Fin m) : (axis i)[j.val] = decide (i = j) := by
  rw [BitVec.getElem_eq_testBit_toNat, axis, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt), Nat.testBit_two_pow]
  simp [Fin.ext_iff]

theorem read_axis (r : Row m) (i : Fin m) : r i = readRow r (axis i) := by
  have aux (l : List (Fin m)) (hl : l.Nodup) :
      scan r (axis i) l = if i ∈ l then r i else false := by
    induction l with
    | nil => simp [scan]
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      rw [scan, bit, ih hl.2]
      by_cases h : i = j
      · subst j; simp [hl.1]
      · simp [h]
  simp [readRow, aux _ (List.nodup_finRange m)]

def first (k : ℕ) : Row (k + 1) := fun i => decide (0 = i)

theorem separates {k : ℕ} (w : List (Fin (k + 1))) (hw : 0 ∉ w) (t : Bool)
    (j : BitVec (k + 1)) (hj : readRow (first k) j = true) :
    ∀ a ∈ (edges t j (w.map axis)).flatMap (fun (a,b,c) => [a,b,c]),
      ∃ r, readRow r a = true := by
  induction w generalizing t j with
  | nil => simp [edges]
  | cons x w ih =>
    simp only [List.mem_cons, not_or] at hw
    have hx : readRow (first k) (axis x) = false := by
      rw [← read_axis]; exact decide_eq_false hw.1
    have step : readRow (first k) (axis x ^^^ j) = true := by simp [linear, hx, hj]
    have hb : readRow (first k) (if t then axis x ^^^ j else j) = true := by split <;> assumption
    intro a ha
    simp only [List.map_cons, edges, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl | rfl) | ha
    · exact ⟨fun _ => true, (read_axis _ _).symm⟩
    · exact ⟨first k, hb⟩
    · exact ⟨first k, by rw [linear, hx, hb]; rfl⟩
    · exact ih hw.2 _ _ step a ha

theorem sum_contractions {X I : Type} [Fintype X] [Fintype I] (k : ℕ)
    (f : I → List X → ℝ) :
    ∑ i, contractions X k (f i) = contractions X k (fun w => ∑ i, f i w) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [contractions]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ih (fun i w => f i (x :: w.insertIdx j x))

theorem cons_sum {X : Type} [Fintype X] {k : ℕ} (f : (Fin (k + 1) → X) → ℝ) :
    ∑ x, f x = ∑ a, ∑ x : Fin k → X, f (Fin.cons a x) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => X).sum_comp, Fintype.sum_prod_type]
  rfl

def doubled (k : ℕ) := List.finRange k ++ List.finRange k

theorem insert_pair {k : ℕ} (w : List (Fin k)) (hw : w.Perm (doubled k))
    (i : Fin (2 * k + 1)) :
    (0 :: (w.map Fin.succ).insertIdx i 0).Perm (doubled (k + 1)) := by
  have len : i.val ≤ (w.map Fin.succ).length := by
    rw [List.length_map, hw.length_eq]
    simp only [doubled, List.length_append, List.length_finRange]
    omega
  have h := hw.map Fin.succ
  simp only [doubled, List.map_append] at h
  rw [doubled, List.finRange_succ, List.cons_append]
  apply List.Perm.cons
  exact ((List.perm_insertIdx 0 _ len).trans (h.cons 0)).trans List.perm_middle.symm

/-- The induction keeps the original denominator. The functional sums
the coordinates already assigned to outer pairs. -/
theorem assemble (d : ℕ → ℝ) (k : ℕ) (f : ∀ n, List (BitVec n) → ℝ)
    (h : ∀ w : List (Fin k), w.Perm (doubled k) → ∃ a : ℝ,
      Tendsto (fun n => (∑ x : Fin k → BitVec n, f n (w.map x)) / d n) atTop (𝓝 a)) :
    ∃ a : ℝ, Tendsto (fun n => contractions (BitVec n) k (f n) / d n) atTop (𝓝 a) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨a, ha⟩ := h [] (by simp [doubled])
    exact ⟨a, by simpa [contractions] using ha⟩
  | succ k ih =>
    let g := fun (i : Fin (2 * k + 1)) (n : ℕ) (w : List (BitVec n)) =>
      ∑ p, f n (p :: w.insertIdx i p)
    have aux (i : Fin (2 * k + 1)) : ∃ a : ℝ,
        Tendsto (fun n => contractions (BitVec n) k (g i n) / d n) atTop (𝓝 a) := by
      apply ih
      intro w hw
      obtain ⟨a, ha⟩ := h _ (insert_pair w hw i)
      refine ⟨a, ha.congr fun n => ?_⟩
      rw [cons_sum, Finset.sum_comm]
      simp only [g, List.map_cons, List.map_insertIdx, List.map_map, Fin.cons_zero,
        show ∀ (p : BitVec n) (x : Fin k → BitVec n),
          (Fin.cons p x : Fin (k + 1) → BitVec n) ∘ Fin.succ = x from
            fun p x => by funext j; simp]
    choose a ha using aux
    refine ⟨∑ i, a i, (tendsto_finsetSum Finset.univ fun i _ => ha i).congr fun n => ?_⟩
    rw [← Finset.sum_div, contractions, Finset.sum_comm (f := fun p (i : Fin (2 * k + 1)) =>
      contractions (BitVec n) k (fun w => f n (p :: w.insertIdx i p)))]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      (sum_contractions k fun p w => f n (p :: w.insertIdx i p)).symm

theorem walk_limit (k : ℕ) (w : List (Fin k)) (hw : w.Perm (doubled k)) :
    ∃ a : ℝ, Tendsto (fun n => (∑ x : Fin k → BitVec n,
      ∑ j, signedWalk false j j (w.map x)) / ((2 : ℝ) ^ (k + 1)) ^ n) atTop (𝓝 a) := by
  let v := ((List.finRange k).map Fin.succ).map axis
  let z := w.map Fin.succ
  let b := axis (0 : Fin (k + 1))
  have h : (z.map axis).Perm (v ++ v) := by
    simpa only [doubled, List.map_append] using (hw.map Fin.succ).map axis
  have hc : b = finish b (z.map axis) := by
    rw [finish_perm _ _ h, finish_append, ← finish_perm _ _ (List.reverse_perm v)
      (finish b v), finish_reverse]
  have hz : 0 ∉ z := by simp [z]
  have hb : readRow (first k) b = true := by rw [← read_axis]; simp [first]
  obtain ⟨a, ha, _⟩ := paired_limit readRow linear changeRow _ _ _ h hc false
    (separates z hz false b hb)
  refine ⟨a, ha.congr fun n => ?_⟩
  have hr := assignment_walk readRow axis (Equiv.refl (Row (k + 1))) read_axis false 0 z n
  rw [hr, cons_sum, Finset.sum_comm]
  simp only [z, List.map_map, Fin.cons_zero,
    show ∀ (p : BitVec n) (x : Fin k → BitVec n),
      (Fin.cons p x : Fin (k + 1) → BitVec n) ∘ Fin.succ = x from
        fun p x => by funext j; simp]
  simp [Row]

theorem normalization (k : ℕ) :
    Tendsto (fun n : ℕ => sphereDen (2 ^ n) k / ((2 : ℝ) ^ n) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [sphereDen]
  | succ k ih =>
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul (2 * (k : ℝ))
    have hp := ih.mul (ht.const_add 1)
    rw [mul_zero, add_zero, one_mul] at hp
    refine hp.congr fun n => ?_
    rw [sphereDen, pow_succ, div_pow, one_pow]
    push_cast
    field_simp

theorem target_limit (k : ℕ) : ∃ a : ℝ, Tendsto (target k) atTop (𝓝 a) := by
  obtain ⟨a, ha⟩ := assemble (fun n => ((2 : ℝ) ^ (k + 1)) ^ n) k
    (fun _ w => ∑ j, signedWalk false j j w) (walk_limit k)
  have ht := ((normalization k).inv₀ one_ne_zero).mul ha
  rw [inv_one, one_mul] at ht
  refine ⟨a, ht.congr fun n => ?_⟩
  rw [target, mean_contractions, sum_contractions k (fun j => signedWalk false j j),
    inv_div, ← pow_mul (2 : ℝ) (k + 1) n, Nat.mul_comm (k + 1) n, pow_mul, pow_succ]
  simp only [div_eq_mul_inv]
  field_simp

noncomputable def moments (k : ℕ) := (target_limit k).choose

open SphereMoment

theorem uniform_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n))) :
    ∃ μ : ProbabilityMeasure ℝ, Represents moments μ ∧
      ∀ᵐ x ∂P, Tendsto (fun n => gramLaw (unitOperand n (v n x))) atTop (𝓝 μ) :=
  uniformLimit v law fun k => (target_limit k).choose_spec

theorem sphere_probability (n : ℕ) : IsProbabilityMeasure (uniformSphere (Ambient n)) := by
  constructor
  have hp : 0 < (sphereMeasure (Ambient n)).real Set.univ := sphereMeasure_real_univ_pos
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_inv_of_pos hp,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.inv_mul_cancel (by intro h; simp [Measure.real, h] at hp) (measure_ne_top _ _)

/-- Existence uses product marginals. Uniqueness applies to every coupling. -/
theorem unique_law : ∃! μ : ProbabilityMeasure ℝ, Represents moments μ := by
  let p := fun n => uniformSphere (Ambient n)
  let _ : ∀ n, IsProbabilityMeasure (p n) := sphere_probability
  obtain ⟨μ, hμ, _⟩ := uniform_law (P := Measure.infinitePi p)
    (fun n => Function.eval n) (measurePreserving_eval_infinitePi p)
  exact ⟨μ, hμ, fun _ h => h.unique hμ⟩

noncomputable def limitingLaw : ProbabilityMeasure ℝ := unique_law.exists.choose

theorem represents : Represents moments limitingLaw := unique_law.exists.choose_spec

theorem empirical_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, Tendsto (fun n => gramLaw (unitOperand n (v n x))) atTop (𝓝 limitingLaw) := by
  obtain ⟨μ, h, ht⟩ := uniform_law v law
  rwa [← h.unique represents]

theorem limiting_upper :
    (limitingLaw : Measure ℝ).real (Set.Ioi 4) ≤ 2886 / 100000 := by
  let p := fun n => uniformSphere (Ambient n)
  let _ : ∀ n, IsProbabilityMeasure (p n) := sphere_probability
  have h := empirical_limit (P := Measure.infinitePi p)
    (fun n => Function.eval n) (measurePreserving_eval_infinitePi p)
  have hu := cluster_upper (P := Measure.infinitePi p)
    (fun n => Function.eval n) (measurePreserving_eval_infinitePi p)
  obtain ⟨_, ht, hb⟩ := (h.and hu).exists
  exact hb id strictMono_id limitingLaw ht

end CayleyDickson.Tower.Projection.AllOrders
