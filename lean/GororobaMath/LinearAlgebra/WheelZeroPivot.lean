/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.WheelElimination

/-!
# The first zero pivot of Gaussian elimination over the wheel of a field

Conventions. The wheel, its elements `inf = [1, 0]` and `bot = [0, 0]`, the loop `solve` (natural
pivot order, no zero test, no row exchange, back substitution) and the leading principal minor
`leadingMinor A k h` of order `k` are those of `GororobaMath.LinearAlgebra.WheelElimination`.
Rows, columns and pivots are numbered from 0. The matrix is square of size `n` over an arbitrary
field, with no symmetry assumed. `FirstZeroMinor A k` says that `k + 1` is the least order whose
leading principal minor vanishes, which is the same as a first zero pivot at index `k`
(`firstZeroMinor_iff_pivot`).

A field element times `0⁻¹ = [1, 0]` has second coordinate 0, and a difference or a product keeps
that coordinate 0 once an operand has it. After the pass at a zero pivot `k` every row below `k`
therefore holds pairs `[p, 0]` alone, in the columns from `k` on and in the right side, and
`[p, 0] * [u, 0]⁻¹ = [p, 0] * [0, u] = bot`. Bottom absorbs the difference and the product, and
each component reads every later one, so one bottom at the end reaches all of them. When `k` is
the last index, no row lies below it, and the last component is `[v, 1] * [1, 0] = [v, 0]` with
`v` the reduced right side. The field element `v` is zero exactly when the system has a solution.

## Main results

* `Wheel.solve_eq_bot_of_lt`: a first zero pivot before the last index gives bottom in every
  component, for every right side.
* `Wheel.solve_eq_bot_of_exists`: a first zero pivot at the last index and a system with a
  solution give bottom in every component.
* `Wheel.solve_last_eq_inf`: a first zero pivot at the last index and a system without a solution
  give infinity in the last component and no finite component.
* `Wheel.exists_eq_inf_iff` and `Wheel.not_exists_of_eq_inf`: some component is infinity exactly in
  the third case, so infinity certifies that the system has no solution.
* `Wheel.bot_of_inconsistent_example` and `Wheel.bot_of_consistent_example`: a system without a
  solution and a system with exactly one, over every field, whose outputs are bottom in both
  components. The absence of infinity alone therefore decides nothing.
-/

@[expose] public section

namespace WheelElimination

section Field

variable {F : Type*} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {b : Fin n → F} {k : Fin n}

/-- The leading principal minor of order `k + 1` vanishes and those of smaller order do not. -/
def FirstZeroMinor (A : Matrix (Fin n) (Fin n) F) (k : Fin n) : Prop :=
  leadingMinor A (k + 1) k.isLt = 0 ∧ ∀ j (h : j ≤ n), j ≤ k → leadingMinor A j h ≠ 0

/-- The first vanishing leading principal minor has order `k + 1` exactly when the first zero
pivot has index `k`, whatever the right side. -/
theorem firstZeroMinor_iff_pivot (b : Fin n → F) :
    FirstZeroMinor A k ↔ pivot A b k = 0 ∧ ∀ j < k, pivot A b j ≠ 0 := by
  constructor
  · rintro ⟨h0, hne⟩
    have hp : ∀ j < k, pivot A b j ≠ 0 := by
      intro j
      induction j using WellFoundedLT.induction with
      | _ j ih =>
        intro hj
        have h := hne (j + 1) j.isLt hj
        rw [leadingMinor_eq_prod (c := j) (fun i hi => ih i hi (lt_trans hi hj)) j.isLt le_rfl] at h
        exact Finset.prod_ne_zero_iff.mp h ⟨j, j.val.lt_succ_self⟩ (Finset.mem_univ _)
    refine ⟨?_, hp⟩
    rw [leadingMinor_eq_prod (c := k) hp k.isLt le_rfl] at h0
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with h | h
    · exact absurd hi (hp _ h)
    · rwa [show Fin.castLE k.isLt i = k from Fin.ext h] at hi
  · rintro ⟨h0, hp⟩
    refine ⟨?_, fun j h hj => ?_⟩
    · rw [leadingMinor_eq_prod (c := k) hp k.isLt le_rfl]
      exact Finset.prod_eq_zero (i := ⟨k, k.val.lt_succ_self⟩) (Finset.mem_univ _) h0
    · rw [leadingMinor_eq_prod (c := k) hp h (hj.trans (Nat.le_succ _))]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hp _ (i.isLt.trans_le hj)

/-- A first vanishing leading principal minor exists exactly when some leading principal minor
vanishes. -/
theorem exists_firstZeroMinor_iff :
    (∃ k, FirstZeroMinor A k) ↔ ¬ ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0 := by
  constructor
  · rintro ⟨k, hk, -⟩ h
    exact h _ _ hk
  · intro h
    rw [← pivot_ne_zero_iff (b := 0), not_forall] at h
    obtain ⟨k, hk, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n))
      {k | ¬ pivot A 0 k ≠ 0} h
    exact ⟨k, (firstZeroMinor_iff_pivot 0).mpr
      ⟨not_not.mp hk, fun j hj h0 => hmin j (not_not.mpr h0) hj⟩⟩

/-- Past nonzero pivots, a solution of the reduced system solves the system: the converse of
`forward_mulVec`. -/
theorem mulVec_eq_of_forward {c : ℕ} (hp : ∀ k : Fin n, (k : ℕ) < c → pivot A b k ≠ 0)
    {x : Fin n → F} (hx : (forward A b c).1.mulVec x = (forward A b c).2) : A.mulVec x = b := by
  induction c with
  | zero => exact hx
  | succ c ih =>
    refine ih (fun k hk => hp k (hk.trans c.lt_succ_self)) ?_
    by_cases hn : c < n
    · have happ := forward_succ_apply (A := A) (b := b) (c := ⟨c, hn⟩)
        fun k hk => hp k (Nat.lt_succ_of_lt hk)
      have key : ∀ i, (forward A b c).1.mulVec x i +
          (if (⟨c, hn⟩ : Fin n) < i then -((forward A b c).1 i ⟨c, hn⟩ *
            ((forward A b c).1 ⟨c, hn⟩ ⟨c, hn⟩)⁻¹) else 0) *
          (forward A b c).1.mulVec x ⟨c, hn⟩ = (forward A b (c + 1)).2 i := by
        intro i
        rw [← congrFun hx i]
        simp only [Matrix.mulVec, dotProduct]
        simp only [happ, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs : ∀ i, (forward A b (c + 1)).2 i = if (⟨c, hn⟩ : Fin n) < i then
          (forward A b c).2 i - (forward A b c).1 i ⟨c, hn⟩ *
            ((forward A b c).1 ⟨c, hn⟩ ⟨c, hn⟩)⁻¹ * (forward A b c).2 ⟨c, hn⟩
          else (forward A b c).2 i := fun i => by
        rw [forward_succ A b ⟨c, hn⟩]
        rfl
      have hc := key ⟨c, hn⟩
      rw [hs, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), zero_mul, add_zero] at hc
      funext i
      have hi := key i
      rw [hs, hc] at hi
      by_cases hci : (⟨c, hn⟩ : Fin n) < i
      · rw [ite_eq_left hci, ite_eq_left hci] at hi
        linear_combination hi
      · rwa [ite_eq_right hci, ite_eq_right hci, zero_mul, add_zero] at hi
    · rwa [forward, dite_eq_right hn] at hx

/-- With the first zero pivot at the last index, the system has a solution exactly when the reduced
right side vanishes there. -/
theorem exists_mulVec_eq_iff (hz : FirstZeroMinor A k) (hk : (k : ℕ) + 1 = n) :
    (∃ x, A.mulVec x = b) ↔ (forward A b k).2 k = 0 := by
  obtain ⟨h0, hp⟩ := (firstZeroMinor_iff_pivot b).mp hz
  have hle : ∀ j : Fin n, j ≤ k := fun j => Nat.lt_succ_iff.mp (j.isLt.trans_eq hk.symm)
  have hrow : ∀ j, (forward A b k).1 k j = 0 := fun j => by
    rcases (hle j).lt_or_eq with h | rfl
    · exact forward_eq_zero hp h h
    · exact h0
  have hsum : ∀ x, (forward A b k).1.mulVec x k = 0 := fun x => by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [hrow, zero_mul]
  constructor
  · rintro ⟨x, hx⟩
    rw [← congrFun (forward_mulVec hp hx) k, hsum]
  · intro hv
    have hdet : IsUnit ((forward A b k).1.updateRow k (Pi.single k 1)).det := by
      rw [isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular]
      · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        by_cases hi : i = k
        · rw [hi, Matrix.updateRow_self, Pi.single_eq_same]
          exact one_ne_zero
        · have hlt : i < k := lt_of_le_of_ne (hle i) hi
          rw [Matrix.updateRow_ne hi, (forward_row A b i hlt.le).1]
          exact hp i hlt
      · intro i j hji
        have h1 : j < i := hji
        by_cases hi : i = k
        · subst hi
          rw [Matrix.updateRow_self, Pi.single_eq_of_ne h1.ne]
        · rw [Matrix.updateRow_ne hi]
          exact forward_eq_zero hp (h1.trans_le (hle i)) h1
    refine ⟨((forward A b k).1.updateRow k (Pi.single k 1))⁻¹.mulVec (forward A b k).2,
      mulVec_eq_of_forward hp (funext fun i => ?_)⟩
    by_cases hi : i = k
    · rw [hi, hsum, hv]
    · have h := congrFun (Matrix.mulVec_mulVec (forward A b k).2
        ((forward A b k).1.updateRow k (Pi.single k 1))
        ((forward A b k).1.updateRow k (Pi.single k 1))⁻¹) i
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h
      rw [← h]
      simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi]

end Field

namespace Wheel

section Absorption

variable {F : Type*} [Field F] {n : ℕ}

theorem bot_mul (w : Wheel F) : bot * w = bot := by
  induction w using ind with | _ x y =>
  refine congrArg₂ mk ?_ ?_ <;> ring

theorem mul_bot (w : Wheel F) : w * bot = bot := by
  induction w using ind with | _ x y =>
  refine congrArg₂ mk ?_ ?_ <;> ring

theorem bot_sub (w : Wheel F) : bot - w = bot := by
  induction w using ind with | _ x y =>
  refine congrArg₂ mk ?_ ?_ <;> ring

theorem sub_bot (w : Wheel F) : w - bot = bot := by
  induction w using ind with | _ x y =>
  refine congrArg₂ mk ?_ ?_ <;> ring

/-- The elements outside the field are the classes with second coordinate 0. -/
theorem not_isFinite_iff {w : Wheel F} : ¬ IsFinite w ↔ ∃ p, w = mk p 0 := by
  constructor
  · intro h
    rcases eq_inf_or_eq_bot h with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  · rintro ⟨p, rfl⟩ h
    exact isFinite_mk.mp h rfl

/-- The quotient of two elements outside the field is bottom. -/
theorem mul_inv_eq_bot {w z : Wheel F} (hw : ¬ IsFinite w) (hz : ¬ IsFinite z) :
    w * z⁻¹ = bot := by
  obtain ⟨p, rfl⟩ := not_isFinite_iff.mp hw
  obtain ⟨u, rfl⟩ := not_isFinite_iff.mp hz
  refine congrArg₂ mk ?_ ?_ <;> ring

/-- A row total that reads a bottom component is bottom. -/
theorem rowTotal_eq_bot {m : Matrix (Fin n) (Fin n) (Wheel F)} {v x : Fin n → Wheel F}
    {i j : Fin n} (hij : i < j) (hx : x j = bot) : rowTotal m v x i = bot := by
  have hbot : ∀ l : List (Fin n), l.foldl (fun s j => s - m i j * x j) bot = bot := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, bot_sub, ih]
  have key : ∀ (l : List (Fin n)) (s : Wheel F), j ∈ l →
      l.foldl (fun s j => s - m i j * x j) s = bot := by
    intro l
    induction l with
    | nil => exact fun _ h => absurd h List.not_mem_nil
    | cons a l ih =>
      intro s h
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · rw [hx, mul_bot, sub_bot, hbot]
      · exact ih _ h
  exact key _ _ (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩)

/-- The row total of the last row is its right side. -/
theorem rowTotal_last {R : Type*} [Sub R] [Mul R] (m : Matrix (Fin n) (Fin n) R)
    (v x : Fin n → R) {k : Fin n} (hk : (k : ℕ) + 1 = n) : rowTotal m v x k = v k := by
  have h : (List.finRange n).filter (k < ·) = [] := List.filter_eq_nil_iff.mpr fun j _ hj => by
    have h1 : (k : ℕ) < j := of_decide_eq_true hj
    omega
  rw [rowTotal, h, List.foldl_nil]

/-- A bottom in the last component of the output spreads to every component. -/
theorem solve_eq_bot_of_last {A : Matrix (Fin n) (Fin n) (Wheel F)} {b : Fin n → Wheel F}
    {l : Fin n} (hl : (l : ℕ) + 1 = n) (h : solve A b l = bot) (i : Fin n) :
    solve A b i = bot := by
  rcases (show i ≤ l from Nat.lt_succ_iff.mp (i.isLt.trans_eq hl.symm)).lt_or_eq with hi | rfl
  · unfold solve at h ⊢
    rw [back_apply, rowTotal_eq_bot hi h, bot_mul]
  · exact h

end Absorption

section Split

variable {F : Type*} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {k : Fin n}

/-- After the pass at the first zero pivot `k`, each row below `k` holds no field element in the
columns from `k` on and in the right side. -/
theorem not_isFinite_forward (hz : FirstZeroMinor A k) (b : Fin n → F) {c : ℕ} (hc : k < c)
    {i : Fin n} (hi : k < i) :
    (∀ j, k ≤ j → ¬ IsFinite ((forward (A.map of) (fun i => of (b i)) c).1 i j)) ∧
      ¬ IsFinite ((forward (A.map of) (fun i => of (b i)) c).2 i) := by
  obtain ⟨h0, hp⟩ := (firstZeroMinor_iff_pivot b).mp hz
  have hsub : ∀ r s : Wheel F, ¬ IsFinite s → ¬ IsFinite (r - s) :=
    fun r s hs h => hs (errorExtension.of_sub r s h).2
  have hsub' : ∀ r s : Wheel F, ¬ IsFinite r → ¬ IsFinite (r - s) :=
    fun r s hr h => hr (errorExtension.of_sub r s h).1
  induction c, (show (k : ℕ) + 1 ≤ c from hc) using Nat.le_induction with
  | base =>
    have hmul : ∀ r s : Wheel F, ¬ IsFinite (r * (of (pivot A b k))⁻¹ * s) := by
      intro r s h
      rw [h0] at h
      exact errorExtension.inv_zero
        (errorExtension.of_mul _ _ (errorExtension.of_mul _ _ h).1).2
    rw [forward_succ, errorExtension.forward_map hp]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [show (step k _).1 i j = _ from ite_eq_left ⟨hi, hj⟩]
      exact hsub _ _ (hmul _ _)
    · rw [show (step k _).2 i = _ from ite_eq_left hi]
      exact hsub _ _ (hmul _ _)
  | succ c hkc ih =>
    obtain ⟨ih1, ih2⟩ := ih hkc
    by_cases hn : c < n
    · rw [forward_succ _ _ ⟨c, hn⟩]
      refine ⟨fun j hj => ?_, ?_⟩
      · simp only [step, Matrix.of_apply]
        split_ifs
        exacts [hsub' _ _ (ih1 j hj), ih1 j hj]
      · simp only [step]
        split_ifs
        exacts [hsub' _ _ ih2, ih2]
    · rw [forward, dite_eq_right hn]
      exact ⟨ih1, ih2⟩

/-- With the first zero pivot before the last index, every component of the output is bottom, for
every right side. -/
theorem solve_eq_bot_of_lt (hz : FirstZeroMinor A k) (hk : (k : ℕ) + 1 < n) (b : Fin n → F)
    (i : Fin n) : solve (A.map of) (fun i => of (b i)) i = bot := by
  have hl : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := Nat.sub_add_cancel (by omega)
  have hkl : k < (⟨n - 1, by omega⟩ : Fin n) := Fin.lt_def.mpr (by simp only; omega)
  refine solve_eq_bot_of_last hl ?_ i
  obtain ⟨h1, h2⟩ := not_isFinite_forward hz b k.isLt hkl
  unfold solve
  rw [back_apply, rowTotal_last _ _ _ hl]
  exact mul_inv_eq_bot h2 (h1 _ hkl.le)

/-- With the first zero pivot at the last index, the last component is `[v, 0]`, with `v` the
reduced right side of the elimination over the field. -/
theorem solve_last (hz : FirstZeroMinor A k) (hk : (k : ℕ) + 1 = n) (b : Fin n → F) :
    solve (A.map of) (fun i => of (b i)) k = mk ((forward A b k).2 k) 0 := by
  obtain ⟨h0, hp⟩ := (firstZeroMinor_iff_pivot b).mp hz
  obtain ⟨h1, h2⟩ := forward_row (A.map of) (fun i => of (b i)) k k.isLt.le
  unfold solve
  rw [back_apply, rowTotal_last _ _ _ hk, h1, h2, errorExtension.forward_map hp]
  change of ((forward A b k).2 k) * (of (pivot A b k))⁻¹ = _
  rw [h0]
  refine congrArg₂ mk ?_ ?_ <;> ring

/-- With the first zero pivot at the last index and a right side in the range of the matrix, every
component of the output is bottom. -/
theorem solve_eq_bot_of_exists (hz : FirstZeroMinor A k) (hk : (k : ℕ) + 1 = n) {b : Fin n → F}
    (hb : ∃ x, A.mulVec x = b) (i : Fin n) :
    solve (A.map of) (fun i => of (b i)) i = bot := by
  refine solve_eq_bot_of_last hk ?_ i
  rw [solve_last hz hk, (exists_mulVec_eq_iff hz hk).mp hb, bot]

/-- With the first zero pivot at the last index and a right side outside the range of the matrix,
the last component of the output is infinity and no component is finite. -/
theorem solve_last_eq_inf (hz : FirstZeroMinor A k) (hk : (k : ℕ) + 1 = n) {b : Fin n → F}
    (hb : ¬ ∃ x, A.mulVec x = b) :
    solve (A.map of) (fun i => of (b i)) k = inf ∧
      ∀ i, ¬ IsFinite (solve (A.map of) (fun i => of (b i)) i) := by
  refine ⟨?_, not_isFinite_solve A b (exists_firstZeroMinor_iff.mp ⟨k, hz⟩)⟩
  have hv : (forward A b k).2 k ≠ 0 := mt (exists_mulVec_eq_iff hz hk).mpr hb
  rw [solve_last hz hk]
  exact mk_eq_mk.mpr ⟨1, _, one_ne_zero, hv, by ring, by ring⟩

/-- Some component of the output is infinity exactly when the first zero pivot has the last index
and the system has no solution. -/
theorem exists_eq_inf_iff {b : Fin n → F} :
    (∃ i, solve (A.map of) (fun i => of (b i)) i = inf) ↔
      (∃ k : Fin n, (k : ℕ) + 1 = n ∧ FirstZeroMinor A k) ∧ ¬ ∃ x, A.mulVec x = b := by
  constructor
  · rintro ⟨i, hi⟩
    have hm : ¬ ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0 := by
      intro hm
      rw [solve_eq A b hm i] at hi
      exact isFinite_mk.mp (show IsFinite (mk (1 : F) 0) from ⟨_, hi⟩) rfl
    obtain ⟨k, hz⟩ := exists_firstZeroMinor_iff.mpr hm
    rcases (Nat.succ_le_of_lt k.isLt).lt_or_eq with hk | hk
    · exact absurd (hi.symm.trans (solve_eq_bot_of_lt hz hk b i)) inf_ne_bot
    · exact ⟨⟨k, hk, hz⟩, fun hb =>
        inf_ne_bot (hi.symm.trans (solve_eq_bot_of_exists hz hk hb i))⟩
  · rintro ⟨⟨k, hk, hz⟩, hb⟩
    exact ⟨k, (solve_last_eq_inf hz hk hb).1⟩

/-- An infinite component of the output certifies that the system has no solution. -/
theorem not_exists_of_eq_inf {b : Fin n → F} {i : Fin n}
    (h : solve (A.map of) (fun i => of (b i)) i = inf) : ¬ ∃ x, A.mulVec x = b :=
  (exists_eq_inf_iff.mp ⟨i, h⟩).2

end Split

section Examples

variable (F : Type*) [Field F]

/-- A 2 × 2 matrix with a zero in its upper left corner has its first zero pivot at index 0. -/
theorem firstZeroMinor_two (p q r : F) : FirstZeroMinor !![0, p; q, r] 0 :=
  (firstZeroMinor_iff_pivot 0).mpr ⟨rfl, fun j hj => absurd hj (Fin.not_lt_zero j)⟩

/-- Over every field, the system `y = 0`, `y = 1` in the unknowns `x` and `y` has no solution, and
its output is bottom in both components: an inconsistent system need not show infinity. -/
theorem bot_of_inconsistent_example :
    (¬ ∃ x, (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F).mulVec x = ![0, 1]) ∧
      ∀ i, solve ((!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F).map of)
        (fun i => of ((![0, 1] : Fin 2 → F) i)) i = bot := by
  refine ⟨?_, solve_eq_bot_of_lt (firstZeroMinor_two F 1 0 1) (by decide) _⟩
  rintro ⟨x, hx⟩
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, one_mul, zero_add] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

/-- Over every field and for every right side, the system `y = b 0`, `x = b 1` has exactly one
solution, and its output is bottom in both components: a nonsingular system can lose its solution.
-/
theorem bot_of_consistent_example (b : Fin 2 → F) :
    (∃! x, (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F).mulVec x = b) ∧
      ∀ i, solve ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F).map of) (fun i => of (b i)) i =
        bot := by
  refine ⟨⟨![b 1, b 0], ?_, fun x hx => ?_⟩,
    solve_eq_bot_of_lt (firstZeroMinor_two F 1 1 0) (by decide) b⟩
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · subst hx
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]

end Examples

end Wheel

end WheelElimination
