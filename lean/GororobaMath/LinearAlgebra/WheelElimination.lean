/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.LinearCombination

/-!
# Gaussian elimination over the wheel and the common meadow of a field

Conventions. The wheel of a field `F` is `Wheel F`, the pairs `(x, y) : F × F` modulo
`(x, y) ≡ (x', y')` when `(s x, s y) = (s' x', s' y')` for some nonzero `s` and `s'`, with
`[x, y] + [x', y'] = [x y' + x' y, y y']`, `[x, y] [x', y'] = [x x', y y']` and the reciprocal
`[x, y]⁻¹ = [y, x]` (J. Carlström, *Wheels - On Division by Zero*, Math. Struct. in Comp. Science
14 (2004), sections 1.1 and 1.2). A field element `a` is `[a, 1]`, infinity is `[1, 0]` and bottom
is `[0, 0]`. The common meadow is `CommonMeadow F = Option F` with `none` as the error, which
absorbs every operation, and `0⁻¹ = none` (J. A. Bergstra and A. Ponse, arXiv:1406.6878).

`solve A b` runs the elimination loop in natural pivot order, with no zero test and no row exchange,
and then back substitution. It mirrors `solve` (over the wheel) and `meadow_solve` (over the common
meadow) of `gororoba_quantum/wheel_algebra.py` in gororoba-quantum, and
`ci/compare_wheel_elimination.sh` compares both on the same rational systems. Rows, columns and
pivots are numbered from 0, and the leading principal minor of order `k` is `leadingMinor A k h`,
the determinant of the upper left `k × k` block, for `k ≤ n`.

## Main results

* `ErrorExtension`: what the proof reads of the wheel and of the common meadow. The field
  embeds with its subtraction, its product and its inverses of nonzero elements, the reciprocal of
  zero lies outside the field, and an operand outside the field puts a difference or a product
  outside it. The value of a reciprocal outside the field is left free, and there the wheel and the
  common meadow differ.
* `ErrorExtension.solve_eq` and `ErrorExtension.solve_notMem_range`: the loop returns `A⁻¹ b` when
  every leading principal minor is nonzero, and no component in the field otherwise.
* `Wheel.isFinite_solve_iff`, `Wheel.solve_eq_iff` and `Wheel.not_isFinite_solve`: the criterion
  over the wheel, with the unique solution.
* `Wheel.toMeadow_solve`: the map that sends infinity and bottom to the error carries the wheel
  output to the common meadow output, for every matrix and right side, although it fails to preserve
  the reciprocal at infinity, and only there (`Wheel.toMeadow_inv_iff`).
-/

@[expose] public section

namespace WheelElimination

section Loop

variable {R : Type*} [Sub R] [Mul R] [Inv R] {n : ℕ}

/-- The body of the loop at pivot `c`: each row `i` below `c` loses `(m i c * (m c c)⁻¹)` times row
`c` in the columns from `c` on and in the right side. -/
def step (c : Fin n) (s : Matrix (Fin n) (Fin n) R × (Fin n → R)) :
    Matrix (Fin n) (Fin n) R × (Fin n → R) :=
  (Matrix.of fun i j =>
      if c < i ∧ c ≤ j then s.1 i j - s.1 i c * (s.1 c c)⁻¹ * s.1 c j else s.1 i j,
    fun i => if c < i then s.2 i - s.1 i c * (s.1 c c)⁻¹ * s.2 c else s.2 i)

/-- The matrix and the right side after the passes at the pivots below `c`. -/
def forward (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    ℕ → Matrix (Fin n) (Fin n) R × (Fin n → R)
  | 0 => (A, b)
  | c + 1 => if h : c < n then step ⟨c, h⟩ (forward A b c) else forward A b c

/-- The right side of row `i` less the products `m i j * x j` for `j` from `i + 1` up, in that
order. -/
def rowTotal (m : Matrix (Fin n) (Fin n) R) (v x : Fin n → R) (i : Fin n) : R :=
  ((List.finRange n).filter (i < ·)).foldl (fun s j => s - m i j * x j) (v i)

/-- The vector after `t` passes of back substitution, which set the components `n - 1` down to
`n - t` of the zero vector. -/
def back [Zero R] (m : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : ℕ → Fin n → R
  | 0 => 0
  | t + 1 =>
    if h : t < n then
      Function.update (back m v t) (Fin.rev ⟨t, h⟩)
        (rowTotal m v (back m v t) (Fin.rev ⟨t, h⟩) * (m (Fin.rev ⟨t, h⟩) (Fin.rev ⟨t, h⟩))⁻¹)
    else back m v t

/-- Elimination in natural pivot order followed by back substitution, the loop of `solve` in
gororoba-quantum `gororoba_quantum/wheel_algebra.py`. -/
def solve [Zero R] (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) : Fin n → R :=
  back (forward A b n).1 (forward A b n).2 n

theorem forward_succ (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (c : Fin n) :
    forward A b (c + 1) = step c (forward A b c) := by
  rw [forward, dite_eq_left c.isLt]

/-- A pass leaves the rows down to its pivot unchanged. -/
theorem step_of_le {c i : Fin n} (h : i ≤ c) (s : Matrix (Fin n) (Fin n) R × (Fin n → R)) :
    (step c s).1 i = s.1 i ∧ (step c s).2 i = s.2 i :=
  ⟨funext fun _ => ite_eq_right fun hc => absurd hc.1 h.not_gt, ite_eq_right h.not_gt⟩

/-- Row `i` is final before the pass at pivot `i`. -/
theorem forward_row (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n) {c : ℕ}
    (h : i ≤ c) :
    (forward A b c).1 i = (forward A b i).1 i ∧ (forward A b c).2 i = (forward A b i).2 i := by
  induction c, h using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ c hc ih =>
    by_cases hn : c < n
    · have hs := step_of_le (c := ⟨c, hn⟩) (i := i) hc (forward A b c)
      rw [forward_succ A b ⟨c, hn⟩]
      exact ⟨hs.1.trans ih.1, hs.2.trans ih.2⟩
    · rw [forward, dite_eq_right hn]
      exact ih

omit [Inv R] in
theorem rowTotal_congr {m : Matrix (Fin n) (Fin n) R} {v x y : Fin n → R} {i : Fin n}
    (h : ∀ j, i < j → x j = y j) : rowTotal m v x i = rowTotal m v y i := by
  refine List.foldl_ext _ _ _ fun s j hj => ?_
  rw [h j (by simpa using hj)]

/-- Each component of the output is its row total times the reciprocal of its pivot. -/
theorem back_apply [Zero R] (m : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i : Fin n) :
    back m v n i = rowTotal m v (back m v n) i * (m i i)⁻¹ := by
  have key : ∀ t ≤ n, ∀ i : Fin n, n - t ≤ i →
      back m v t i = rowTotal m v (back m v t) i * (m i i)⁻¹ := by
    intro t
    induction t with
    | zero => intro _ i hi; exact absurd i.isLt (by omega)
    | succ t ih =>
      intro ht i hi
      have htn : t < n := ht
      have hne : ∀ j : Fin n, i < j → j ≠ Fin.rev ⟨t, htn⟩ := by
        rintro j hj rfl
        have h1 : (i : ℕ) < (Fin.rev ⟨t, htn⟩ : Fin n) := hj
        rw [Fin.val_rev] at h1
        simp only at h1
        omega
      rw [back, dite_eq_left htn]
      rw [rowTotal_congr (y := back m v t) fun j hj => Function.update_of_ne (hne j hj) _ _]
      by_cases hi' : i = Fin.rev ⟨t, htn⟩
      · subst hi'
        rw [Function.update_self]
      · rw [Function.update_of_ne hi']
        refine ih htn.le i ?_
        have h2 : (i : ℕ) ≠ (Fin.rev ⟨t, htn⟩ : Fin n) := fun h => hi' (Fin.ext h)
        rw [Fin.val_rev] at h2
        simp only at h2
        omega
  exact key n le_rfl i (by omega)

end Loop

section Field

variable {F : Type*} [Field F] {n : ℕ}

/-- The leading principal minor of order `k`: the determinant of the upper left `k × k` block. -/
def leadingMinor (A : Matrix (Fin n) (Fin n) F) (k : ℕ) (h : k ≤ n) : F :=
  (A.submatrix (Fin.castLE h) (Fin.castLE h)).det

/-- The pivot that the elimination over `F` meets at row `k`. -/
def pivot (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (k : Fin n) : F :=
  (forward A b k).1 k k

variable {A : Matrix (Fin n) (Fin n) F} {b : Fin n → F}

/-- Past nonzero pivots, the entries below the diagonal vanish in the finished columns. -/
theorem forward_eq_zero {c : ℕ} (hp : ∀ k : Fin n, (k : ℕ) < c → pivot A b k ≠ 0) {i j : Fin n}
    (hj : (j : ℕ) < c) (hji : j < i) : (forward A b c).1 i j = 0 := by
  induction c with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ c ih =>
    have ih' := ih fun k hk => hp k (hk.trans c.lt_succ_self)
    by_cases hn : c < n
    · rw [forward_succ A b ⟨c, hn⟩]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact (ite_eq_right fun hc => absurd hc.2 (not_le_of_gt h)).trans (ih' h)
      · obtain rfl : j = ⟨c, hn⟩ := Fin.ext h
        have h0 : (forward A b c).1 ⟨c, hn⟩ ⟨c, hn⟩ ≠ 0 := hp ⟨c, hn⟩ c.lt_succ_self
        refine (ite_eq_left ⟨hji, le_rfl⟩).trans ?_
        rw [inv_mul_cancel_right₀ h0, sub_self]
    · rw [forward, dite_eq_right hn]
      exact ih' (by omega)

/-- Past nonzero pivots, a pass adds a multiple of the pivot row to each full row below it. -/
theorem forward_succ_apply {c : Fin n} (hp : ∀ k : Fin n, k < c → pivot A b k ≠ 0)
    (i j : Fin n) :
    (forward A b (c + 1)).1 i j = (forward A b c).1 i j +
      (if c < i then -((forward A b c).1 i c * ((forward A b c).1 c c)⁻¹) else 0) *
        (forward A b c).1 c j := by
  rw [forward_succ]
  by_cases hi : c < i
  · by_cases hj : c ≤ j
    · refine (ite_eq_left ⟨hi, hj⟩).trans ?_
      rw [ite_eq_left hi]
      ring
    · refine (ite_eq_right fun h => hj h.2).trans ?_
      rw [forward_eq_zero (i := c) (j := j) hp (not_le.mp hj) (not_le.mp hj), mul_zero, add_zero]
  · refine (ite_eq_right fun h => hi h.1).trans ?_
    rw [ite_eq_right hi, zero_mul, add_zero]

/-- Past nonzero pivots, the passes preserve every leading principal minor. -/
theorem leadingMinor_forward {c : ℕ} (hp : ∀ k : Fin n, (k : ℕ) < c → pivot A b k ≠ 0) (k : ℕ)
    (h : k ≤ n) : leadingMinor (forward A b c).1 k h = leadingMinor A k h := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [← ih fun k hk => hp k (hk.trans c.lt_succ_self)]
    by_cases hn : c < n
    · have happ := forward_succ_apply (A := A) (b := b) (c := ⟨c, hn⟩)
        fun k hk => hp k (Nat.lt_succ_of_lt hk)
      by_cases hk : c < k
      · refine Matrix.det_eq_of_forall_row_eq_smul_add_const
          (fun i => if (⟨c, hn⟩ : Fin n) < Fin.castLE h i then
            -((forward A b c).1 (Fin.castLE h i) ⟨c, hn⟩ *
              ((forward A b c).1 ⟨c, hn⟩ ⟨c, hn⟩)⁻¹) else 0) ⟨c, hk⟩ ?_ fun i j => ?_
        · exact ite_eq_right (lt_irrefl _)
        · exact happ _ _
      · have : ∀ i : Fin k, Fin.castLE h i ≤ (⟨c, hn⟩ : Fin n) := fun i =>
          (i.isLt.trans_le (not_lt.mp hk)).le
        refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, forward_succ A b ⟨c, hn⟩,
          (step_of_le (this i) _).1]
    · rw [forward, dite_eq_right hn]

/-- Past nonzero pivots, the leading principal minor of order `k ≤ c + 1` is the product of the
first `k` pivots. -/
theorem leadingMinor_eq_prod {c : ℕ} (hp : ∀ k : Fin n, (k : ℕ) < c → pivot A b k ≠ 0) {k : ℕ}
    (h : k ≤ n) (hk : k ≤ c + 1) :
    leadingMinor A k h = ∏ i : Fin k, pivot A b (Fin.castLE h i) := by
  rw [← leadingMinor_forward hp, leadingMinor, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : ((Fin.castLE h i : Fin n) : ℕ) ≤ c := Nat.lt_succ_iff.mp (i.isLt.trans_le hk)
    exact congrFun (forward_row A b _ hi).1 _
  · intro i j hji
    have h1 : (j : ℕ) < i := hji
    exact forward_eq_zero hp (show (j : ℕ) < c by omega) hji

/-- Every pivot is nonzero exactly when every leading principal minor is. -/
theorem pivot_ne_zero_iff :
    (∀ k, pivot A b k ≠ 0) ↔ ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0 := by
  constructor
  · intro hp k h
    rw [leadingMinor_eq_prod (c := n) (fun k _ => hp k) h (h.trans n.le_succ)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp _
  · intro hm k
    induction k using WellFoundedLT.induction with
    | _ k ih =>
      have h := hm (k + 1) k.isLt
      rw [leadingMinor_eq_prod (c := k) ih k.isLt le_rfl] at h
      exact Finset.prod_ne_zero_iff.mp h ⟨k, k.val.lt_succ_self⟩ (Finset.mem_univ _)

/-- Past nonzero pivots, a solution of the system solves the reduced system. -/
theorem forward_mulVec {c : ℕ} (hp : ∀ k : Fin n, (k : ℕ) < c → pivot A b k ≠ 0) {x : Fin n → F}
    (hx : A.mulVec x = b) : (forward A b c).1.mulVec x = (forward A b c).2 := by
  induction c with
  | zero => exact hx
  | succ c ih =>
    have ih' := ih fun k hk => hp k (hk.trans c.lt_succ_self)
    by_cases hn : c < n
    · have happ := forward_succ_apply (A := A) (b := b) (c := ⟨c, hn⟩)
        fun k hk => hp k (Nat.lt_succ_of_lt hk)
      funext i
      have hi := congrFun ih' i
      have hc := congrFun ih' ⟨c, hn⟩
      simp only [Matrix.mulVec, dotProduct] at hi hc ⊢
      simp only [happ, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hi, hc, forward_succ A b ⟨c, hn⟩]
      by_cases hci : (⟨c, hn⟩ : Fin n) < i
      · refine Eq.trans ?_ (ite_eq_left hci).symm
        rw [ite_eq_left hci]
        ring
      · refine Eq.trans ?_ (ite_eq_right hci).symm
        rw [ite_eq_right hci, zero_mul, add_zero]
    · rw [forward, dite_eq_right hn]
      exact ih'

/-- Over the field, the row total is a difference with one sum. -/
theorem rowTotal_eq_sub_sum (m : Matrix (Fin n) (Fin n) F) (v x : Fin n → F) (i : Fin n) :
    rowTotal m v x i = v i - ∑ j, if i < j then m i j * x j else 0 := by
  have key : ∀ (l : List (Fin n)) (s : F),
      (l.filter (i < ·)).foldl (fun s j => s - m i j * x j) s =
        s - (l.map fun j => if i < j then m i j * x j else 0).sum := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons a l ih =>
      intro s
      by_cases ha : i < a
      · simp [ha, ih, sub_sub]
      · simp [ha, ih]
  rw [rowTotal, key, Fin.sum_univ_def]

end Field

section Extension

variable {F R : Type*} [Field F] [Sub R] [Mul R] [Inv R]

/-- The properties of an arithmetic with error elements over a field that the elimination reads:
`ι` embeds the field with its subtraction, its product and its inverses of nonzero elements, the
reciprocal of zero lies outside the field, and a difference or a product with an operand outside the
field lies outside it. The reciprocal of an element outside the field is unconstrained. -/
structure ErrorExtension (ι : F → R) : Prop where
  injective : Function.Injective ι
  map_sub : ∀ a b, ι (a - b) = ι a - ι b
  map_mul : ∀ a b, ι (a * b) = ι a * ι b
  map_inv : ∀ a, a ≠ 0 → ι a⁻¹ = (ι a)⁻¹
  inv_zero : (ι 0)⁻¹ ∉ Set.range ι
  of_sub : ∀ r s, r - s ∈ Set.range ι → r ∈ Set.range ι ∧ s ∈ Set.range ι
  of_mul : ∀ r s, r * s ∈ Set.range ι → r ∈ Set.range ι ∧ s ∈ Set.range ι

variable {ι : F → R} {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {b : Fin n → F}

namespace ErrorExtension

/-- Past nonzero pivots, the passes over the extension are the images of the passes over `F`. -/
theorem forward_map (hι : ErrorExtension ι) {c : ℕ}
    (hp : ∀ k : Fin n, (k : ℕ) < c → pivot A b k ≠ 0) :
    forward (A.map ι) (fun i => ι (b i)) c =
      ((forward A b c).1.map ι, fun i => ι ((forward A b c).2 i)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have ih' := ih fun k hk => hp k (hk.trans c.lt_succ_self)
    by_cases hn : c < n
    · have h0 : (forward A b c).1 ⟨c, hn⟩ ⟨c, hn⟩ ≠ 0 := hp ⟨c, hn⟩ c.lt_succ_self
      rw [forward_succ _ _ ⟨c, hn⟩, forward_succ _ _ ⟨c, hn⟩, ih']
      refine Prod.ext (Matrix.ext fun i j => ?_) (funext fun i => ?_)
      · simp only [step, Matrix.map_apply, Matrix.of_apply]
        split_ifs
        · rw [hι.map_sub, hι.map_mul, hι.map_mul, hι.map_inv _ h0]
        · rfl
      · simp only [step, Matrix.map_apply]
        split_ifs
        · rw [hι.map_sub, hι.map_mul, hι.map_mul, hι.map_inv _ h0]
        · rfl
    · rw [forward, dite_eq_right hn, forward, dite_eq_right hn]
      exact ih'

/-- With every leading principal minor nonzero, the loop over the extension returns the image of
`A⁻¹ b`. -/
theorem solve_eq [Zero R] (hι : ErrorExtension ι)
    (hm : ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0) (i : Fin n) :
    solve (A.map ι) (fun i => ι (b i)) i = ι (A⁻¹.mulVec b i) := by
  have hp : ∀ k, pivot A b k ≠ 0 := pivot_ne_zero_iff.mpr hm
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (hm n le_rfl)
  have hx : A.mulVec (A⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  generalize A⁻¹.mulVec b = x at hx ⊢
  have hU := forward_mulVec (c := n) (fun k _ => hp k) hx
  have hf := hι.forward_map (c := n) (A := A) (b := b) fun k _ => hp k
  induction i using WellFoundedGT.induction with
  | _ i ih =>
    have hd : (forward A b n).1 i i ≠ 0 := by
      rw [(forward_row A b i i.isLt.le).1]
      exact hp i
    have htot : rowTotal ((forward A b n).1.map ι) (fun i => ι ((forward A b n).2 i))
        (fun j => ι (x j)) i = ι (rowTotal (forward A b n).1 (forward A b n).2 x i) := by
      refine List.foldl_hom ι fun s j => ?_
      rw [hι.map_sub, hι.map_mul, Matrix.map_apply]
    have hrow : rowTotal (forward A b n).1 (forward A b n).2 x i = (forward A b n).1 i i * x i := by
      rw [rowTotal_eq_sub_sum, ← congrFun hU i, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with h | h
        · rw [forward_eq_zero (fun k _ => hp k) j.isLt h, zero_mul, ite_eq_right h.not_gt, sub_zero]
        · rw [ite_eq_left h, sub_self]
      · exact fun h => absurd (Finset.mem_univ i) h
    unfold solve at ih ⊢
    rw [hf] at ih ⊢
    rw [back_apply, rowTotal_congr (y := fun j => ι (x j)) ih, htot]
    change ι _ * (ι ((forward A b n).1 i i))⁻¹ = _
    rw [← hι.map_inv _ hd, ← hι.map_mul, hrow, mul_comm, inv_mul_cancel_left₀ hd]

omit [Field F] [Inv R] in
/-- A row total inside the field has its right side and each earlier component there. -/
theorem of_rowTotal {ι : F → R}
    (hs : ∀ r s, r - s ∈ Set.range ι → r ∈ Set.range ι ∧ s ∈ Set.range ι)
    (hm : ∀ r s, r * s ∈ Set.range ι → r ∈ Set.range ι ∧ s ∈ Set.range ι)
    {m : Matrix (Fin n) (Fin n) R} {v x : Fin n → R} {i : Fin n}
    (h : rowTotal m v x i ∈ Set.range ι) :
    v i ∈ Set.range ι ∧ ∀ j, i < j → x j ∈ Set.range ι := by
  have key : ∀ (l : List (Fin n)) (s : R), l.foldl (fun s j => s - m i j * x j) s ∈ Set.range ι →
      s ∈ Set.range ι ∧ ∀ j ∈ l, x j ∈ Set.range ι := by
    intro l
    induction l with
    | nil => exact fun s h => ⟨h, by simp⟩
    | cons a l ih =>
      intro s h
      obtain ⟨h1, h2⟩ := ih _ h
      refine ⟨(hs _ _ h1).1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (hm _ _ (hs _ _ h1).2).2
      · exact h2 j hj
  obtain ⟨h1, h2⟩ := key _ _ h
  exact ⟨h1, fun j hj => h2 j (by simpa using hj)⟩

/-- A right side outside the field stays outside it through the later passes. -/
theorem forward_snd_notMem (hι : ErrorExtension ι) {M : Matrix (Fin n) (Fin n) R} {v : Fin n → R}
    {i : Fin n} {c d : ℕ} (hcd : c ≤ d) (h : (forward M v c).2 i ∉ Set.range ι) :
    (forward M v d).2 i ∉ Set.range ι := by
  induction d, hcd using Nat.le_induction with
  | base => exact h
  | succ d _ ih =>
    by_cases hn : d < n
    · rw [forward_succ M v ⟨d, hn⟩]
      simp only [step]
      split_ifs
      · exact fun h' => ih (hι.of_sub _ _ h').1
      · exact ih
    · rw [forward, dite_eq_right hn]
      exact ih

/-- With a zero among the leading principal minors, no component of the output lies in the field.
At the first zero pivot `k` the reciprocal leaves the field. It enters the last right side when
`k < n - 1` and is the reciprocal of the last pivot when `k = n - 1`, so the last component leaves
the field, and back substitution carries it to every other component. -/
theorem solve_notMem_range [Zero R] (hι : ErrorExtension ι)
    (hm : ¬ ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0) (i : Fin n) :
    solve (A.map ι) (fun i => ι (b i)) i ∉ Set.range ι := by
  rw [← pivot_ne_zero_iff (b := b), not_forall] at hm
  obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min {k | pivot A b k = 0}
    (hm.imp fun _ h => not_not.mp h)
  have hf := hι.forward_map (c := k) (A := A) (b := b) fun j hj hz => hmin j hz hj
  have hpiv : ((forward (A.map ι) (fun i => ι (b i)) k).1 k k)⁻¹ ∉ Set.range ι := by
    have h0 : (forward A b k).1 k k = 0 := hk
    rw [hf]
    change (ι ((forward A b k).1 k k))⁻¹ ∉ _
    rw [h0]
    exact hι.inv_zero
  have hpos : 0 < n := k.pos
  have hlast : solve (A.map ι) (fun i => ι (b i)) ⟨n - 1, by omega⟩ ∉ Set.range ι := by
    intro h
    rw [solve, back_apply] at h
    obtain ⟨h1, h2⟩ := hι.of_mul _ _ h
    rcases (show k ≤ ⟨n - 1, by omega⟩ from Nat.le_sub_one_of_lt k.isLt).eq_or_lt with hkl | hkl
    · rw [← hkl, (forward_row _ _ k k.isLt.le).1] at h2
      exact hpiv h2
    · refine hι.forward_snd_notMem (c := k + 1) k.isLt ?_ (of_rowTotal hι.of_sub hι.of_mul h1).1
      rw [forward_succ]
      simp only [step, ite_eq_left hkl]
      exact fun h' => hpiv (hι.of_mul _ _ (hι.of_mul _ _ (hι.of_sub _ _ h').2).1).2
  rcases (show i ≤ ⟨n - 1, by omega⟩ from Nat.le_sub_one_of_lt i.isLt).eq_or_lt with hil | hil
  · rw [hil]
    exact hlast
  · intro h
    rw [solve, back_apply] at h
    exact hlast ((of_rowTotal hι.of_sub hι.of_mul (hι.of_mul _ _ h).1).2 _ hil)

/-- Every component of the output lies in the field exactly when every leading principal minor is
nonzero. -/
theorem solve_mem_range_iff [Zero R] (hι : ErrorExtension ι) :
    (∀ i, solve (A.map ι) (fun i => ι (b i)) i ∈ Set.range ι) ↔
      ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0 := by
  refine ⟨fun h => ?_, fun hm i => ⟨_, (hι.solve_eq hm i).symm⟩⟩
  by_contra hm
  obtain ⟨k, _⟩ := not_forall.mp (mt (pivot_ne_zero_iff (b := b)).mp hm)
  exact hι.solve_notMem_range hm k (h k)

/-- The output is the image of `x` exactly when every leading principal minor is nonzero and `x`
solves the system, which then has no other solution since `ι` is injective. -/
theorem solve_eq_iff [Zero R] (hι : ErrorExtension ι) {x : Fin n → F} :
    (∀ i, solve (A.map ι) (fun i => ι (b i)) i = ι (x i)) ↔
      (∀ k (h : k ≤ n), leadingMinor A k h ≠ 0) ∧ A.mulVec x = b := by
  have hsol : (∀ k (h : k ≤ n), leadingMinor A k h ≠ 0) → A.mulVec (A⁻¹.mulVec b) = b := by
    intro hm
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (hm n le_rfl)),
      Matrix.one_mulVec]
  constructor
  · intro h
    have hm := hι.solve_mem_range_iff.mp fun i => ⟨x i, (h i).symm⟩
    have hx : A⁻¹.mulVec b = x := funext fun i => hι.injective ((hι.solve_eq hm i).symm.trans (h i))
    exact ⟨hm, hx ▸ hsol hm⟩
  · rintro ⟨hm, hx⟩ i
    rw [hι.solve_eq hm,
      Matrix.mulVec_injective_of_det_ne_zero (hm n le_rfl) ((hsol hm).trans hx.symm)]

end ErrorExtension

end Extension

section Wheel

variable (F : Type*) [Field F]

/-- Two pairs are equivalent when nonzero multiples of them agree. -/
def Wheel.setoid : Setoid (F × F) where
  r p q := ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ s * p.1 = t * q.1 ∧ s * p.2 = t * q.2
  iseqv :=
    { refl := fun _ => ⟨1, 1, one_ne_zero, one_ne_zero, rfl, rfl⟩
      symm := fun ⟨s, t, hs, ht, h1, h2⟩ => ⟨t, s, ht, hs, h1.symm, h2.symm⟩
      trans := fun {p q r} ⟨s, t, hs, ht, h1, h2⟩ ⟨s', t', hs', ht', h1', h2'⟩ =>
        ⟨s' * s, t * t', mul_ne_zero hs' hs, mul_ne_zero ht ht', by
          rw [mul_assoc, h1, mul_left_comm, h1', mul_assoc], by
          rw [mul_assoc, h2, mul_left_comm, h2', mul_assoc]⟩ }

/-- The wheel of fractions of a field, with the nonzero elements as denominators. -/
def Wheel : Type _ := Quotient (Wheel.setoid F)

variable {F}

namespace Wheel

/-- The class `[x, y]`. -/
def mk (x y : F) : Wheel F := Quotient.mk (setoid F) (x, y)

/-- The class `[a, 1]` of a field element. -/
def of (a : F) : Wheel F := mk a 1

/-- Infinity, the class `[1, 0]`, which is the reciprocal of zero. -/
def inf : Wheel F := mk 1 0

/-- Bottom, the class `[0, 0]`, which is the product of zero and its reciprocal. -/
def bot : Wheel F := mk 0 0

instance : Zero (Wheel F) := ⟨of 0⟩

instance : One (Wheel F) := ⟨of 1⟩

instance : Add (Wheel F) :=
  ⟨Quotient.map₂ (fun p q => (p.1 * q.2 + q.1 * p.2, p.2 * q.2)) (by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨s, t, hs, ht, h1, h2⟩ ⟨u, v⟩ ⟨u', v'⟩ ⟨s', t', hs', ht', h1', h2'⟩
    dsimp only at h1 h2 h1' h2' ⊢
    refine ⟨s * s', t * t', mul_ne_zero hs hs', mul_ne_zero ht ht', ?_, ?_⟩
    · linear_combination (s' * v) * h1 + (t * x') * h2' + (s' * u) * h2 + (t * y') * h1'
    · linear_combination (s' * v) * h2 + (t * y') * h2')⟩

instance : Mul (Wheel F) :=
  ⟨Quotient.map₂ (fun p q => (p.1 * q.1, p.2 * q.2)) (by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨s, t, hs, ht, h1, h2⟩ ⟨u, v⟩ ⟨u', v'⟩ ⟨s', t', hs', ht', h1', h2'⟩
    dsimp only at h1 h2 h1' h2' ⊢
    refine ⟨s * s', t * t', mul_ne_zero hs hs', mul_ne_zero ht ht', ?_, ?_⟩
    · linear_combination (s' * u) * h1 + (t * x') * h1'
    · linear_combination (s' * v) * h2 + (t * y') * h2')⟩

instance : Neg (Wheel F) :=
  ⟨Quotient.map (fun p => (-p.1, p.2)) fun _ _ ⟨s, t, hs, ht, h1, h2⟩ =>
    ⟨s, t, hs, ht, by dsimp only; linear_combination -h1, h2⟩⟩

instance : Sub (Wheel F) := ⟨fun w z => w + -z⟩

instance : Inv (Wheel F) :=
  ⟨Quotient.map (fun p => (p.2, p.1)) fun _ _ ⟨s, t, hs, ht, h1, h2⟩ => ⟨s, t, hs, ht, h2, h1⟩⟩

theorem ind {P : Wheel F → Prop} (h : ∀ x y, P (mk x y)) (w : Wheel F) : P w :=
  Quotient.ind (fun p => h p.1 p.2) w

theorem mk_eq_mk {x y x' y' : F} :
    mk x y = mk x' y' ↔ ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ s * x = t * x' ∧ s * y = t * y' :=
  Quotient.eq (r := setoid F)

theorem mk_add_mk (x y x' y' : F) : mk x y + mk x' y' = mk (x * y' + x' * y) (y * y') := rfl

theorem mk_sub_mk (x y x' y' : F) : mk x y - mk x' y' = mk (x * y' + -x' * y) (y * y') := rfl

theorem mk_mul_mk (x y x' y' : F) : mk x y * mk x' y' = mk (x * x') (y * y') := rfl

theorem inv_mk (x y : F) : (mk x y)⁻¹ = mk y x := rfl

theorem inv_of_zero : (of (0 : F))⁻¹ = inf := rfl

theorem zero_mul_inv_zero : (0 : Wheel F) * 0⁻¹ = bot := by
  change mk (0 * 1) (1 * 0) = mk 0 0
  rw [zero_mul, mul_zero]

theorem of_injective : Function.Injective (of : F → Wheel F) := by
  intro a b h
  obtain ⟨s, t, hs, -, h1, h2⟩ := mk_eq_mk.mp h
  rw [mul_one, mul_one] at h2
  rw [← h2] at h1
  exact mul_left_cancel₀ hs h1

theorem mk_eq_of (x : F) {y : F} (hy : y ≠ 0) : mk x y = of (x / y) :=
  mk_eq_mk.mpr ⟨1, y, one_ne_zero, hy, by rw [one_mul, mul_div_cancel₀ _ hy], by ring⟩

/-- An element is finite when it is a field element. -/
def IsFinite (w : Wheel F) : Prop := w ∈ Set.range of

/-- The finite classes are those with a nonzero second coordinate. -/
theorem isFinite_mk {x y : F} : IsFinite (mk x y) ↔ y ≠ 0 := by
  refine ⟨?_, fun h => ⟨_, (mk_eq_of x h).symm⟩⟩
  rintro ⟨a, h⟩ rfl
  obtain ⟨s, t, hs, -, -, h2⟩ := mk_eq_mk.mp h
  rw [mul_one, mul_zero] at h2
  exact hs h2

/-- An element outside the field is infinity or bottom. -/
theorem eq_inf_or_eq_bot {w : Wheel F} (h : ¬ IsFinite w) : w = inf ∨ w = bot := by
  induction w using ind with
  | _ x y =>
    obtain rfl : y = 0 := not_not.mp (mt isFinite_mk.mpr h)
    by_cases hx : x = 0
    · exact Or.inr (by rw [hx, bot])
    · exact Or.inl (mk_eq_mk.mpr ⟨1, x, one_ne_zero, hx, by ring, by ring⟩)

theorem inf_ne_bot : (inf : Wheel F) ≠ bot := by
  intro h
  obtain ⟨s, t, hs, -, h1, -⟩ := mk_eq_mk.mp h
  rw [mul_one, mul_zero] at h1
  exact hs h1

/-! Carlström's axioms (Definition 1.1), numbered as there; `x / y` is `x * y⁻¹`. -/

section Axioms

variable (x y z : Wheel F)

/-- Axiom (1): addition is a commutative monoid with unit `0`. -/
theorem add_monoid_laws : x + y + z = x + (y + z) ∧ x + y = y + x ∧ x + 0 = x := by
  induction x using ind with | _ x x' =>
  induction y using ind with | _ y y' =>
  induction z using ind with | _ z z' =>
  refine ⟨congrArg₂ mk ?_ ?_, congrArg₂ mk ?_ ?_, congrArg₂ mk ?_ ?_⟩ <;> ring

/-- Axiom (2): multiplication is a commutative monoid with unit `1`, and the reciprocal is an
involution of it. -/
theorem mul_monoid_laws :
    x * y * z = x * (y * z) ∧ x * y = y * x ∧ x * 1 = x ∧ x⁻¹⁻¹ = x ∧ (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  induction x using ind with | _ x x' =>
  induction y using ind with | _ y y' =>
  induction z using ind with | _ z z' =>
  refine ⟨congrArg₂ mk ?_ ?_, congrArg₂ mk ?_ ?_, congrArg₂ mk ?_ ?_, rfl, rfl⟩ <;> ring

/-- Axiom (3). -/
theorem add_mul_add_zero_mul : (x + y) * z + 0 * z = x * z + y * z := by
  induction x using ind with | _ x x' =>
  induction y using ind with | _ y y' =>
  induction z using ind with | _ z z' =>
  refine congrArg₂ mk ?_ ?_ <;> ring

/-- Axiom (4). -/
theorem div_add_add_zero_mul : x * y⁻¹ + z + 0 * y = (x + y * z) * y⁻¹ := by
  induction x using ind with | _ x x' =>
  induction y using ind with | _ y y' =>
  induction z using ind with | _ z z' =>
  refine congrArg₂ mk ?_ ?_ <;> ring

/-- Axiom (5). -/
theorem zero_mul_zero : (0 : Wheel F) * 0 = 0 := by
  refine congrArg₂ mk ?_ ?_ <;> ring

/-- Axiom (6). -/
theorem add_zero_mul_mul : (x + 0 * y) * z = x * z + 0 * y := by
  induction x using ind with | _ x x' =>
  induction y using ind with | _ y y' =>
  induction z using ind with | _ z z' =>
  refine congrArg₂ mk ?_ ?_ <;> ring

/-- Axiom (7). -/
theorem inv_add_zero_mul : (x + 0 * y)⁻¹ = x⁻¹ + 0 * y := by
  induction x using ind with | _ x x' =>
  induction y using ind with | _ y y' =>
  refine congrArg₂ mk ?_ ?_ <;> ring

/-- Axiom (8). -/
theorem add_zero_div_zero : x + 0 * 0⁻¹ = 0 * 0⁻¹ := by
  induction x using ind with | _ x x' =>
  refine congrArg₂ mk ?_ ?_ <;> ring

end Axioms

/-- The wheel extends its field by error elements in the sense the elimination reads. -/
theorem errorExtension : ErrorExtension (of : F → Wheel F) where
  injective := of_injective
  map_sub a b := by
    refine congrArg₂ mk ?_ ?_ <;> ring
  map_mul a b := by
    refine congrArg₂ mk rfl ?_
    ring
  map_inv a ha := by
    rw [show (of a)⁻¹ = mk 1 a from rfl, mk_eq_of _ ha, one_div]
  inv_zero := fun h => isFinite_mk.mp (show IsFinite (mk (1 : F) 0) from h) rfl
  of_sub r s := by
    induction r using ind with | _ x y =>
    induction s using ind with | _ x' y' =>
    intro h
    have := mul_ne_zero_iff.mp (isFinite_mk.mp (show IsFinite (mk _ (y * y')) from h))
    exact ⟨isFinite_mk.mpr this.1, isFinite_mk.mpr this.2⟩
  of_mul r s := by
    induction r using ind with | _ x y =>
    induction s using ind with | _ x' y' =>
    intro h
    have := mul_ne_zero_iff.mp (isFinite_mk.mp (show IsFinite (mk _ (y * y')) from h))
    exact ⟨isFinite_mk.mpr this.1, isFinite_mk.mpr this.2⟩

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

/-- Elimination over the wheel gives finite components alone exactly when every leading principal
minor is nonzero. -/
theorem isFinite_solve_iff :
    (∀ i, IsFinite (solve (A.map of) (fun i => of (b i)) i)) ↔
      ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0 :=
  errorExtension.solve_mem_range_iff

/-- With a zero among the leading principal minors, no component is finite. -/
theorem not_isFinite_solve (hm : ¬ ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0) (i : Fin n) :
    ¬ IsFinite (solve (A.map of) (fun i => of (b i)) i) :=
  errorExtension.solve_notMem_range hm i

/-- With every leading principal minor nonzero, the output is the unique solution `A⁻¹ b`. -/
theorem solve_eq (hm : ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0) (i : Fin n) :
    solve (A.map of) (fun i => of (b i)) i = of (A⁻¹.mulVec b i) :=
  errorExtension.solve_eq hm i

/-- The output is the vector `x` over the field exactly when every leading principal minor is
nonzero and `x` solves the system. -/
theorem solve_eq_iff (x : Fin n → F) :
    (∀ i, solve (A.map of) (fun i => of (b i)) i = of (x i)) ↔
      (∀ k (h : k ≤ n), leadingMinor A k h ≠ 0) ∧ A.mulVec x = b :=
  errorExtension.solve_eq_iff

end Wheel

end Wheel

section CommonMeadow

/-- The common meadow of a field: the field and one error, `none`, that absorbs every operation. -/
def CommonMeadow (F : Type*) : Type _ := Option F

variable {F : Type*} [Field F] [DecidableEq F]

namespace CommonMeadow

/-- A field element of the common meadow. -/
def of (a : F) : CommonMeadow F := some a

/-- The error of the common meadow. -/
def error : CommonMeadow F := none

instance : Zero (CommonMeadow F) := ⟨of 0⟩

instance : Add (CommonMeadow F) := ⟨Option.map₂ (· + ·)⟩

instance : Sub (CommonMeadow F) := ⟨Option.map₂ (· - ·)⟩

instance : Mul (CommonMeadow F) := ⟨Option.map₂ (· * ·)⟩

/-- The reciprocal: the inverse of a nonzero field element, and the error at zero and at the
error. -/
instance : Inv (CommonMeadow F) :=
  ⟨fun w => Option.bind w fun a => if a = 0 then none else some a⁻¹⟩

omit [Field F] [DecidableEq F] in
theorem notMem_range_iff {w : CommonMeadow F} : w ∉ Set.range of ↔ w = error := by
  cases w with
  | none => exact ⟨fun _ => rfl, fun _ ⟨_, h⟩ => Option.some_ne_none _ h⟩
  | some a => exact ⟨fun h => absurd ⟨a, rfl⟩ h, fun h => absurd h (Option.some_ne_none a)⟩

theorem inv_of_zero : (of (0 : F))⁻¹ = error := ite_eq_left rfl

theorem inv_error : (error : CommonMeadow F)⁻¹ = error := rfl

theorem inv_of {a : F} (ha : a ≠ 0) : (of a)⁻¹ = of a⁻¹ := ite_eq_right ha

/-- The common meadow extends its field by an error element in the sense the elimination reads. -/
theorem errorExtension : ErrorExtension (of : F → CommonMeadow F) where
  injective := Option.some_injective F
  map_sub _ _ := rfl
  map_mul _ _ := rfl
  map_inv _ ha := (inv_of ha).symm
  inv_zero := notMem_range_iff.mpr inv_of_zero
  of_sub r s h := by
    cases r with
    | none => exact absurd h (notMem_range_iff.mpr rfl)
    | some a =>
      cases s with
      | none => exact absurd h (notMem_range_iff.mpr rfl)
      | some c => exact ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩
  of_mul r s h := by
    cases r with
    | none => exact absurd h (notMem_range_iff.mpr rfl)
    | some a =>
      cases s with
      | none => exact absurd h (notMem_range_iff.mpr rfl)
      | some c => exact ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩

end CommonMeadow

namespace Wheel

/-- The map to the common meadow: a finite element to its value, infinity and bottom to the
error. -/
def toMeadow : Wheel F → CommonMeadow F :=
  Quotient.lift (fun p => if p.2 = 0 then CommonMeadow.error else CommonMeadow.of (p.1 / p.2)) (by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨s, t, hs, ht, h1, h2⟩
    simp only at h1 h2 ⊢
    by_cases hy : y = 0
    · have hy' : y' = 0 := by simpa [hy, ht] using h2.symm
      rw [ite_eq_left hy, ite_eq_left hy']
    · have hy' : y' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at h2
        exact mul_ne_zero hs hy h2
      rw [ite_eq_right hy, ite_eq_right hy', ← mul_div_mul_left x y hs, h1, h2,
        mul_div_mul_left x' y' ht])

theorem toMeadow_mk_zero (x : F) : toMeadow (mk x 0) = CommonMeadow.error := ite_eq_left rfl

theorem toMeadow_mk (x : F) {y : F} (hy : y ≠ 0) :
    toMeadow (mk x y) = CommonMeadow.of (x / y) := ite_eq_right hy

theorem toMeadow_of (a : F) : toMeadow (of a) = CommonMeadow.of a := by
  rw [of, toMeadow_mk a one_ne_zero, div_one]

theorem toMeadow_eq_error {w : Wheel F} (h : ¬ IsFinite w) : toMeadow w = CommonMeadow.error := by
  rcases eq_inf_or_eq_bot h with rfl | rfl <;> exact toMeadow_mk_zero _

/-- The map to the common meadow commutes with the reciprocal exactly away from infinity, where
`inf⁻¹ = 0` and the reciprocal of the error is the error. -/
theorem toMeadow_inv_iff (w : Wheel F) : toMeadow w⁻¹ = (toMeadow w)⁻¹ ↔ w ≠ inf := by
  by_cases hw : IsFinite w
  · obtain ⟨a, rfl⟩ := hw
    refine iff_of_true ?_ fun h => isFinite_mk.mp (show IsFinite (mk (1 : F) 0) from ⟨a, h⟩) rfl
    by_cases ha : a = 0
    · rw [ha, inv_of_zero, toMeadow_of, CommonMeadow.inv_of_zero, inf, toMeadow_mk_zero]
    · rw [toMeadow_of, CommonMeadow.inv_of ha, of, inv_mk, toMeadow_mk _ ha, one_div]
  · rw [toMeadow_eq_error hw, CommonMeadow.inv_error]
    rcases eq_inf_or_eq_bot hw with rfl | rfl
    · refine iff_of_false ?_ fun h => h rfl
      rw [inf, inv_mk, toMeadow_mk _ one_ne_zero]
      exact Option.some_ne_none _
    · exact iff_of_true (toMeadow_mk_zero 0) inf_ne_bot.symm

/-- The image of the wheel output under `toMeadow` is the output of the same loop over the common
meadow, for every matrix and every right side. -/
theorem toMeadow_solve {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (i : Fin n) :
    toMeadow (solve (A.map of) (fun i => of (b i)) i) =
      solve (A.map CommonMeadow.of) (fun i => CommonMeadow.of (b i)) i := by
  by_cases hm : ∀ k (h : k ≤ n), leadingMinor A k h ≠ 0
  · rw [solve_eq A b hm, CommonMeadow.errorExtension.solve_eq hm, toMeadow_of]
  · rw [toMeadow_eq_error (not_isFinite_solve A b hm i)]
    exact (CommonMeadow.notMem_range_iff.mp
      (CommonMeadow.errorExtension.solve_notMem_range hm i)).symm

end Wheel

end CommonMeadow

end WheelElimination
