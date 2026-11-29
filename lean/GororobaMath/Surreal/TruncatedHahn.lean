/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Truncated Hahn series over ℚ as the surreal_algebra coefficient type

`HahnSeries` of `crates/surreal_algebra/src/hahn.rs` in gororoba-open is a finite sum of terms
`c_q t ^ q` with rational exponents and coefficients, known modulo `O(t ^ N)` for an optional
precision `N`. This file models that type. A series is a finite set `supp` of exponents, a
coefficient function `coeff` that vanishes outside `supp` and at and above the precision, and a
precision in `WithTop ℚ` (`⊤` is the `None` of the Rust `Option<Q>`: an exact series). The
addition of `WithTop ℚ` is `add_opt` of hahn.rs and its `min` is `min_opt`.

## Rust functions mirrored

* `HahnSeries::from_terms`, `zero`, `monomial`, `truncated`: `Series.fromTerms`, `Series.zero`,
  `Series.monomial`, `Series.truncated`.
* `HahnSeries::precision`, `coeff`, `terms`, `valuation`, `leading_coeff`, `order_bound`:
  the field `prec`, the field `coeff`, `Series.terms`, `Series.valuation`,
  `Series.leadingCoeff`, `Series.orderBound`.
* `Add`, `Neg`, `Sub` and `Mul` of `&HahnSeries`: the instances of `Series`. The product keeps
  the terms `c_1 c_2 t ^ (e_1 + e_2)` below the precision `min (N_a + ob b) (N_b + ob a)`, which is
  the sum `∑ e₁ ∈ a.supp, a.coeff e₁ * b.coeff (e - e₁)` of its coefficient at `e`.

`ci/compare_surreal_coefficients.sh` runs this model and the Rust type on the same inputs.

## Main results

* `Series.coeff_mul_of_lt_lead`: every coefficient of `a * b` below `v a + v b` is `0`.
* `Series.coeff_mul_lead`: the coefficient at `v a + v b` is `lead a * lead b`.
* `Series.valuation_mul_eq` and `Series.lt_valuation_mul_iff`: the valuation of the product is
  `v a + v b` exactly when the leading coefficients multiply to a nonzero rational, and exceeds
  it exactly when they multiply to zero.
* `Series.coeff_mul_toHahn`: below the precision of the product, the coefficients of `a * b`
  are those of the product of `toHahn a` and `toHahn b` in Mathlib's `HahnSeries ℚ ℚ`.
-/

@[expose] public section

namespace Surreal

/-- A truncated Hahn series (`HahnSeries` of hahn.rs). The coefficient function vanishes outside
the finite exponent set and at and above the precision. -/
structure Series where
  /-- A finite set of exponents that holds every nonzero coefficient. -/
  supp : Finset ℚ
  /-- The coefficient of `t ^ e`. -/
  coeff : ℚ → ℚ
  /-- The truncation order `N`; `⊤` marks an exact series. -/
  prec : WithTop ℚ
  coeff_of_notMem : ∀ e, e ∉ supp → coeff e = 0
  coeff_of_prec_le : ∀ e : ℚ, prec ≤ (e : WithTop ℚ) → coeff e = 0

namespace Series

/-- The series with exponent set `S` and coefficient function `f`, cut off at `N`. -/
def cut (S : Finset ℚ) (f : ℚ → ℚ) (hf : ∀ e, e ∉ S → f e = 0) (N : WithTop ℚ) : Series where
  supp := S
  coeff := fun e => if (e : WithTop ℚ) < N then f e else 0
  prec := N
  coeff_of_notMem e h := by simp only [hf e h, ite_self]
  coeff_of_prec_le e h := by
    have : ¬ (e : WithTop ℚ) < N := not_lt.2 h
    simp only [this, ite_false]

/-- `HahnSeries::from_terms`: equal exponents add and terms at or above the precision drop. -/
def fromTerms (pairs : List (ℚ × ℚ)) (prec : WithTop ℚ) : Series :=
  cut (pairs.map Prod.fst).toFinset
    (fun e => ((pairs.filter (fun p => p.1 = e)).map Prod.snd).sum)
    (fun e he => by
      have h : pairs.filter (fun p => p.1 = e) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [List.mem_toFinset, List.mem_map] at he
        simp only [decide_eq_true_eq]
        exact fun h => he ⟨p, hp, h⟩
      rw [h]
      rfl)
    prec

/-- `HahnSeries::zero`: the exact zero series. -/
def zero : Series := fromTerms [] ⊤

/-- `HahnSeries::monomial`: the exact series `c * t ^ e`. -/
def monomial (c e : ℚ) : Series := fromTerms [(e, c)] ⊤

/-- `HahnSeries::truncated`: known only modulo `O(t ^ N)` at the lower of the two orders. -/
def truncated (s : Series) (N : ℚ) : Series :=
  cut s.supp s.coeff s.coeff_of_notMem (min s.prec N)

/-- The exponents of the nonzero terms. -/
def nzSupp (s : Series) : Finset ℚ := s.supp.filter (fun e => s.coeff e ≠ 0)

/-- `HahnSeries::valuation`: the lowest exponent, `⊤` for zero. -/
def valuation (s : Series) : WithTop ℚ := s.nzSupp.min

/-- `HahnSeries::order_bound`: the valuation of a nonzero series, the precision of a zero one. -/
def orderBound (s : Series) : WithTop ℚ := if s.valuation = ⊤ then s.prec else s.valuation

/-- `HahnSeries::leading_coeff`: the coefficient at the valuation (zero for the zero series). -/
def leadingCoeff (s : Series) : ℚ :=
  s.valuation.recTopCoe 0 (fun v => s.coeff v)

/-- `HahnSeries::terms`: the nonzero terms in increasing exponent order. -/
def terms (s : Series) : List (ℚ × ℚ) :=
  (s.nzSupp.sort (· ≤ ·)).map (fun e => (e, s.coeff e))

/-- `Add`: coefficients add and the precision is the lower of the two. -/
def add (a b : Series) : Series :=
  cut (a.supp ∪ b.supp) (fun e => a.coeff e + b.coeff e)
    (fun e he => by
      rw [Finset.mem_union, not_or] at he
      rw [a.coeff_of_notMem e he.1, b.coeff_of_notMem e he.2, add_zero])
    (min a.prec b.prec)

/-- `Neg`. -/
def neg (a : Series) : Series :=
  cut a.supp (fun e => - a.coeff e)
    (fun e he => by rw [a.coeff_of_notMem e he, neg_zero]) a.prec

/-- `Sub`: `a + (-b)`. -/
def sub (a b : Series) : Series := add a (neg b)

/-- The precision of a product: `min (N_a + ob b) (N_b + ob a)`. -/
def mulPrec (a b : Series) : WithTop ℚ :=
  min (a.prec + b.orderBound) (b.prec + a.orderBound)

/-- `Mul`: the convolution of the coefficients below the precision of the product. -/
def mul (a b : Series) : Series :=
  cut (Finset.image₂ (· + ·) a.supp b.supp)
    (fun e => ∑ e₁ ∈ a.supp, a.coeff e₁ * b.coeff (e - e₁))
    (fun e he => by
      refine Finset.sum_eq_zero fun e₁ h₁ => ?_
      by_cases hb : e - e₁ ∈ b.supp
      · exact absurd (Finset.mem_image₂.2 ⟨e₁, h₁, e - e₁, hb, by ring⟩) he
      · rw [b.coeff_of_notMem _ hb, mul_zero])
    (mulPrec a b)

instance : Add Series := ⟨add⟩
instance : Neg Series := ⟨neg⟩
instance : Sub Series := ⟨sub⟩
instance : Mul Series := ⟨mul⟩

theorem coeff_mul (a b : Series) (e : ℚ) :
    (a * b).coeff e = if (e : WithTop ℚ) < mulPrec a b then
      ∑ e₁ ∈ a.supp, a.coeff e₁ * b.coeff (e - e₁) else 0 := rfl

theorem coeff_add (a b : Series) (e : ℚ) :
    (a + b).coeff e = if (e : WithTop ℚ) < min a.prec b.prec then a.coeff e + b.coeff e else 0 :=
  rfl

/-! ### Valuation -/

theorem coeff_valuation_ne {s : Series} {v : ℚ} (h : s.valuation = v) : s.coeff v ≠ 0 := by
  have hm : v ∈ s.nzSupp := Finset.mem_of_min h
  exact (Finset.mem_filter.1 hm).2

theorem coeff_eq_zero_of_lt {s : Series} {v : ℚ} (h : s.valuation = v) {e : ℚ} (he : e < v) :
    s.coeff e = 0 := by
  by_contra hne
  have hmem : e ∈ s.nzSupp := by
    refine Finset.mem_filter.2 ⟨?_, hne⟩
    by_contra hs
    exact hne (s.coeff_of_notMem e hs)
  have hle : s.valuation ≤ e := Finset.min_le hmem
  rw [h] at hle
  exact absurd (WithTop.coe_le_coe.1 hle) (not_le.2 he)

theorem mem_supp_of_coeff_ne {s : Series} {e : ℚ} (h : s.coeff e ≠ 0) : e ∈ s.supp := by
  by_contra hs
  exact h (s.coeff_of_notMem e hs)

theorem coe_lt_prec {s : Series} {v : ℚ} (h : s.valuation = v) : (v : WithTop ℚ) < s.prec := by
  by_contra hp
  exact coeff_valuation_ne h (s.coeff_of_prec_le v (not_lt.1 hp))

theorem coe_lt_add {p : WithTop ℚ} {x y : ℚ} (h : (x : WithTop ℚ) < p) :
    ((x + y : ℚ) : WithTop ℚ) < p + y := by
  induction p using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top _ |>.trans_eq (by simp)
  | coe p =>
    rw [← WithTop.coe_add]
    exact WithTop.coe_lt_coe.2 (add_lt_add_left (WithTop.coe_lt_coe.1 h) y)

/-- The precision of a product of series with valuations `va` and `vb` lies above `va + vb`. -/
theorem coe_lt_mulPrec {a b : Series} {va vb : ℚ} (ha : a.valuation = va)
    (hb : b.valuation = vb) : ((va + vb : ℚ) : WithTop ℚ) < mulPrec a b := by
  have hoa : a.orderBound = va := by simp only [orderBound, ha, WithTop.coe_ne_top, ite_false]
  have hob : b.orderBound = vb := by simp only [orderBound, hb, WithTop.coe_ne_top, ite_false]
  unfold mulPrec
  rw [hoa, hob]
  refine lt_min ?_ ?_
  · exact coe_lt_add (coe_lt_prec ha)
  · rw [add_comm va vb]
    exact coe_lt_add (coe_lt_prec hb)

/-! ### The leading-term law -/

/-- Every coefficient of `a * b` below `v a + v b` is `0`. -/
theorem coeff_mul_of_lt_lead {a b : Series} {va vb : ℚ} (ha : a.valuation = va)
    (hb : b.valuation = vb) {e : ℚ} (he : e < va + vb) : (a * b).coeff e = 0 := by
  rw [coeff_mul]
  split_ifs
  · refine Finset.sum_eq_zero fun e₁ _ => ?_
    by_cases h1 : e₁ < va
    · rw [coeff_eq_zero_of_lt ha h1, zero_mul]
    · rw [coeff_eq_zero_of_lt hb (by linarith [not_lt.1 h1]), mul_zero]
  · rfl

/-- The coefficient of `a * b` at `v a + v b` is the product of the leading coefficients. -/
theorem coeff_mul_lead {a b : Series} {va vb : ℚ} (ha : a.valuation = va)
    (hb : b.valuation = vb) : (a * b).coeff (va + vb) = a.coeff va * b.coeff vb := by
  have hlt := coe_lt_mulPrec ha hb
  rw [coeff_mul]
  simp only [hlt, ↓reduceIte]
  rw [Finset.sum_eq_single va]
  · rw [add_sub_cancel_left]
  · intro e₁ _ hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [coeff_eq_zero_of_lt ha h1, zero_mul]
    · rw [coeff_eq_zero_of_lt hb (by linarith), mul_zero]
  · intro hva
    exact absurd (mem_supp_of_coeff_ne (coeff_valuation_ne ha)) hva

/-- The valuation of a product is at least `v a + v b`. -/
theorem le_valuation_mul {a b : Series} {va vb : ℚ} (ha : a.valuation = va)
    (hb : b.valuation = vb) : ((va + vb : ℚ) : WithTop ℚ) ≤ (a * b).valuation := by
  refine Finset.le_min fun e he => ?_
  have hne : (a * b).coeff e ≠ 0 := (Finset.mem_filter.1 he).2
  have : ¬ e < va + vb := fun h => hne (coeff_mul_of_lt_lead ha hb h)
  exact WithTop.coe_le_coe.2 (not_lt.1 this)

/-- A nonzero product of the leading coefficients puts the valuation of the product at
`v a + v b`. -/
theorem valuation_mul_eq {a b : Series} {va vb : ℚ} (ha : a.valuation = va)
    (hb : b.valuation = vb) (h : a.coeff va * b.coeff vb ≠ 0) :
    (a * b).valuation = ((va + vb : ℚ) : WithTop ℚ) := by
  refine le_antisymm ?_ (le_valuation_mul ha hb)
  rw [← coeff_mul_lead ha hb] at h
  exact Finset.min_le (Finset.mem_filter.2 ⟨mem_supp_of_coeff_ne h, h⟩)

/-- The valuation of the product exceeds `v a + v b` exactly when the leading coefficients
multiply to zero. -/
theorem lt_valuation_mul_iff {a b : Series} {va vb : ℚ} (ha : a.valuation = va)
    (hb : b.valuation = vb) :
    ((va + vb : ℚ) : WithTop ℚ) < (a * b).valuation ↔ a.coeff va * b.coeff vb = 0 := by
  constructor
  · intro h
    by_contra hne
    rw [valuation_mul_eq ha hb hne] at h
    exact lt_irrefl _ h
  · intro h0
    cases hv : (a * b).valuation with
    | top => exact WithTop.coe_lt_top _
    | coe m =>
      have hv' : (a * b).valuation = (m : WithTop ℚ) := hv
      have hm : m ∈ (a * b).nzSupp := Finset.mem_of_min hv'
      have hne : (a * b).coeff m ≠ 0 := (Finset.mem_filter.1 hm).2
      have hge : va + vb ≤ m := by
        have := le_valuation_mul ha hb
        rw [hv'] at this
        exact WithTop.coe_le_coe.1 this
      have hneq : va + vb ≠ m := by
        rintro rfl
        exact hne (by rw [coeff_mul_lead ha hb, h0])
      exact WithTop.coe_lt_coe.2 (lt_of_le_of_ne hge hneq)

/-! ### Binding to Mathlib's Hahn series -/

/-- The series as an element of Mathlib's `HahnSeries ℚ ℚ` (the terms below the precision). -/
def toHahn (s : Series) : HahnSeries ℚ ℚ where
  coeff := s.coeff
  isPWO_support' :=
    (s.supp.finite_toSet.subset fun _ he => mem_supp_of_coeff_ne he).isPWO

theorem coeff_toHahn (s : Series) (e : ℚ) : (toHahn s).coeff e = s.coeff e := rfl

/-- Below the precision of the product, the coefficients of `a * b` are those of the product of
the two series in Mathlib's `HahnSeries ℚ ℚ`. -/
theorem coeff_mul_toHahn (a b : Series) {e : ℚ} (he : (e : WithTop ℚ) < mulPrec a b) :
    (a * b).coeff e = (toHahn a * toHahn b).coeff e := by
  rw [coeff_mul]
  simp only [he, ↓reduceIte]
  rw [HahnSeries.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij hne
    exact mem_supp_of_coeff_ne (left_ne_zero_of_mul hne)
  · intro ij hij hne ij' hij' hne' h
    have h1 := (Finset.mem_antidiagonal.1 hij).2.2
    have h2 := (Finset.mem_antidiagonal.1 hij').2.2
    refine Prod.ext h ?_
    have : ij.2 = e - ij.1 := by rw [← h1]; ring
    have : ij'.2 = e - ij'.1 := by rw [← h2]; ring
    simp_all
  · intro e₁ he₁ hne
    refine ⟨(e₁, e - e₁), ?_, ?_, rfl⟩
    · refine Finset.mem_antidiagonal.2 ⟨?_, ?_, by ring⟩
      · exact Function.mem_support.2 fun h =>
          hne (by rw [show a.coeff e₁ = 0 from h, zero_mul])
      · exact Function.mem_support.2 fun h =>
          hne (by rw [show b.coeff (e - e₁) = 0 from h, mul_zero])
    · exact hne
  · intro ij hij hne
    have h1 := (Finset.mem_antidiagonal.1 hij).2.2
    have : ij.2 = e - ij.1 := by rw [← h1]; ring
    simp only [coeff_toHahn, this]

end Series

end Surreal
