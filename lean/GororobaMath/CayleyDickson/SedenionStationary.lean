/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Stationary values of the normalized sedenion quartic

The two scalar entries have indices 0 and 8. The two imaginary blocks start at 1 and 9.
The pointwise trace calculation in rocq/quantum/CdSedenionGram.v gives the numerator of
`moment`. The analytic argument starts from that polynomial and tests every tangent line.
-/

@[expose] public section
noncomputable section

namespace CayleyDickson.Sedenion

abbrev Block := Fin 7 → ℝ

structure Point where
  s : ℝ
  t : ℝ
  a : Block
  b : Block

def dot (a b : Block) : ℝ := ∑ i, a i * b i

def pair (x v : Point) : ℝ := x.s * v.s + x.t * v.t + dot x.a v.a + dot x.b v.b

def area (x : Point) : ℝ := dot x.a x.a * dot x.b x.b - dot x.a x.b ^ 2

def moment (x : Point) : ℝ := (16 * pair x x ^ 2 + 32 * area x) / pair x x ^ 2

def line (x v : Point) (r : ℝ) : Point :=
  ⟨x.s + r * v.s, x.t + r * v.t, x.a + r • v.a, x.b + r • v.b⟩

def Stationary (x : Point) : Prop :=
  ∀ v, pair x v = 0 → HasDerivAt (fun r => moment (line x v r)) 0 0

def variation (x v : Point) : ℝ :=
  2 * (dot x.a v.a * dot x.b x.b + dot x.a x.a * dot x.b v.b -
    dot x.a x.b * (dot v.a x.b + dot x.a v.b))

private theorem symm_dot (a b : Block) : dot a b = dot b a := by
  simp [dot, mul_comm]

private theorem shift (a b c : Block) (r : ℝ) :
    dot a (b + r • c) = dot a b + r * dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private theorem scalar (a b : ℝ) : HasDerivAt (fun r : ℝ => a + r * b) b 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a

private theorem block (a b u w : Block) :
    HasDerivAt (fun r : ℝ => dot (a + r • u) (b + r • w)) (dot u b + dot a w) 0 := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simpa using! (scalar (a i) (u i)).mul (scalar (b i) (w i))

theorem tangent (x v : Point) (h : pair x x = 1) (hv : pair x v = 0) :
    HasDerivAt (fun r => moment (line x v r)) (32 * variation x v) 0 := by
  have A := block x.a x.a v.a v.a
  have B := block x.b x.b v.b v.b
  have C := block x.a x.b v.a v.b
  have S := scalar x.s v.s
  have T := scalar x.t v.t
  have N : HasDerivAt (fun r => pair (line x v r) (line x v r)) 0 0 := by
    have d := (((S.mul S).add (T.mul T)).add A).add B
    simp only [zero_mul, add_zero, symm_dot v.a x.a, symm_dot v.b x.b] at d
    unfold pair at hv
    convert d using 1 <;> try rfl
    linarith
  have P : HasDerivAt (fun r => area (line x v r)) (variation x v) 0 := by
    have d := (A.mul B).sub (C.pow 2)
    simp only [zero_smul, add_zero, symm_dot v.a x.a, symm_dot v.b x.b,
      Nat.cast_ofNat] at d
    convert d using 1 <;> try rfl
    unfold variation
    ring
  have Z : line x v 0 = x := by simp [line]
  have D := N.pow 2
  have E := ((D.const_mul 16).add (P.const_mul 32)).div D (by simp [Z, h])
  simpa [Z, h] using! E

theorem projected (x : Point) (h : pair x x = 1) (hs : Stationary x) (v : Point) :
    variation x v = 4 * area x * pair x v := by
  let r := -pair x v
  have ht : pair x (line v x r) = 0 := by
    have eq : pair x (line v x r) = pair x v + r * pair x x := by
      simp only [pair, line, shift]
      ring
    rw [eq, h, mul_one]
    exact add_neg_cancel _
  have d := (tangent x _ h ht).unique (hs _ ht)
  have e : variation x (line v x r) = variation x v + 4 * area x * r := by
    simp only [variation, line, area, shift]
    rw [symm_dot (v.a + r • x.a), shift, symm_dot x.b v.a, symm_dot x.b x.a]
    ring
  rw [e] at d
  unfold r at d
  linarith

private theorem critical (x : Point) (h : pair x x = 1) (hs : Stationary x) :
    area x = 0 ∨ area x = 1 / 4 := by
  by_cases hz : area x = 0
  · exact Or.inl hz
  right
  have l := projected x h hs ⟨0, 0, x.a, 0⟩
  have r := projected x h hs ⟨0, 0, 0, x.b⟩
  have m := projected x h hs ⟨0, 0, x.b, 0⟩
  have z (a : Block) : dot a 0 = 0 := by simp [dot]
  simp only [variation, pair, z, mul_zero, zero_add, add_zero, zero_mul,
    symm_dot 0 x.b] at l r m
  have n : 4 * area x ≠ 0 := mul_ne_zero (by norm_num) hz
  have ha : dot x.a x.a = 1 / 2 := by
    apply mul_left_cancel₀ n
    unfold area at l ⊢
    linarith
  have hb : dot x.b x.b = 1 / 2 := by
    apply mul_left_cancel₀ n
    unfold area at r ⊢
    linarith
  have hc : dot x.a x.b = 0 := by
    apply mul_left_cancel₀ n
    linarith
  unfold area
  rw [ha, hb, hc]
  norm_num

private theorem realize (x : Point) (r : ℝ) (h : pair x x = 1)
    (hr : 16 + 32 * area x = r) (hd : ∀ v, variation x v = 4 * area x * pair x v) :
    ∃ y, pair y y = 1 ∧ Stationary y ∧ moment y = r := by
  refine ⟨x, h, ?_, by simp [moment, h, hr]⟩
  intro v hv
  simpa [hd, hv] using tangent x v h hv

/-- The normalized trace polynomial takes exactly two stationary values on the unit sphere. -/
theorem stationary_values (r : ℝ) :
    (∃ x, pair x x = 1 ∧ Stationary x ∧ moment x = r) ↔ r = 16 ∨ r = 24 := by
  constructor
  · rintro ⟨x, h, hs, rfl⟩
    rcases critical x h hs with h' | h' <;> norm_num [moment, h, h']
  · rintro (rfl | rfl)
    · apply realize ⟨1, 0, 0, 0⟩ <;> simp [pair, area, variation, dot]
    · let a : Block := fun i => if i.val < 2 then 1 / 2 else 0
      let b : Block := fun i => if 2 ≤ i.val ∧ i.val < 4 then 1 / 2 else 0
      apply realize ⟨0, 0, a, b⟩
      · norm_num [pair, dot, a, b, Fin.sum_univ_succ]
      · norm_num [area, dot, a, b, Fin.sum_univ_succ]
      · intro v
        norm_num [variation, area, pair, dot, a, b, Fin.sum_univ_succ]
        ring

end CayleyDickson.Sedenion
