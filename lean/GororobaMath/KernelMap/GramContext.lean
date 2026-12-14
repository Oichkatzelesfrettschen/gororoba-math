/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Std

/-!
# Paired parity and context contrasts

The coordinates count neither error, data error alone, selector error
alone and both errors. All identities use counts at a common exposure.
-/

@[expose] public section

namespace KernelMap.GramContext

/-- Double flips preserve the measured product. -/
theorem parityLoss (a d s b : Int) :
    (a+d+s+b) - (a-d-s+b) = 2*((d+b)+(s+b)-2*b) := by omega

/-- Corrected parity for selector one minus selector zero at equal exposure. -/
theorem splitEffect (a d s b A D S B : Int) (h : a+d+s+b = A+D+S+B) :
    (A-D-S+B) - (a-d-s+b) = 2*((s-S)+(d-D)) := by omega

/-- Main and interaction coordinates recover both factorization contrasts. -/
theorem hadamard (p m : Int) :
    (m+p) + (m-p) = 2*m ∧ (m+p) - (m-p) = 2*p := by omega

/-- With negative imaginary phase coded positive, four times the
interaction coefficient is the difference of the two simple effects. -/
theorem factorCoefficient (mean phase factor cross : Int) :
    ((mean+phase+factor+cross) - (mean+phase-factor-cross)) -
    ((mean-phase+factor-cross) - (mean-phase-factor+cross)) = 4*cross := by omega

/-- With unconstrained arm drift every proposed packing effect fits
the observed gap. The residual is uniquely determined. -/
theorem aliasing (gap effect : Int) :
    ∃ drift : Int, gap = effect + drift ∧ ∀ z : Int, gap = effect + z → z = drift := by
  exact ⟨gap - effect, by omega, by intro z hz; omega⟩

/-- An integer lower bound certifies a direction given an error bound.
The statistical argument supplies the premise independently. -/
theorem separates (truth estimate radius : Int)
    (h : estimate - truth ≤ radius) (cut : radius < estimate) :
    0 < truth := by omega

/-- Mask 5 reads bit zero and bit two. The four disjoint cells exhaust
the assignment, and exactly the single flips reverse the product. -/
theorem maskFive (d s d' s' : Bool) :
    let x := d ^^ d'
    let y := s ^^ s'
    let clean : Nat := if !x && !y then 1 else 0
    let data : Nat := if x && !y then 1 else 0
    let selector : Nat := if !x && y then 1 else 0
    let both : Nat := if x && y then 1 else 0
    clean + data + selector + both = 1 ∧
    (if (d ^^ s) == (d' ^^ s') then 0 else 1) = data + selector := by
  cases d <;> cases s <;> cases d' <;> cases s' <;> decide

end KernelMap.GramContext
