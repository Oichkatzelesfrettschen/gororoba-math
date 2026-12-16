/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFrequency

/-! # Reproducing cubic for the five-node Gram relaxation

The shifted moment form pairs polynomials against (X-4). Clearing a
common denominator avoids division when locating the three low nodes.
The reproduction identity checks every coefficient against the eight
specified moments, independently of how the inverse is computed.
-/

@[expose] public section
noncomputable section
open Set
namespace GramLimit.Nodes

def scale : ℝ := 631490834167759584279

def pair (r a b c d : ℝ) : ℝ :=
  a * (-538718828604953340130 + 990030355076234729040*r
    - 331312636490945997195*r^2 - 255495588283155780*r^3) +
  b * (990030355076234729040 - 3304824526134716256945*r
    + 652425501564352951470*r^2 + 294970169416163764950*r^3) +
  c * (-331312636490945997195 + 652425501564352951470*r
    + 924218761507047721575*r^2 - 540671101377190856100*r^3) +
  d * (-255495588283155780 + 294970169416163764950*r
    - 540671101377190856100*r^2 + 181097415237482633925*r^3)

def cubic (r x : ℝ) := pair r 1 x (x^2) (x^3)

def form (r a b c d : ℝ) :=
  let s₀ := (1 : ℝ) - 4*1
  let s₁ := (2 : ℝ) - 4*1
  let s₂ := (5 : ℝ) - 4*2
  let s₃ := (2216 : ℝ)/155 - 4*5
  let s₄ := (87970 : ℝ)/1953 - 4*2216/155
  let s₅ := (63332348 : ℝ)/413385 - 4*87970/1953
  let s₆ := (5019681961 : ℝ)/9035415 - 4*63332348/413385
  pair r (s₀*a+s₁*b+s₂*c+s₃*d) (s₁*a+s₂*b+s₃*c+s₄*d)
    (s₂*a+s₃*b+s₄*c+s₅*d) (s₃*a+s₄*b+s₅*c+s₆*d)

theorem reproduce (r a b c d : ℝ) :
    form r a b c d = scale * (a + b*r + c*r^2 + d*r^3) := by
  unfold form pair scale
  ring

/-- Multiplication by X-r annihilates every quadratic in the shifted form. -/
theorem orthogonal (r a b c : ℝ) :
    form r (-r*a) (a-r*b) (b-r*c) c = 0 := by
  rw [reproduce]
  ring

theorem signs (r : ℝ) (lo : 22559 / 1000 ≤ r) (hi : r ≤ 22560 / 1000) :
    cubic r (4/100) < 0 ∧ 0 < cubic r (5/100) ∧
    0 < cubic r (81/100) ∧ cubic r (82/100) < 0 ∧
    cubic r (230/100) < 0 ∧ 0 < cubic r (231/100) ∧ 0 < pair r 0 0 0 1 := by
  have h := le_trans (by norm_num : (0 : ℝ) ≤ 22559/1000) lo
  have l₂ := pow_le_pow_left₀ (by norm_num) lo 2
  have l₃ := pow_le_pow_left₀ (by norm_num) lo 3
  have u₂ := pow_le_pow_left₀ h hi 2
  have u₃ := pow_le_pow_left₀ h hi 3
  unfold cubic pair
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [lo, hi, l₂, l₃, u₂, u₃]

theorem low_nodes (r : ℝ) (lo : 22559 / 1000 ≤ r) (hi : r ≤ 22560 / 1000) :
    ∃ a b c, a ∈ Ioo (4/100) (5/100) ∧ b ∈ Ioo (81/100) (82/100) ∧
      c ∈ Ioo (230/100) (231/100) ∧ cubic r a = 0 ∧ cubic r b = 0 ∧ cubic r c = 0 := by
  have hc : Continuous (cubic r) := by unfold cubic pair; fun_prop
  obtain ⟨ha,hb,hc',hd,he,hf,_⟩ := signs r lo hi
  obtain ⟨a, ia, ea⟩ := intermediate_value_Ioo (by norm_num : (4:ℝ)/100 ≤ 5/100)
    hc.continuousOn (show 0 ∈ Ioo _ _ from ⟨ha,hb⟩)
  obtain ⟨b, ib, eb⟩ := intermediate_value_Ioo' (by norm_num : (81:ℝ)/100 ≤ 82/100)
    hc.continuousOn (show 0 ∈ Ioo _ _ from ⟨hd,hc'⟩)
  obtain ⟨c, ic, ec⟩ := intermediate_value_Ioo (by norm_num : (230:ℝ)/100 ≤ 231/100)
    hc.continuousOn (show 0 ∈ Ioo _ _ from ⟨he,hf⟩)
  exact ⟨a,b,c,ia,ib,ic,ea,eb,ec⟩

end GramLimit.Nodes
