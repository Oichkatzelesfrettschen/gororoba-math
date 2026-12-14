/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Std

/-!
# Decision bounds for matched phase experiments

Each pair of counts belongs to the same word under the two phase labels.
The oracle may choose the more frequent label separately for every word.
The final polynomial is the two-coordinate part of a scaled dual slack.
-/

@[expose] public section

namespace KernelMap.GramRetention

abbrev Histogram := List (Nat × Nat)

/-- Correct labels for any fixed binary decision on each word. -/
def correct : Histogram → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | (a,b) :: xs, d :: ds => (if d then a else b) + correct xs ds

def oracle (xs : Histogram) : Nat := (xs.map fun p => max p.1 p.2).sum

theorem optimal (xs : Histogram) (ds : List Bool) : correct xs ds ≤ oracle xs := by
  induction xs generalizing ds with
  | nil => simp [correct]
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    cases ds with
    | nil => simp [correct]
    | cons d ds =>
      have h := ih ds
      unfold oracle at *
      cases d <;>
        simp only [correct, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.sum_cons] <;>
        omega

theorem attained (xs : Histogram) :
    correct xs (xs.map fun p => decide (p.2 ≤ p.1)) = oracle xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    unfold oracle at *
    simp only [List.map_cons, correct, List.sum_cons, ih, decide_eq_true_eq]
    split <;> omega

/-- Equal priors halve the sum of the two class errors.
The scaled errors are measured in units of 1/80. -/
theorem balanced (x y : Int) (hx : -3 ≤ x ∧ x ≤ 3) (hy : -3 ≤ y ∧ y ≤ 3) :
    -2 * 3 ≤ x + y ∧ x + y ≤ 2 * 3 := by omega

/-- R and B count correct decisions on 2N trials. True scores r and b
are scaled by 80 times the number of trials. The two error radii are
1/40 and 3/80. These hypotheses carry the statistical assumptions. -/
theorem separates (n r b rot best : Int)
    (hr : 80 * rot - 4 * n ≤ r) (hb : b ≤ 80 * best + 6 * n)
    (h : 8 * (rot - best) > n) : b < r := by omega

/-- Parity success counts the positive observations on each signed stream. -/
theorem signed_correct (n x y sx sy : Int) (hx : sx = 2*x-n) (hy : sy = 2*y-n) :
    x+y = n + (sx+sy) / 2 := by omega

/-- The sign enters the product of the two differences across factorizations. -/
theorem interaction (a b c d : Int) :
    (a - b - (c - d)) ^ 2 - (a - b + (c - d)) ^ 2 = -4 * (a - b) * (c - d) := by
  grind

/-- Dual slack on the shared and selected coordinates, at scale 32.
The other three coordinates each contribute three times a square. -/
theorem slack (x y : Int) :
    6*x^2 + 3*y^2 - 2*(x+y)^2 = (2*x-y)^2 := by grind

end KernelMap.GramRetention
