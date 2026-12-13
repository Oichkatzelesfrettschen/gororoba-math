/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFifthBase

/-!
# Partition of the fifth Wick expansion

A rejected pairing has an explicit negative terminal row. Each surviving
pairing rotates and relabels to a fourth-order term with a cancellable
prefix or to a ten-letter representative.
-/

@[expose] public section
open Filter Topology

namespace CayleyDickson.Tower.Projection.Fifth

abbrev Word := List (Fin 6)

def representative : Fin 4 → Word := ![word0, word1, word2, word3]

inductive Route where
  | reject (r : Fin 64)
  | shorten (k : ℕ) (f : Fin 6 → Fin 6) (v : List (Fin 5))
  | full (k : ℕ) (f : Fin 6 → Fin 6) (i : Fin 4)

def normalized (w : Word) : Word :=
  let keys := w.eraseDups
  w.map fun a => Fin.ofNat 6 (keys.idxOf a + 1)

def relabel (w : Word) (i : Fin 6) : Fin 6 :=
  (0 :: w.eraseDups)[i.val]?.getD 0

def route (w : Word) : Route :=
  match ([2,4,8,16,32] : List (Fin 64)).find?
      (fun r => terminal (dot r) false 1#6 (w.map axes)) with
  | some r => .reject r
  | none =>
    match (List.range 10).find? (fun k =>
        let v := w.rotate k
        v[0]? == v[1]?) with
    | some k =>
      let v := w.rotate k
      let u := v.drop 2
      .shorten k (relabel (u ++ v.take 1)) ((normalized u).map fun i => Fin.ofNat 5 i.val)
    | none =>
      let ks := List.range 10
      let reps := [word0,word1,word2,word3]
      let k := (ks.find? fun k => reps.contains (normalized (w.rotate k))).getD 0
      let v := w.rotate k
      .full k (relabel v) (Fin.ofNat 4 (reps.idxOf (normalized v)))

def permutes (f : Fin 6 → Fin 6) : Bool :=
  decide (f 0 = 0 ∧ ∀ a b, f a = f b → a = b)

def verifies (w : Word) : Route → Bool
  | .reject r =>
    decide (1#6 = finish 1#6 (w.map axes) ∧
      (∀ a ∈ (edges false 1#6 (w.map axes)).flatMap (fun (a,b,c) => [a,b,c]), a ≠ 0) ∧
      terminal (dot r) false 1#6 (w.map axes) = true)
  | .shorten k f v =>
    decide (permutes f = true ∧
      w.rotate k = ((5 : Fin 6) :: 5 :: v.map Fin.castSucc).map f ∧
      (v ∈ Fourth.trivialWords ∨ v ∈ Fourth.triangles ∨ v ∈ Fourth.cores))
  | .full k f i =>
    decide (permutes f = true ∧ w.rotate k = (representative i).map f)

def verified (w : Word) := decide (w.Perm (labels5 ++ labels5)) && verifies w (route w)

def amounts : Fin 4 → ℤ := ![0, 370, -370, -370]

def units : Route → ℤ
  | .reject _ => 0
  | .shorten _ _ v => (Fourth.units v : ℤ) * 63
  | .full _ _ i => amounts i

private def subtotal : Fin 9 → ℤ := ![139608,0,56070,0,48494,0,56070,0,139608]

private abbrev slice (i : Fin 9) :=
  (∀ j k l, verified (pairing i j k l) = true) ∧
  (∑ j, ∑ k, ∑ l, units (route (pairing i j k l))) = subtotal i

/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice0 : slice 0 := by decide +kernel
/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice1 : slice 1 := by decide +kernel
/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice2 : slice 2 := by decide +kernel
/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice3 : slice 3 := by decide +kernel
/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice4 : slice 4 := by decide +kernel
/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice5 : slice 5 := by decide +kernel
/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice6 : slice 6 := by decide +kernel
/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice7 : slice 7 := by decide +kernel
/-- One of nine 105-pairing checks. The partition module builds in 88 s on CI. -/
private theorem slice8 : slice 8 := by decide +kernel

private theorem slices (i : Fin 9) : slice i := by
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7
  · exact slice8

theorem coverage : ∀ i j k l, verified (pairing i j k l) = true :=
  fun i => (slices i).1

/-- Each pairing enters exactly once through the four partner indices. -/
theorem numerator :
    (∑ i, ∑ j, ∑ k, ∑ l, units (route (pairing i j k l))) = 439850 := by
  rw [Finset.sum_congr rfl (fun i _ => (slices i).2)]
  decide

end CayleyDickson.Tower.Projection.Fifth
