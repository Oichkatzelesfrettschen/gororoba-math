/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSixthBase

/-!
# Partition of the sixth Wick expansion

A rejected pairing has an explicit negative terminal row. Each surviving
pairing rotates and relabels to a fifth-order term with a cancellable
prefix or to a twelve-letter representative.
-/

@[expose] public section
open Filter Topology

namespace CayleyDickson.Tower.Projection.Sixth

inductive Route where
  | reject (r : Fin 128)
  | shorten (k : ℕ) (f : Fin 7 → Fin 7) (v : List (Fin 6))
  | full (rev : Bool) (k : ℕ) (f : Fin 7 → Fin 7) (i : Fin 9)

def normalized (w : Word) : Word :=
  let keys := w.eraseDups
  w.map fun a => Fin.ofNat 7 (keys.idxOf a + 1)

def relabel (w : Word) (i : Fin 7) : Fin 7 :=
  (0 :: w.eraseDups)[i.val]?.getD 0

def route (w : Word) : Route :=
  match ([2,4,8,16,32,64] : List (Fin 128)).find?
      (fun r => terminal (dot r) false 1#7 (w.map axes)) with
  | some r => .reject r
  | none =>
    match (List.range 12).find? (fun k =>
        let v := w.rotate k
        v[0]? == v[1]?) with
    | some k =>
      let v := w.rotate k
      let u := v.drop 2
      .shorten k (relabel (u ++ v.take 1)) ((normalized u).map fun i => Fin.ofNat 6 i.val)
    | none =>
      let words := List.ofFn reps
      let ks := List.range 12
      let find (u : Word) := ks.find? fun k => words.contains (normalized (u.rotate k))
      let rev := (find w).isNone
      let u := if rev then w.reverse else w
      let k := (find u).getD 0
      let v := u.rotate k
      .full rev k (relabel v) (Fin.ofNat 9 (words.idxOf (normalized v)))

def permutes (f : Fin 7 → Fin 7) : Bool :=
  decide (f 0 = 0 ∧ ∀ a b, f a = f b → a = b)

def verifies (w : Word) : Route → Bool
  | .reject r =>
    decide (1#7 = finish 1#7 (w.map axes) ∧
      (∀ a ∈ (edges false 1#7 (w.map axes)).flatMap (fun (a,b,c) => [a,b,c]), a ≠ 0) ∧
      terminal (dot r) false 1#7 (w.map axes) = true)
  | .shorten k f v =>
    decide (permutes f = true ∧
      w.rotate k = ((6 : Fin 7) :: 6 :: v.map Fin.castSucc).map f ∧
      Fifth.verified v = true)
  | .full rev k f i =>
    decide (permutes f = true ∧
      (if rev then w.reverse else w).rotate k = (reps i).map f)

def verified (w : Word) := decide (w.Perm (labels6 ++ labels6)) && verifies w (route w)

def units : Route → ℤ
  | .reject _ => 0
  | .shorten _ _ v => Fifth.units (Fifth.route v) * 2667
  | .full _ _ _ i => amounts i

end CayleyDickson.Tower.Projection.Sixth
