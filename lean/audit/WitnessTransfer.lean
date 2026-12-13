/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.GramWitnessTransfer

open GramWitnessTransfer

private def pairs (w : Vec) : String :=
  "[" ++ String.intercalate ";" (w.map fun (s,a) => s!"({s},{a})") ++ "]"

def main : IO Unit := do
  IO.println "From Stdlib Require Import List ZArith."
  IO.println "Require Import GramWitnessTransfer. Import ListNotations. Open Scope Z_scope."
  IO.println s!"Example initial : start = {pairs start}. Proof. vm_compute. reflexivity. Qed."
  IO.println "Example indices : rows = map Z.of_nat (seq 0 16). Proof. vm_compute. reflexivity. Qed."
  for s in [:256] do
    let w := row s
    unless w == (List.range 16).map (edge s) do
      throw (IO.userError "unexpected row order")
    unless w.length == 16 && w.all (fun (t,a) => t < 256 && a.natAbs == 1) do
      throw (IO.userError "invalid transition row")
    IO.println s!"Example state{s} : (test O {s}, map (edge {s}) rows) = ({test 0 s},{pairs w})."
    IO.println "Proof. vm_compute. reflexivity. Qed."
  let (t,a) := edge 0 0
  IO.println s!"Example changed : edge 0 0 <> ({t},{-a}). Proof. vm_compute. discriminate. Qed."
