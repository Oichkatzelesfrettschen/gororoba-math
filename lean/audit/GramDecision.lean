/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.KernelMap.GramDecision

open KernelMap.GramDecision

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some [a, b, c, d, e, f, g, h] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw <| IO.userError "expected eight nonnegative counts"
    let z : Bins := ⟨a, b, c, d, e, f, g, h⟩
    let values := [z.common, z.differential, z.agreement, z.vote, z.selector, z.joint,
      consensus z.agreement z.vote]
    IO.println (String.intercalate " " (values.map toString))
