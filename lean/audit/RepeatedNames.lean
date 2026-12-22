/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import GororobaMath

/-!
Prints `repeated NAME: MODULE MODULE` for each constant with a source declaration that two modules of
the library both hold, then `scanned N constants`. Lean 4.35 joins two modules that state the same
theorem under the same name without a message, so the build alone does not show the repetition
(`docs/statements-and-proofs.md`). A lemma that Lean generates on demand, such as `f.eq_1`, may
occur in several modules; it has no declaration range and is left out. `ci/check.sh` compares the
output with the repetitions it accepts.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut seen : Std.HashMap Name Name := {}
  let mut count : Nat := 0
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `GororobaMath do continue
    for name in data.constNames do
      count := count + 1
      if let some first := seen[name]? then
        if (← findDeclarationRanges? name).isSome then
          IO.println s!"repeated {name}: {first} {module}"
      else
        seen := seen.insert name module
  IO.println s!"scanned {count} constants"
