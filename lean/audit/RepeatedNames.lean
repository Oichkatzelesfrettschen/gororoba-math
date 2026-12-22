/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import GororobaMath

/-!
Prints `repeated NAME: MODULE MODULE` for each constant that two modules of the library both hold,
then `scanned N constants of M modules`. Lean 4.35 joins two modules that state the same theorem
under the same name without a message, so the build alone does not show the repetition
(`docs/statements-and-proofs.md`). A lemma that Lean generates on demand, such as `f.eq_1` or
`f.congr_simp`, may occur in several modules; it is left out when it has no declaration range and
its last component has the form of such a lemma. `ci/check.sh` compares the output with the
repetitions it accepts and the module count with the tracked modules.
-/

open Lean Elab Command

/-- The last component of `name` is one that Lean gives to a lemma it generates on demand. -/
def isGeneratedComponent : Name → Bool
  | .str _ s => s == "congr_simp" || s == "eq_def" || s == "eq_unfold" ||
      (s.startsWith "eq_" && (s.drop 3).toNat?.isSome)
  | _ => false

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut seen : Std.HashMap Name Name := {}
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `GororobaMath do continue
    modules := modules + 1
    for name in data.constNames do
      count := count + 1
      if let some first := seen[name]? then
        if (← findDeclarationRanges? name).isSome || !isGeneratedComponent name then
          IO.println s!"repeated {name}: {first} {module}"
      else
        seen := seen.insert name module
  IO.println s!"scanned {count} constants of {modules} modules"
