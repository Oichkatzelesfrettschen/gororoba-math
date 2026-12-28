/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import GororobaMath

/-!
Prints `repeated NAME: MODULE MODULE` for each constant that two modules of the library both hold,
then `scanned N constants of M modules with K declaration ranges`. Lean 4.35 joins two modules that state the same theorem
under the same name without a message, so the build alone does not show the repetition
(`docs/statements-and-proofs.md`). A lemma that Lean generates on demand, such as `f.eq_1` or
`f.congr_simp`, may occur in several modules; it is left out when its last component has the form
of such a lemma and neither module records a declaration range for it. `ci/check.sh` compares the
output with the repetitions it accepts and the module count with the tracked modules.

Lean 4.38 also generates `f.match_1.congr_eq_1` for a matcher and `f._sparseCasesOn_1.else_eq` for a sparse
case split; these two forms count as generated only under a parent of that kind.
-/

open Lean Elab Command

/-- The last component of `name` is one that Lean gives to a lemma it generates on demand. -/
def isGeneratedComponent : Name → Bool
  | .str parent s =>
      let under (kind : String) : Bool := match parent with
        | .str _ q => q.startsWith kind && (q.drop kind.length).toNat?.isSome
        | _ => false
      s == "congr_simp" || s == "eq_def" || s == "eq_unfold" ||
        (s.startsWith "eq_" && (s.drop 3).toNat?.isSome) ||
        (s.startsWith "congr_eq_" && (s.drop 9).toNat?.isSome && under "match_") ||
        (s == "else_eq" && under "_sparseCasesOn_")
  | _ => false

#guard isGeneratedComponent `f.match_1.congr_eq_2
#guard isGeneratedComponent `f._sparseCasesOn_1.else_eq
#guard !isGeneratedComponent `f.congr_eq_2
#guard !isGeneratedComponent `f.else_eq
#guard !isGeneratedComponent `f.match_1.congr_eq_

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut seen : Std.HashMap Name (Name × Bool) := {}
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut ranges : Nat := 0
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `GororobaMath do continue
    let some index := env.getModuleIdx? module | throwError "no index for {module}"
    let ranged : Std.HashSet Name :=
      (declRangeExt.toPersistentEnvExtension.getModuleEntries env index).foldl
        (fun names entry => names.insert entry.1) {}
    modules := modules + 1
    ranges := ranges + ranged.size
    for name in data.constNames do
      count := count + 1
      let authored := ranged.contains name || !isGeneratedComponent name
      if let some (first, firstAuthored) := seen[name]? then
        if firstAuthored || authored then
          IO.println s!"repeated {name}: {first} {module}"
      else
        seen := seen.insert name (module, authored)
  IO.println s!"scanned {count} constants of {modules} modules with {ranges} declaration ranges"
