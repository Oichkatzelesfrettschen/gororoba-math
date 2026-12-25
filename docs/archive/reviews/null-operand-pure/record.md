# Review record: the nullity of a null operand with zero real part

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/NullOperandPure.lean` and its import in
`lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the module, the scoped
`#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the module (PASS) and
`sh ci/check.sh --quick`. The full gate is not run; the scheduled `lean` workflow compiles main.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| The module does not name fields without a square root of -1 as uncovered | Iceman contributor, on 465c249e | survives | it names them (`ℚ`, `ZMod 3`) as not covered |
| The prose states `P² = L² - β²` as an operator identity; the lemma is pointwise on `ker P` | Iceman contributor, on 465c249e | survives | the prose states the pointwise lemma `Tower.sq_eq_of_mem_ker` |
| NullOperandCount.lean cites one of the two product lemmas it uses | Iceman contributor, on 465c249e | survives | it cites both |
| The module docstring does not state the product convention | Iceman contributor, on 465c249e | survives | it states the product |

A second reader confirmed the splitting, the two injections, the use of -ι and the count, and that each hypothesis is needed.
