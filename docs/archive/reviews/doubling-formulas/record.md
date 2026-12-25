# Review record: four doubling formulas, each isomorphic to the Cayley-Dickson doubling

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/DoublingFormulas.lean` and its import in
`lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the module, the scoped
`#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the module (PASS) and
`sh ci/check.sh --quick`. The module defines nothing; its theorems state the formulas inline. The full gate is not run.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| The coefficients are a commutative ring although the proofs use only a nonassociative ring with a star | Codex, on 45be7ea6 | survives | stated over every nonassociative ring with a star |
| The module docstring lists the three maps in the reverse order of the three formulas | Iceman contributor, on 45be7ea6 | survives | the maps follow the order of the formulas |

The reader checked each formula by hand at the quaternions and confirmed the three isomorphism equalities.
