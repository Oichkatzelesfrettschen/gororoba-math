# Review record: four doubling formulas, each isomorphic to the Cayley-Dickson doubling

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/DoublingFormulas.lean` and its import in
`lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the module, the scoped
`#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the module (PASS) and
`sh ci/check.sh --quick`. The module defines nothing; its theorems state the formulas inline. The full gate is not run.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
