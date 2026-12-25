# Review record: four kernel generators of a null sedenion

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/SedenionKernelGenerators.lean` and its import in
`lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the module, the scoped
`#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the module (PASS) and
`sh ci/check.sh --quick`. The identities were checked first over F_10007 on random elements. The full gate is not run.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
