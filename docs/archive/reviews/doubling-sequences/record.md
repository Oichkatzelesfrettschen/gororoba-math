# Review record: every sequence of the four doubling formulas gives the Cayley-Dickson tower

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/DoublingSequences.lean` and its import in
`lean/GororobaMath.lean`, the table program `lean/audit/DoublingSequenceTable.lean`, and the comparison
`ci/compare_doubling_sequences.sh` with `ci/compare_doubling_sequences.py`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the module, the scoped
`#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the module (PASS) and
`sh ci/check.sh --quick`. `sh ci/compare_doubling_sequences.sh` against gororoba-quantum d1835e32a: 84 tables
identical, 4368 lines, and the table with one constant negated rejected. The full gate is not run.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
