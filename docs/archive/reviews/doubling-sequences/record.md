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
| The docstring says "algebra isomorphic" although nothing proves that the map fixes 1 | Iceman contributor, on 7b3d74da | survives | `Tower.seqIso_one` proves it |
| DoublingFormulas.lean says each map fixes 1, which it does not prove | Iceman contributor, on 7b3d74da | survives | it names what it proves and points to `Tower.seqIso_one` |
| `formulaMul` sends every index from 3 on to formula 3 | Iceman contributor, on 7b3d74da | survives | the docstring says so; `seqMul` passes only indices below 4 |
| The comparison uses diff, grep and sha256sum without checking for them | Iceman contributor, on 7b3d74da | survives | the tool check names them |
| The mutant negates one constant and so shows only that the comparison is not vacuous | Iceman contributor, on 7b3d74da | boundary | the exhaustive comparison of 84 tables covers wrong formulas, orders and signs |

The reader confirmed the order of the formulas and levels, the coordinate order of the table and the induction.
