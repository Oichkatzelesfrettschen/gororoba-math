# Review record: the squared norm of the halving trilinear operation on the octonions

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/HalvingTrilinearNorm.lean` and its import in
`lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the module, the scoped
`#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the module (PASS) and
`sh ci/check.sh --quick`. The coordinate proof passes at the default heartbeat and recursion limits.
The full gate is not run; the scheduled `lean` workflow compiles main.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| The raised `maxRecDepth` states no measured value | Iceman contributor, on aacb0c32 | survives | the proof passes at every depth from the default 512 on, so the option is removed |
| The residual-risk sentence says the identity fails at other levels, a wider claim than was checked | Iceman contributor, on aacb0c32 | survives | the pull request says it fails at the sedenions, measured on one random triple (3747.3 against 4173.7) |

The reader confirmed the coordinate order, the Gram determinant term by term and the decomposition of every octonion, and gave the verdict proceed.
| The coordinate proof is stated over ℝ although it uses only a commutative ring with the identity as star | Codex, on a8b86e42 | survives | stated over every such ring |
