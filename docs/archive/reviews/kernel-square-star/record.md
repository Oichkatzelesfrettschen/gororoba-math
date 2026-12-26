# Review record: the kernel of L_x L_x* has twice the dimension of the kernel of L_x

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/KernelSquareStar.lean` and its import in
`lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the module, the scoped
`#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the module (PASS), a search of the library
for the three new theorem names (each declared once) and `sh ci/check.sh --quick`. The equality was first measured
over F_13 on 200 null sedenions of the generic row (dimensions 8 and 4) and six of the row of nullity 6 (12 and 6).
The full gate is not run.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
