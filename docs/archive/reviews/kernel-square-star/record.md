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
| The generic-row sentence covers pure operands, for which the theorem gives nothing | Sonnet reader (free opencode rows at their limit), on 66a980df | survives | the sentence is limited to re x != 0 and names the failure at re x = 0 (x = e_1 + e_10: nullity 4, dim Y = 4) |

The reader confirmed both statements, found no failure of the identity for re x != 0 over F_3, F_5 and F_13 at levels 2 to 4, and found the identity failing at some re x = 0.
