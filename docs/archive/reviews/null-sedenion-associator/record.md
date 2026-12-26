# Review record: the nullity of a null sedenion is the dimension of an octonion associator space

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/NullSedenionAssociator.lean` and its
import in `lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module, the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the
module (PASS), a search of the library for the new declaration names (each declared once) and
`sh ci/check.sh --quick`. The closed form of `x (x* y)` was first checked as an exact polynomial
identity in SymPy and at 50 random points over F_13, and `dim assocSpace = 4` on 200 samples of the
generic row over F_13. The full gate is not run.

An attempt at the generic-row bound reduces it, by this module and rank-nullity, to the goal
`4 ≤ finrank (range (associatorMap K 3 a b))`, which stays open. For `re a = 0` the module gives
only `nullity ≤ 2 dim assocSpace`, and `omega` finds no proof of `nullity ≤ 4` from it.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| The generic and nullity-6 rows are described by a' b' where the condition reads the pure part of a' b' | Sonnet reader (free opencode rows at their limit), on 3cbf23b9 | survives | the docstring names the pure part of a' b' |
| The equality needs 2 != 0, which the prose omitted; over F_2, x = 1 + e_1 + e_2 + e_3 has nullity 12 and dim assocSpace 8 | same | survives | the docstring and the main-results line state 2 != 0 |
| Rows A5-794 and A5-798 are recorded as proved by hand, not only measured | same | survives | the docstring says so and names NullSedenionRank.lean for the lower bound 4 |

The reader confirmed the sign and order of the closed form, Y = assocSpace × assocSpace, the equality for re a != 0 and the bound nullity <= 2 dim assocSpace at about 2000 null samples over F_3, F_5, F_7, F_13 and F_101.
