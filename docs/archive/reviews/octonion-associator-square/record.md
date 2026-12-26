# Review record: the square of the octonion associator map

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/OctonionAssociatorSquare.lean` and its
import in `lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module (297 s), the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean`
on the module (PASS, 10 s), a search of the library for the new declaration names (each declared
once) and `sh ci/check.sh --quick`. `#count_heartbeats` measured the coordinate identity at 2180352
heartbeats; the declaration raises the limit to 3000000. The identity was first fitted and checked as
an exact polynomial identity in SymPy, and T^2 had eigenvalues -4G four times and 0 four times at
four real samples. Over F_13, G = 0 on all 200 samples of the row of nullity 6 and on 12 of 200
samples of the generic row, all of nullity 4. The full gate is not run.

Attempts after the module: the generic row closes in the case G != 0 and leaves the goal
`finrank (assocSpace K 3 a' b') ≤ 4` under G = 0; the row of nullity 6, through rank-nullity,
leaves `finrank (range (associatorMap K 3 a b)) ≤ 2`.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| The nullity bullet omits 2 != 0; over F_2, x = (1 + e_1, 1 + e_2) is null with re a = 1 and G = 1 and has nullity 8 | Sonnet reader (free opencode rows at their limit), on b8eb6c2d | survives | the bullet and the prose state 2 != 0 and name the F_2 point |
| The span and dimension bullets do not say that a and b are pure | same | survives | the bullets say so and name assocSpace_sub_re for the general case |
| The main results omit associator_associator_coords | same | survives | listed |

The reader confirmed the closed form at 3000 random triples over the integers and each of F_2, F_3, F_5, F_7 and F_101, and G = N(pure part of a' b') at every sample. The fixes change only the module docstring, so the build, audit and replay verdict of b8eb6c2d stands.
