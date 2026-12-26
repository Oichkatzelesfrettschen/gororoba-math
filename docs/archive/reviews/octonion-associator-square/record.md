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
