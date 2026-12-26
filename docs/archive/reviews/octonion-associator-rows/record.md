# Review record: the octonion associator map on the row of nullity 6

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/OctonionAssociatorRows.lean` and its
import in `lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module, the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the
module (PASS), a search of the library for the new declaration names (each declared once) and
`sh ci/check.sh --quick`. Over F_13, on 100 samples of the row of nullity 6, rank T = 2 and
T ∘ T = 0, measured before the proof. The full gate is not run.

Attempts after the module: the row of nullity 6 has the bound 4 and the span of 1, a', b' in
context and leaves `6 ≤ finrank (assocSpace K 3 a' b')`; the generic row at G = 0 has T (T u) in
span {1, a, b, a b} for every u and leaves `finrank (assocSpace K 3 a b) ≤ 4`.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
