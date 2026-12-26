# Review record: the octonion associator map vanishes on a zero-divisor pair's ideals

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/OctonionAssociatorKernel.lean` and its
import in `lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module, the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the
module, a search of the library for the new declaration names (each declared once) and
`sh ci/check.sh --quick`. The full gate is not run.

Measured before the proof, over F_7 by an exact script: the four identities on 100 random triples
each; on 200 samples of the row of nullity 6 (built from a null x and a y with x y = 0),
dim ker T = 6, rank T = 2, dim (x O + O y) = 5, x O + O y inside ker T, and range T inside
x O ∩ O y. On 300 samples of the generic row at G = 0, ker T = span {1, a, b, a b}.

Attempt after the module: the row of nullity 6 with `Tower.sup_le_assocSpace_of_row` and
`Submodule.finrank_mono` leaves
`6 ≤ finrank K (span K {1} ⊔ range (mulLeft K 3 (a - m • 1)) ⊔ range (mulRight K 3 (b - l • 1)))`,
which needs the rank of multiplication by a null octonion over a general field.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
