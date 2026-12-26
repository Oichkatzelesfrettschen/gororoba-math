# Review record: the octonion associator map vanishes on a zero-divisor pair's ideals

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/OctonionAssociatorKernel.lean` and its
import in `lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module, the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the
module, a search of the library for the new declaration names (each declared once) and
`sh ci/check.sh --quick`. The full gate is not run.

Measured before the proof, over F_7 by `checks.py` beside this record (`python3 -I checks.py`, exit 0; a known-bad product with `a d` in place of `d a` fails its first check): the four identities on 100 random triples
each; on 200 samples of the row of nullity 6 (built from a null x and a y with x y = 0),
dim ker T = 6, rank T = 2, dim (x O + O y) = 5, x O + O y inside ker T, and range T inside
x O ∩ O y. On 300 samples of the generic row at G = 0, ker T = span {1, a, b, a b}.

Attempt after the module: the row of nullity 6 with `Tower.sup_le_assocSpace_of_row` and
`Submodule.finrank_mono` leaves
`6 ≤ finrank K (span K {1} ⊔ range (mulLeft K 3 (a - m • 1)) ⊔ range (mulRight K 3 (b - l • 1)))`,
which needs the rank of multiplication by a null octonion over a general field.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| Identities 2 and 4 follow from 1 and 3 by the skew symmetry of the associator, and 1 and 3 from the first linearization identity of `AlternativeLaws` | Sonnet reader, on 3e1ca446 | survives | 2 and 4 are derived from 1 and 3 by `associator_add_swap_right_of_le_three` and `associator_add_swap_left_of_le_three`, which drops two coordinate proofs and their heartbeat raises; 1 and 3 keep their coordinate proofs, since no `AlternativeLaws (Tower R 3)` instance exists to apply the linearization identity |
| `associator_sub_smul_one` generalizes `associator_sub_re_smul_one` of OctonionAssociatorSquare | same | survives | kept here; folding the special case into a corollary edits a merged module and is left for a later change |
| `coeffs_eq_zero_three` copies the private `coeffs_eq_zero` of OctonionAssociatorRows, and `row_relations` repeats its coefficient comparison | same | survives | kept, and named in the pull request's residual risk; moving both into Rows edits a merged module |
| "sees `a` and `b` only up to scalars" reads as invariance under rescaling | same | survives | reworded: the associator is unchanged when a multiple of 1 is added to `a` or `b` |
| The F_7 results cite no retained script | same | survives | `checks.py` added beside this record and cited in the module docstring |

The reader confirmed the four identities on 3000 integer triples with its own implementation of the product, the rewrite chains, nonvacuous hypotheses on 400 F_7 instances, and the `mulRight` convention.
