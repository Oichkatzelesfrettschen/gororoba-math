# Review record: the octonion associator map vanishes on a zero-divisor pair's ideals

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/OctonionAssociatorKernel.lean`, its
import in `lean/GororobaMath.lean`, this record and `checks.py` beside it.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module, the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the
module, a search of the library for the new declaration names (each declared once) and
`sh ci/check.sh --quick`. The full gate is not run.

`checks.py` (`python3 -I checks.py [p]`, exit 0 at p = 7) holds the finite checks: the four
identities on 1000 random integer triples; on 200 samples of the row of nullity 6 over F_7, the
relations, `a' b' = 0`, dim ker T = 6, rank T = 2, dim (a' O + O b') = 5, a' O + O b' inside ker T
and range T inside a' O ∩ O b'; on 300 samples of the generic row at G = 0 over F_7,
ker T = span {1, a, b, a b}. An exploratory session script measured the F_7 ranks before the proof;
`checks.py` was written after it and retains them. A known-bad copy with `a d` in place of `d a`
in the product fails its first check. At p = 3 and 5 every check passes, and at p = 13 every check
passes on the 94 row samples found within the sampling cap. At p = 2 the relations, `a' b' = 0`
and both inclusions hold, while T vanishes on every sampled row pair (dim ker T = 8) and
dim (span {1} + a' O + O b') is at most 5, so the bound 6 through that sum needs `2 ≠ 0`.

Attempts after the module, built against it (`residual.lean` in the pull request body):

- the row of nullity 6 with `Tower.sup_le_assocSpace_of_row` and `Submodule.finrank_mono` leaves
  `6 ≤ finrank K (span K {1} ⊔ range (mulLeft K 3 (a - m • 1)) ⊔ range (mulRight K 3 (b - l • 1)))`,
  which needs the rank of multiplication by a null octonion over a field with `2 ≠ 0`;
- the generic row at G = 0 has the lower bound 4 (`Tower.four_le_finrank_assocSpace`) and leaves
  `u ∈ span K (Set.range ![1, a, b, a * b])` for `u` in the associator space, with
  `Tower.associator_associator_mem_span` in context;
- a null sedenion `(a, b)` with `re a = 0` and G ≠ 0 leaves `finrank (ker L_(a, b)) ≤ 4` with only
  `finrank (ker L_(a, b)) ≤ 2 finrank (assocSpace K 3 a b)` in context. Over F_7, 341 such samples
  had nullity 4, equal to dim assocSpace; on 7 sampled isotropic pure planes on the row of nullity 6
  the nullity is 8 against an associator dimension of 6, so the equality of
  `Tower.finrank_ker_mulLeft_mk_eq_finrank_assocSpace` fails at `re a = 0`.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| Identities 2 and 4 follow from 1 and 3 by the skew symmetry of the associator, and 1 and 3 from the first linearization identity of `AlternativeLaws` | Sonnet reader, on 3e1ca446 | survives in part | 2 and 4 are derived from 1 and 3 by skew symmetry; 3 is derived from `mul_associator_add_associator_mul_middle_eq_zero` through `Tower.alternativeLaws_three`; 1, its mirror image, keeps its coordinate proof, since the library holds no mirrored linearization identity |
| `associator_sub_smul_one` generalizes `associator_sub_re_smul_one` of OctonionAssociatorSquare | same | survives | kept here; folding the special case into a corollary edits a merged module and is left for a later change |
| `coeffs_eq_zero_three` copies the private `coeffs_eq_zero` of OctonionAssociatorRows, and `row_relations` repeats its coefficient comparison | same | survives | kept, and named in the pull request's residual risk; moving both into Rows edits a merged module |
| "sees `a` and `b` only up to scalars" reads as invariance under rescaling | same | survives | reworded: the associator is unchanged when a multiple of 1 is added to `a` or `b` |
| The F_7 results cite no retained script | same | survives | `checks.py` added beside this record and cited in the module docstring |
| The record described `checks.py` as measured before the proof and on 100 triples | Advisor, on 2bedf72d | survives | the record states the 1000 integer triples and that the script retains an earlier exploratory measurement |
| The bound 6 through the sum may fail in characteristic 2 | same | survives | measured at p = 2: T = 0 and the sum has dimension at most 5; the docstring and the residual carry `2 ≠ 0` |
| `[a, a b, b] = 0` follows from identity 1, so `span {1, a, b, a b}` lies in the associator space | same | survives | `Tower.mul_mem_assocSpace`, `Tower.span_four_le_assocSpace` and `Tower.four_le_finrank_assocSpace` added |

The reader confirmed the four identities on 3000 integer triples with its own implementation of the product, the rewrite chains, nonvacuous hypotheses on 400 F_7 instances, and the `mulRight` convention.
