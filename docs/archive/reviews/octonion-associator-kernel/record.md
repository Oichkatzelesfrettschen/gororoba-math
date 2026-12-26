# Review record: the octonion associator map vanishes on a zero-divisor pair's ideals

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/OctonionAssociatorKernel.lean`, its
import in `lean/GororobaMath.lean`, this record and `checks.py` beside it.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module, the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean` on the
module, a search of the library for the new declaration names (each declared once) and
`sh ci/check.sh --quick`. The full gate is not run.

`checks.py` (`python3 -I checks.py [p]`) holds the finite checks, and exits 0 at p = 2, 3, 5, 7
and 13: the four identities on 1000 random integer triples; on up to 200 samples of the row of
nullity 6 over F_p, the relations, `a' b' = 0`, a' O + O b' inside ker T and range T inside
a' O ∩ O b'; for odd p also dim ker T = 6, rank T = 2, dim (a' O + O b') = 5 and
dim (span {1} + a' O + O b') = 6; for p = 2, T = 0 and dim (span {1} + a' O + O b') at most 5, so
the bound 6 through that sum needs `2 ≠ 0`; on up to 300 samples of the generic row at G = 0,
ker T = span {1, a, b, a b} for odd p and T = 0 for p = 2. Each loop stops after 400000 tries; at
p = 13 the row loop reached 198 samples, every other loop its full count. An exploratory session
script measured the F_7 ranks before the proof; `checks.py` was written after it and retains
them. A known-bad copy with `a d` in place of `d a` in the product fails its first check.

Attempts after the module, built against it, leave these goals (quoted in the pull request body):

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
| Identities 2 and 4 follow from 1 and 3 by the skew symmetry of the associator, and 1 and 3 from the first linearization identity of `AlternativeLaws` | Sonnet reader, on 3e1ca446 | survives | 2 and 4 are derived from 1 and 3 by skew symmetry; 3 is derived from `mul_associator_add_associator_mul_middle_eq_zero` through `Tower.alternativeLaws_three` |
| `associator_sub_smul_one` generalizes `associator_sub_re_smul_one` of OctonionAssociatorSquare | same | survives | kept here; folding the special case into a corollary edits a merged module and is left for a later change |
| `coeffs_eq_zero_three` copies the private `coeffs_eq_zero` of OctonionAssociatorRows, and `row_relations` repeats its coefficient comparison | same | survives | kept, and named in the pull request's residual risk; moving both into Rows edits a merged module |
| "sees `a` and `b` only up to scalars" reads as invariance under rescaling | same | survives | reworded: the associator is unchanged when a multiple of 1 is added to `a` or `b` |
| The F_7 results cite no retained script | same | survives | `checks.py` added beside this record and cited in the module docstring |
| The record described `checks.py` as measured before the proof and on 100 triples | Advisor, on 2bedf72d | survives | the record states the 1000 integer triples and that the script retains an earlier exploratory measurement |
| The bound 6 through the sum may fail in characteristic 2 | same | survives | measured at p = 2: T = 0 and the sum has dimension at most 5; the docstring and the residual carry `2 ≠ 0` |
| `[a, a b, b] = 0` follows from identity 1, so `span {1, a, b, a b}` lies in the associator space | same | survives | `Tower.mul_mem_assocSpace`, `Tower.span_four_le_assocSpace` and `Tower.four_le_finrank_assocSpace` added |
| The pull-request body was stale at 8394562c | agy (`gemini-4-neon-high`), on 8394562c | survives | the body was rewritten for 8394562c during the read, and again for this head |
| Identity 1 follows from identity 3 under conjugation (`star_associator`), so its coordinate proof and heartbeat raise are not needed | same | survives | derived so; the module holds no coordinate proof and no raised heartbeat limit |
| The record cited p = 2 and p = 13 figures and a sampling cap that `checks.py` did not compute | same | survives | `checks.py` now has the cap, reports its sample counts, checks dim (span {1} + a' O + O b') and carries the p = 2 expectations |
| `checks.py` said F_7 although the prime is an argument; the record named a `residual.lean` the body lacks | same | survives | both reworded |
| `main-gate` is red because the nightly Lean run on main failed | same | pre_existing | measured: `OctonionAssociatorSquare.lean` peaks at 20.45 GB with four threads against the 16 GB of a hosted runner, and the run ended "Terminated" while that module built; repaired by gororoba-math pull request 466, which proves each coordinate in its own declaration, four in each of two modules, elaborated one at a time (no build process above 7.75 GB on a 16 GB host), and merges before this one |

The first reader confirmed the four identities on 3000 integer triples with its own implementation of the product, the rewrite chains, nonvacuous hypotheses on 400 F_7 instances, and the `mulRight` convention.

The opencode reader (`auto-t3`, which ran iceman) on fbaf345c7 reported no finding. It reran `checks.py` at p = 2, 3 and 7, and confirmed against the sources the derivations through `star_associator` and the alternative laws, the statements and their hypotheses, the agreement of docstring and record with the code, the dispositions above, and the open status of the residual items.
