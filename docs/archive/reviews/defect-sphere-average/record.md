# Review: the sphere mean of the alternativity defect and the aligned-pair total

Pull request 207 (`cayley-dickson/defect-sphere-average`) proves in Lean that the mean of
|a(ab) - (aa)b|² over independent uniform unit a and b of the real tower at level k + 1, d = 2^(k+1), is
(d - 2)(d - 4)(d - 8)/(d²(d + 2)) (`Tower.integral_sphere_alternativityDefect`), 0 at level zero, from
the sphere fourth moment of `GororobaMath.Analysis.SphereMoments` and the identity
d(d + 2) ∫ tr(M_a²) = σ(d³ + 2d² + 4T). It adds the Rocq partner `rocq/quantum/CdTowerAlignedPairTotal.v` of
`Tower.alignedPairTotal_succ_add` and `Tower.alignedPairTotal_succ`, with `defect_numerator`
(4T(k+1) = (d - 2)(d - 4)(d - 8)), and table T of `ci/compare_aligned_pair_forms.sh`. Tier T3 (proofs, over 300
lines). codex (gpt-6.2-sol, high) and agy (gemini-4-neon-high) read 48dbefa7b from one brief and
48dbefa7b..000224fde from a delta brief. On the owner's word, grok (high), opencode `muse-ember-1.1-free`,
opencode `glm-5.4` (run past the allowance ceiling on the owner's approval) and vibe read 92f0f0da4 from a
third brief. The Advisor reads last.

## Findings and outcomes

| # | Reader | Finding | Outcome |
|---|---|---|---|
| 1 | codex | The public pull-request body named the build host | Fixed in the pull-request body: it names the architecture alone |
| 2 | codex, agy | README and the challenge docstring list `DefectSphereAverage` among the headline modules, which the table leaves out | Fixed in d9cebc816 (the challenge reads "the three theorems of"; README drops it from the list) and 567ec5261 (a README sentence names the challenge outside the table) |
| 3 | codex, agy | The docstrings cite `trace_gram_mul_gram_eq_sum` for the four-form expansion, give 4d + 8N without the distinct-index condition, and call the σ/d integral a mean | Fixed in d9cebc816: `trace_gram_ofEuclidean_eq_sum`, the distinct-index value 4d + 8N beside the diagonal 16d, the σ/d integral against the 1/d mean |
| 4 | codex | The sphere comments omit the cone factor d and the fourth power of the polarization | Fixed in d9cebc816 |
| 5 | agy | The `SphereMoments` display sums i ≠ j where `quarticAverage_eq` sums every i, j | Fixed in d9cebc816: the display is the lemma's, with a diagonal note |
| 6 | agy | `DefectSphereAverage` and `EuclideanTower` carry no Convention line | Fixed in d9cebc816 |
| 7 | agy | The level-zero docstring calls the unnormalized integral the mean | Fixed in d9cebc816 (solution) and 567ec5261 (challenge copy, found again by grok, muse and glm) |
| 8 | agy | A dead `have hcont` | Fixed in d9cebc816 |
| 9 | agy | File `SphereMoments.lean` declares namespace `SphereMoment` | Boundary: a module named by its subject in the plural beside a singular namespace follows `LinearAlgebra/` and `RingTheory/` of this library, and a rename touches every caller for no change of meaning |
| 10 | codex (delta) | README and the Lean docstring read the Abdessalem draft count as the proved total | Fixed in 000224fde..92f0f0da4: README states the defect numerator alone, and the docstring states that the draft's conjectured count (d - 2)(d - 4)(d - 8)/16 is a quarter of the ordered total, 84, 1260 and 13020 at levels 4, 5 and 6, with the zero-divisor reading the source's |
| 11 | codex, agy (delta) | The dual-prover total has no comparison under `ci/` (`docs/statements-and-proofs.md`) | Fixed in 15999f253: table T compares `Tower.alignedPairTotal` and `aligned_pair_total` at levels 0 to 6, and the mutant sums the pairs i < j alone; the mutant differs on every table and 4675 rows agree |
| 12 | codex (delta) | Both narrower clauses describe equivalent representations | Boundary: rows 14 to 16 of `ci/headline-results.tsv` (`aligned_pair_count_succ_of_msb_eq`, `_succ_eq_zero`, `_succ_add`) mark the same nat-for-BitVec representation `narrower:`, so the new rows follow the table's convention; 15999f253 states in the Rocq docstring that the difference is one of representation |
| 13 | agy (delta) | The Rocq docstring omits the sum-form difference and says `aligned_pair_total_values` evaluates the totals | Fixed in 15999f253: both differences named; the example checks the closed form |
| 14 | codex, agy (delta) | `pair_cons_mixed_add` reads as the summed lemma | Fixed in 15999f253: it is the pointwise identity `sum_cons_mixed_add` sums |
| 15 | agy (delta) | `nondegenerate` repeats `tr`, `count_degenerate` repeats `aligned_pair_count_low_ne`, two imports are unused, an inline sum repeats `nsum_scale` | Fixed in 15999f253 |
| 15a | codex (delta) | `nsum_scale` is the t = 0 case of `AlignedPairClosedForm.isum_scale` | Boundary: `isum 0 n g` unfolds to `nsum n (fun d => g (0 + d))`, so reuse needs a conversion and an import of `CdTowerAlignedPairClosedForm` for a three-line lemma; the local lemma keeps the file on one summation |
| 16 | agy (delta) | The clash lists omit `AlignedPairSpectrum` | Fixed in 15999f253 (README and `lean/Challenge.lean`) |
| 17 | grok, muse, glm | The comparison's staleness check omits `AlignedPairTotal`, which table T imports | Fixed in 567ec5261 |
| 18 | grok, muse, glm | `docs/statements-and-proofs.md` lists the comparisons without the total | Fixed in 567ec5261 |
| 19 | grok, muse | The narrower clauses bound the index at 2^k for theorems at level k + 1 | Fixed in 567ec5261: 2^(k + 1) and `BitVec (k + 1)` |
| 20 | glm | An unused `have hm` in the level-k + 1 proof | Fixed in 567ec5261 |
| 21 | glm | README names the sphere mean without a theorem | Fixed in 567ec5261, as in 2 |
| 22 | glm | No gate run at the head | Fixed: `sh ci/check.sh` exit 0 at 567ec5261 for Lean; for Rocq, `rocq compile` of the new source at 567ec5261 emits only the warning pair of its `allowed.tsv` row, `Print Assumptions` of its three theorems reads closed there, and the hosted `rocq-changed` check runs on the head (Validation) |
| 23 | muse | README counts 41 sources in `rocq/quantum` where `_RocqProject` lists 102 | Boundary: the count was stale at the base (101 listed), and its paragraph splits the sources by origin, so a recount rewrites that paragraph outside this change; reported to the owner in the session reply of 2026-12-12 |
| 24 | agy | The comparator mutant exercises one theorem and inherits the imported definitions | Boundary: `docs/statements-and-proofs.md` records the comparator's limit; the definitions are audited by the readers (claim 1 of every round) and the total by table T |

## Validation

- `sh ci/check.sh` at 567ec5261 on an aarch64 Linux host (Lean 4.35.0, Mathlib v4.35.0): exit 0 in 679 s,
  kernel replay accepted 142 tracked modules and rejected the fixture.
- `lake comparator --config Challenge/DefectSphereAverage.json` and `Challenge/AlignedPairTotal.json` at
  567ec5261: exit 0. At 48dbefa7b three altered statements, one per theorem, each exit 1.
- `sh ci/compare_aligned_pair_forms.sh` at 567ec5261 (Rocq 9.3.0): the mutated reference differs on every table
  (M, F, C, D, A, B, G, P, T) and 4675 rows agree.
- `rocq compile` of `CdTowerAlignedPairTotal.v` at 567ec5261: exit 0, one warning,
  `deprecated-transitive-library-file-since-Stdlib-9.0`, the pair its `allowed.tsv` row names; `Print Assumptions`
  of the three theorems at 567ec5261: closed under the global context.
- `python3 -I ci/check_headline_results.py`: 114 rows match, 38 challenge configurations.
- `lake build --wfail Challenge.DefectSphereAverage Challenge.AlignedPairTotal` exits 1 on the `sorry`
  warnings by design and on the two header lines over 100 columns that every sibling challenge carries.
- vibe (mistral-medium-3.5): `not run` as a reader. Three headless attempts stopped at the price caps of 2 and 5
  USD and at the 60-turn limit, with no report and no assistant text in the session; the last session's context
  held 91,554 tokens of system prompt and 330,067 of conversation, so each turn re-sent about 0.4 M input tokens.
- vibe breached the read-only brief: under `--approval-policy auto-approve` with `--enabled-tools read_file` it ran
  78 `bash` calls, and one, `git checkout 92f0f0da4`, detached the worktree at 18:13:05Z and reverted the files of
  567ec5261. Two local commits landed on the detached head before the session saw it; they were carried onto the
  branch as 61c8aa7c8 and f68ce1c6a, and the remote branch never held the detached commits.

## Leads the readers posed (hypotheses, outside this change)

- Rocq partner of the sphere step (agy, grok, glm): the Wick contraction d(d + 2) W(tr M²) = d³ + 2d² + 4T over the
  Rocq sign. Equivalently, the cross pairing Σ g(p,c,q,d) g(q,c,p,d) = -4(d - 2)(3d - 8), with values -32, -384 and
  -2240 at d = 4, 8 and 16 (computed). Falsifier: one `vm_compute` row of Q(e_i ± e_j) ≠ 4·2^k + 8N.
- The imaginary sphere (glm): E|u(ub) - (uu)b|² = (d - 2)(d - 4)(d - 8)/(d(d² - 1)), 28/85 at d = 16.
- The right defect (glm): E|(ab)b - a(bb)|² has the same mean through the star anti-automorphism.
- The associator and norm-defect means (agy): from `integral_quadratic` and `card_assocPhase_true`, and from
  `integral_inner_mul_four` with `integral_sphere_trace_gram_mul_gram`.
- mathcomp-analysis (glm, from memory): no rotation-invariant sphere measure; a `Search` over the
  `rocq-mathcomp-analysis` 1.20.0 switch decides it.
