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

## Rocq pairing partner round

The brief asks whether the four signs come from left multiplication, whether the three pairings
give the Gram trace and the defect numerator, and whether the headline rows describe the
difference between the proofs. Test the diagonal, the two small successor levels, reversal of the
operands and omission of the third pairing. Check the import graph, reuse and the scope of each
comment. Seek further moment identities with a falsifier.

Codex (gpt-6.2-sol, high) reads 11543e2c8..bc243e027. The revised brief covers
11543e2c8..8ccd9baf7 for the acting Codex review, agy (claude-sonnet-5-5-high),
Grok (high), OpenCode Go Muse (muse-ember-1.1-free) and GLM (glm-5.4).
The acting review precedes reconciliation with the independent reports. The two OpenCode readers
have source access only. Their reports cite the supplied runs. The acting review checks the
rules, the diff and the arithmetic separately. Under the acting Codex exception this
reconciliation replaces a nested Codex call and the Advisor stage.

| # | Reader | Finding | Outcome |
|---|---|---|---|
| 25 | codex, grok, muse, Sonnet | Missing external kernel evidence for the three sphere results | Fixed by the run at 8ccd9baf7 below. The first README citation predates that run. |
| 26 | codex | Successor and zero rows use the generic level bound | Fixed in 8ccd9baf7 for the successor and by removing the generic clause at zero. The zero row now identifies the single index. |
| 27 | codex | The third pairing could read as a sum over two indices | Fixed in 8ccd9baf7. At fixed p and q the product of four signs sums over all d indices. |
| 28 | codex | Local sign and unused sign lemma | Fixed in 8ccd9baf7 by using TowerSign.sign and removing sgn_xorb. |
| 29 | codex, grok, muse, glm, Sonnet | Reuse the generic sum or the natural sum | Boundary. RingTowerBasis.dsum takes ring operations through a functor. GramWick.zsum keeps integer operations explicit and zsum_of_nat transports nsum. Natural sums alone cannot express negative terms. |
| 30 | codex, grok, muse, glm, Sonnet | wick_defect_succ duplicates defect_numerator | Refuted as a duplicate. The latter truncates subtraction in nat. Both reuse aligned_pair_total_succ. The integer proof computes d = 2 and 4 separately before casting bounded differences. |
| 31 | codex, grok, muse, glm, Sonnet | Right multiplication has only a finite observation without its platform | Fixed by paired_sign_right and wick_gram_right_eq. The two square products and transpose_cancel on the third pairing give equality at every level. A single signed entry distinguishes the operands. |
| 32 | acting, grok | The clash sentence has a singular subject and obscures transitive imports | Fixed in README.md. DefectSphereAverage reaches AlignedPairSpectrum through AlignedPairTotal and AlignedPairEndpoints. Challenge.AlignedPairSpectrum restates alignedPairCountMultiplicity. |
| 33 | acting, grok | The level-zero row says Lean averages over b | Fixed in ci/headline-results.tsv. The zero theorem integrates a pointwise zero function twice without normalization. |
| 34 | glm, Sonnet | The four signs rely on a comment for their relation to the product | Fixed by column_coeff_sign and gram_sign_rows. The integer product supplies both column coefficients in each of two rows. The substitution i = r XOR p is its own inverse. |
| 35 | glm | The convention omits the index correspondence among the differences | Fixed in the module header. At level k a natural index below 2^k represents a BitVec k. |
| 36 | acting, glm | The title could mean the square of the trace and the README calls the results counts | Fixed. The contraction evaluates the trace of the square and the defect numerator. Lean supplies the integrals. |
| 37 | glm | The level-five value should lie within the sharp bounds | Confirmed. T = 5040 gives 54976 and the mean 54976 / (32 * 34) = 859/17 lies between 32 and 88. |
| 38 | agy | Neon high returns HTTP 429, individual quota reached | Substitution. The authorized fallback claude-sonnet-5-5-high returns a complete report. The wrapper exits 5 on another branch's tracking entry. The reviewed branch, commit and files stay fixed. |
| 39 | Sonnet | The registration omits the distinction between pairing an expansion and proving the defect operator identity | Fixed. The rows identify the expanded sums. Lean supplies the matrix identity at successor levels and associativity at zero. Rocq relates coefficients to multiplication but does not define a general polynomial functional. |
| 40 | Sonnet | The sum introduces a redundant equality of an index with itself | Fixed in wick_gram_eq. The inner sum selects the term directly with zsum_pick. |
| 41 | Sonnet | The digest search for the old count source stops early | Checked separately. A fixed-string git grep for its previous SHA-256 in gororoba-open and gororoba-quantum finds no pin. |
| 42 | Sonnet | A second contraction tests transcription independently of the total | The reader reports matching tensor sums through level five. The proof now checks both rows against the integer product. The finite tests below also distinguish a changed coefficient from a symmetry of the whole sum. |

### Validation

The reconciled source is 127e0daf3. Lean sources and theorem names match 8ccd9baf7.

- On aarch64 Linux, Rocq 9.3.0, `rocq compile -q -w all,+default -Q . "" CdTowerGramWick.v`
  passes in the quantum tree. The two warning pairs match the allowlist for the
  transitive ZArith_base import and disj-pattern-notation.
- `Print Assumptions` reports closed under the global context for `wick_gram_eq`,
  `wick_defect`, `wick_defect_succ`, `wick_defect_zero`, `gram_sign_rows` and
  `wick_gram_right_eq`. The expanded reports mention index irrelevance for
  `eq` and, where used, `Algebra.null`.
  `rocq check -silent -o -Q . "" CdTowerGramWick` passes with predicative Set,
  rewrite rules disabled, zero axioms and empty unsafe, type-in-type and
  assumed-positivity lists.
- `vm_compute` at levels 0 through 4 gives 3, 16, 96, 640 and 5952 on the left,
  the right and a separately written sum with transposed arguments.
  Omitting the third pairing gives 2, 16, 128, 1024 and 8192. The coincidence at
  level 1 makes that level alone an insufficient test. Row 3 of column 2 at
  level 2 gives 1 on the left and -1 on reversal. Both attempts to prove the
  reversed coefficient and the value 5953 at level 4 by computation fail as
  required by `Fail Definition`.
- Evaluating the expanded quartic at level 4 on e_1, e_1 + e_10 and e_1 - e_10
  gives 16, 96 and 96, with N(1,10) = 4.
- `python3 -I ci/check_headline_results.py` matches 117 rows and 38 configurations.
- `sh ci/check_external_kernels.sh` on 8ccd9baf7, 2026-12-12 19:00:35 to 19:11:07 UTC,
  exits 0 in 632 seconds. The terminal verdict reads
  "all 117 headline theorems accepted by con-leche, con-ron and nanoda".
  The run covers the three sphere results and the two level-five Gram results.


### Pairing leads and their limits

The earlier lead uses W for a sphere mean. With the unnormalized pairing of
`GramWick`, the correct identity is W(tr(M_a^2)) = d^3 + 2d^2 + 4T.
Only the sphere mean takes the factor d(d + 2). The third pairing contributes
4T + 2d^2 - d^3, hence -4(d - 2)(3d - 8) at successor levels.

These deductions from the pairing rule remain outside the formal statements.
The first two means also appear in gororoba-quantum,
`docs/evidence/cd-random-defect-spectral/README.md`.

- Codex, Grok, Muse, GLM and Sonnet derive the squared associator mean for three independent
  uniform unit vectors. Contracting once per vector gives 4N_d/d^3 for N_d nonassociating
  ordered basis triples. Each differing pair of products has opposite signs at the same
  XOR index. At successor levels `card_assocPhase_true` gives
  2(d - 2)(d - 4)(d + 6)/d^3. Enumerating both associations with `TowerSign.sign`
  gives sums of squared differences 672 and 7392 at d = 8 and 16.
- The same readers derive the squared norm gap. For unit a, put S = M_a - I.
  Its trace vanishes, so the fourth moment of b contracts (b^T S b)^2 to
  2 tr(S^2) before division by d(d + 2). Averaging in a gives
  8T/(d^2(d + 2)^2). At d = 16 the double contraction gives 2688 and the mean
  is 7/216. For a fixed normalized sum of basis vectors 1 and 10 the conditional
  mean is 1/18 since the unnormalized Gram quartic is 96. A different exact
  contraction would falsify the corresponding reduction.
- Codex proposes a mixed moment. Put X = b^T S b, Y = b^T S^2 b and
  m_j = E tr(M_a^j)/d. The same contraction gives
  Cov(X,Y) = 2(m_3 - 3m_2 + 2)/(d + 2). Substitution of the finite fit in
  gororoba-quantum, `docs/evidence/cd-left-gram-spectrum/README.md`, gives
  2(d - 2)(d - 4)(d - 8)(d - 16)/(d^2(d + 2)^2(d + 4)) at successor levels.
  The d = 32 substitution gives 35/2312. This checks the algebra of substitution.
  A different result from the 15 sixth-moment pairings at an untested level
  would refute the extrapolation.
- GLM proposes pointwise conjugacy of the Gram matrices. Writing a = x + y for
  scalar x and imaginary y gives L_a = xI + L_y with L_y skew by the adjoint
  identity. Thus L_a and its transpose commute. Conjugation intertwines right
  multiplication with left multiplication by the conjugate
  (`mulRight_eq_conj_mulLeft_star`). One unequal entry after conjugation
  would refute the pointwise claim. The formal equality here concerns the pairing.
  At d = 16 with a = e_0 + e_1 + e_10, all 256 entries agree even before
  conjugation, while row 3 of column 2 changes sign in the multiplication
  matrix. Indeed the defect operator annihilates 1, so M_a has 1 as an
  eigenvector with eigenvalue |a|^2. Symmetry preserves its orthogonal
  complement. Conjugation acts by a scalar on each of these subspaces.
