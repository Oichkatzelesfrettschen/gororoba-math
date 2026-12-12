# Review: the level-five Gram quartic bound by ring certificate

Pull request 205 (`cd-gram-quartic-level-five`) proves `Tower.trace_gram_mul_gram_le_five`, trace (M_a ^ 2) <= 88 |a| ^ 4
for every a of the real tower at level five, and `Tower.exists_trace_gram_mul_gram_eq_five`, that some unit attains
88, by replaying the sum-of-squares certificate of `rocq/quantum/A5QuarticMaximum.v` with `ring` over the 528 entries
of M_a that `ci/gram_quartic_lean.py` renders. Tier T3 (a proof, over 300 lines). codex (gpt-6.2-sol, high) and agy
(gemini-4-neon-high) read e9008483b from one brief; the owner chose the pair alone. Another agent working for the
owner then added f0e07b1a7, 0610c68c2, 94ead5bfd and e22455a to the branch (the interpreted-source theorem
`source_maximum_and_frames`, the shared Cartan frame, the findings pin move to gororoba-quantum c720db57c, and its own
review record, `docs/archive/reviews/gram-source-cartans/record.md`); the same pair read e9008483b..de19d281c from a
delta brief. The Advisor reads last.

## Findings and outcomes

| # | Reader | Finding | Outcome |
|---|---|---|---|
| 1 | codex | `--write` follows a linked destination or parent and can rewrite a file outside the module directory | Fixed in de19d281c (containment check, staged replacement) and 6d314d7 (every step through a descriptor of the directory reached from the checkout root without following a link) |
| 1a | codex | A late failure leaves some modules rewritten | Boundary: a failure while staging leaves every module as it was; a failure among the five atomic replacements leaves the earlier ones replaced, which `--check` reports and a second `--write` repairs (`write_all` docstring) |
| 2 | codex (delta) | The pathname check of de19d281c and the later staging resolve paths again, so an ancestor swapped between them escapes | Fixed in 6d314d7, as in 1 |
| 3 | codex, agy | `--check` compares text read with universal newlines, so a CRLF copy passes; the self-test covers two gross perturbations of the polynomial data only | Fixed in de19d281c and 6d314d7: `--check` compares bytes; the self-test refuses a coherent sign flip of the first exterior sum (text and polynomial), a doubled and a dropped summand, a one-digit and a CRLF module on disk, a missing file, a linked directory, a hard-linked file, an over-width line comment, a nested block comment and four unsafe write destinations, and accepts its controls; three planted generator mutants (CRLF-blind bytes, a followed link, an accepted hard link) each fail it |
| 4 | codex, agy (delta) | `--check` follows a linked parent directory and the self-test never runs the on-disk check | Fixed in 6d314d7, as in 3 |
| 5 | codex, agy (delta) | Staging creates mode 0600 files | Fixed in 6d314d7: a replaced module keeps its permission bits and a new one takes 0644 under the umask |
| 6 | codex, agy | `wrap_lean` glues every word ending in `x`, splits an over-width line comment into code, and leaves orphan words and alternating indents | Fixed in de19d281c and 6d314d7: the atom `x n#5` is matched by a regular expression, an over-width line comment or nested block comment stops the script, bullet continuations indent, and templates hold one paragraph per line, and 9e213b7 rewords the two bullets that left `x`.` and `five.` alone on a line; the generated modules change only in comments and line breaks (`git diff --ignore-all-space`, both readers) |
| 7 | agy | The `decide +kernel` rule of AGENTS.md applies in substance to the closed-sign `simp` evaluation, and the docstrings state no size or cost | Fixed in de19d281c: each part states 132 entries, 8,448 closed sign terms over 1,024, 992, 960 or 928 distinct argument pairs, and its measured build and replay cost; the main module states its build (102 to 106 s, 6.9 GB) and replay (24 s, 2.2 GB); both readers confirm the counts from the source |
| 8 | agy | README, docstrings and ledger say equality holds at (e_1 - e_10 + e_18 + e_25)/2, which the existential theorem does not expose | Fixed in de19d281c and 58644794e (the theorem reads as existence and its proof takes that unit); 94ead5bfd adds `source_witnesses`, which names both unit witnesses in Rocq |
| 9 | agy | Placement `both` needs a general Lean theorem and a Rocq instance bridge; the Lean theorems fix the level | Fixed in 58644794e: the row keeps the rocq placement of a fixed-dimension certificate and names the Lean proofs as a second proof |
| 10 | agy | The headline partners are coordinate theorems with a "narrower" reason, where `RecursiveGram` states the same proposition on the tower | Fixed in 58644794e: partners `RecursiveGram.recursive_bound` and `recursive_unit_maximum`; codex (delta) confirms the same algebra, sign branches, dot product and quantity |
| 11 | agy | The ledger note dropped the open item "one theorem composing that identification with the bound" | Fixed in f0e07b1a7: `source_maximum_and_frames` composes `cd_sign_source_returns_sigma` with the bound, attainment and equality frames; both delta readers confirm fuel >= 12 is non-vacuous at level five |
| 12 | agy | README uses non-ASCII symbols in the new row and omits the challenge module from its list; ci/check.sh's header omits the generator step | Fixed in 58644794e and de19d281c |
| 13 | codex | The solution docstrings should name the Rocq partners; the generated title lacks the qualifier |a| ^ 4 | Fixed in de19d281c; the challenge docstrings name the tower partners in 5938e15 |
| 14 | agy | The generator steps may push `sh ci/check.sh --quick` past its budget | Refuted by measurement: `--self-test` 0.46 s and `--check` 0.52 to 0.65 s on the compute host (the gap identity is computed once) |
| 15 | codex, agy | `ci/check_external_kernels.sh` has not confirmed the axiom report before README cites the headline | Closed after the merge. Both level-five theorems pass all three external kernels at 8ccd9baf7 and 9f6f0cee2. |
| 16 | agy | The hosted replay of the six new modules in parallel batches is unmeasured | `lean.yml` dispatched on de19d281c (Validation) |
| 17 | agy (delta) | f0e07b1a7 changes both `_RocqProject` files and adds a `vm_compute` source with no recorded Rocq gate | `rocq.yml` dispatched on 5938e15 (Validation); the other agent's record reports a local Rocq 9.3.0 kernel check of both sources |
| 18 | codex, agy (delta) | A5-242 moved to `boundary` at the pin and still reads "open" under the clause for unasserted claims | Fixed in 5938e15: measurement clause, note with the source status; the count of that clause moves to 209 |
| 19 | codex, agy (delta) | A5-746 and A5-748 state laws over every real t and theta and sit on rocq alone | Fixed in 5938e15: placement both, as A5-726 and A5-730; counts 8 both owed, 441 rocq owed, eleven rows on `both` |
| 20 | codex (delta) | A5-741, A5-742 and A5-750 assert arc realization by curve selection and A5-743 an analytic Rees isomorphism beside finite certificates | Refuted by precedent: A5-411 and A5-412, placed in a reviewed pin move, keep the same real-arc limit statements on rocq, where the finite fiber computation is the certificate and curve selection a cited theorem; A5-743 is `survives` under its germ hypothesis |
| 21 | codex (delta) | A5-755's statement omits the distinct pure-basis hypotheses | Boundary: the statement column holds the source's own prefix; the source row and its producer carry the hypotheses |
| 22 | agy (delta) | A5-756 and the row "A5 quartic maximum" disagree on proofs and open items | Fixed in 5938e15 (A5-756 names the Lean proofs) and 94ead5bfd (both rows cite `source_witnesses`; the open item is the byte binding of cd_core.py outside the kernel) |
| 23 | codex, agy (delta) | `SharedCartanBasis.v` serves the Cartan work, not the quartic; `shared_e6_cartan` iterated the E8 pairs | The pair set is fixed in 94ead5bfd; the module stays on this branch as its author placed it, with `ci/compare_shared_cartan.sh` comparing it with gororoba-open on demand |
| 24 | agy (delta) | f0e07b1a7 and 0610c68c2 carry no evidence sentence | Boundary: commit history keeps its bytes; the other agent's record carries their evidence |
| 25 | agy (delta) | Parts 1 to 3 state the replay time of part 0 only | Boundary: each docstring names part 0 as the measured part. The full Lean workflow on 53ebc0759 replays the library. The external check covers the dependencies of both headline theorems. |
| 26 | agy (delta) | A5-756 paraphrases its source where its sibling rows cut the source at 30 words | Fixed in e60c971: the statement is the source's first 30 words, cut with "..." |
| 27 | other agent's reader | `lean/Challenge.lean` imported `Challenge.GramQuarticLevelFive` beside modules that restate `Tower.re`, which reports a duplicate declaration | Fixed in 94ead5bfd: the quartic challenge builds on its own through the `Challenge.*` glob |
| 28 | Advisor | The comparator verdict is bound to e9008483b; both docstring sets and `lean/Challenge.lean` changed since | Closed after the merge. The comparator accepts both statements on main at ec67475c1. The external kernels also accept both results (finding 15). |
| 29 | codex (round one) | The gororoba-quantum state entry `cd-alternativity-a5-maximum` still says no machine-checked proof exists | Boundary: gororoba-quantum's record; its citation update follows this merge on the owner's word |

Both readers trace claims 1 to 4 of the first brief to source: `gram` is (L_a)^T L_a, the entry at (r, j) is
sign(r xor j, j) a_(r xor j), the Python `sign` follows `Tower.negSign` on every branch (and a difference could only
fail the build, since the kernel checks each entry), the 26 summands transcribe the Rocq certificate term for term,
and the bound and witness theorems state what the records claim.

## Results and hypotheses the review adds

- Computed (agy's prediction in its report, then an exact rank check on the compute host, 2.9 s): the number of
  monomials of the entry (i, j) of M_a equals the nullity of L_(e_i + e_j) for all 496 pairs at level five and all
  2,016 at level six. The sizes at level five are 0, 4, 8, 12 (202, 84, 84, 126 entries) and at level six 0, 4, 8, ...,
  28 (498, 252, 168, 168, 168, 168, 252, 342), as predicted. agy's derivation: the coefficient of x_p x_(p xor i xor j)
  is 0 or +-2 according to an aligned-pair sign product.
- Deduction (agy): R <= 88 with the divisibility of eigenspace dimensions by 4 and the eigenvalue 1 of
  `GramEigenspaceQuaternion` gives dim ker L_a <= 16 for every nonzero a in A_5, since a kernel of dimension 20 leaves
  at most three blocks summing to 8 and forces tr M_a^2 >= 102.
- Hypothesis (codex, agy): the level-six route costs 13 to 50 minutes for the ring step, with peak memory unbounded by
  the level-five measurement; a level-six certificate (R <= 344) does not exist yet.
- Hypotheses on MATH-366 and MATH-367 (both readers): the doubling bound S_2d <= 4 S_d gives 352 at d = 64 from this
  base case; top-two block sums need prefix bounds beyond the trace.

## Validation

On an x86-64 Linux host (WSL) with Lean 4.35.0 and Mathlib v4.35.0:

- `sh ci/check.sh` with ruff 0.14.11: pass on e9008483b (468 s: build with warnings as errors, axiom audit, kernel
  replay of every module with the fixture rejected).
- `lake comparator` with `lean/Challenge/GramQuarticLevelFive`: "Your solution is okay!" on e9008483b; a challenge
  stating 87 is rejected.
- `sh ci/check.sh --quick`: pass on de19d281c and 5938e15 (40 s on a loaded host).
- `ci/gram_quartic_lean.py --self-test` and `--check`: pass on 6d314d7; three planted mutants fail the self-test.
- Hosted `lean.yml` on de19d281c (run 48882635247): success; the full gate step, kernel replay included, took
  17.5 minutes. 9e213b7 later changes the solution docstring.
- Hosted `quick` on 5938e15 (run 48884291264): `quick`, `build` and `main-gate` success. GitHub canceled `rocq-changed`.
  The dispatched `rocq.yml` (run 48884300709) passes on 5938e15.
- The comparator rerun and external checks below follow the merge of pull request 205.

## Post-merge validation

- The full Lean and Rocq workflows pass on the merge 53ebc0759 (runs 48889745237 and
  48889745192). The Lean gate includes library replay. The entry modules have
  no separate timing measurements here for parts 1 through 3.
- On 2026-12-12, `sh ci/check_external_kernels.sh` reports "all 117 headline theorems
  accepted by con-leche, con-ron and nanoda" at 8ccd9baf7 (632 s) and 9f6f0cee2 (483 s).
  Both runs accept both GramQuarticLevelFive theorems in an export of 11,953 declarations
  with axioms Classical.choice, Quot.sound and propext. Both commits descend from 53ebc0759.
- On main at ec67475c1, with Lean 4.35.0, `cd lean` followed by
  `lake comparator --config Challenge/GramQuarticLevelFive.json` gives
  "Lean default kernel accepts the solution" and "Your solution is okay!".
  The two `sorry` warnings belong to the challenge statements. The solution
  and the individual challenge module match 53ebc0759 byte for byte.

### Review of the validation evidence

The T1 review at 45526e83a checks whether the timings, counts and verdicts
belong to the cited revisions. The acting review checks the logs. Neon and
Sonnet were quota-limited. Muse Ember 1.1 Free read the published diff,
challenge configuration and two registry entries.

| Finding | Disposition |
|---|---|
| F1. Ancestry alone cannot establish identical inputs. | Checked with `git diff --exit-code` against 53ebc0759 at both external heads and ec67475c1. The GramQuartic modules, individual challenge and JSON, Lean toolchain, Lake manifest and build file, and external check script match. The registry grows from 112 Lean rows to 117. The two named rows stay unchanged. Each external log reports `GramQuarticLevelFive (2 theorems): accepted`. Times measure the two full runs on x86-64 Linux. The excerpts establish neither identical environments nor individual checker versions. |
| F2. Replay cannot supply timings for parts 1 through 3. | Boundary. Row 25 retains part 0 alone as the timed instance. |
| F3. The earlier Lean run predates two edits. | Both 9e213b7 and e60c971 pass `git merge-base --is-ancestor` against 53ebc0759. The first changes comment templates and docstrings. The second changes the ledger alone. The merge runs cover both. |
| F4. The quick result was incomplete and the comparator quotation does not name the results. | Fixed above using the job conclusions. The comparator exports `CayleyDickson.Tower.trace_gram_mul_gram_le_five` and `CayleyDickson.Tower.exists_trace_gram_mul_gram_eq_five` from both the challenge and the solution before acceptance. The comparison covers that challenge, independently of changes in the aggregate Challenge.lean. |

## Advisor

The Advisor finds no defect in the proof chain or the descriptor-anchored write path and asks for:

- the challenge docstring of 5938e15 rewrapped to 100 columns: done;
- checks read on the final head, and `rocq.yml` run 48884300709 awaited as the Rocq compile and kernel evidence
  for f0e07b1a7 and 94ead5bfd;
- a reading of 94ead5bfd: `source_witnesses` takes either named coordinate list, the README witness
  (e_1 + e_10 + e_18 - e_25)/2 among them, and gives a unit of the recursive tower with source quartic 88;
  `ci/compare_shared_cartan.sh` compares the 64 coordinates and 64 Cartan entries of gororoba-open's
  `e8_basis.rs` with the Rocq frame and rejects a reflected root and a changed diagonal;
- rows 1a and 25 to 29 above, the orphan bullets reworded, and the counts of `ci/claims/README.md` recounted from
  the final ledger (8 both owed, 441 rocq owed, 209 rows under the unasserted clause, eleven rows on `both`): they
  agree;
- `lake comparator` and `ci/check_external_kernels.sh` on the final head before the merge, one owner question on
  finding 23, and the other agent's worktree checked for unpushed work before the merge (clean at fbbb1e802).
