# Review record: claims-ledger rows of the limiting Gram law and its strict tail

Pull request 367, branch `claims/gram-limit-tail-rows`. Tier T3 (structured data and a gate script), read by `workspace/review_tier.py` of gororoba-infrastructure.

Readers, per the owner's ruling of 2026-12-18 (codex is out of usage until 2026-12-21, so no codex reader and no hosted `@Codex review` round): `agy` on gemini-4-neon-low and the free `opencode-go/subq-savant-1.4-free` reader on one brief (`brief.md` beside this file), then the Advisor. agy read 75b23427c; Savant read 3cce7695c. Both read the two source READMEs through copies of gororoba-quantum at the pinned commits. The launcher was also given `opencode/muse-ember-1.1-free` and ran Savant alone.

The branch places 35 rows: 4 proved, 11 partial, 17 owed and 3 no-proof-owed.

## Findings and dispositions

| Reader | Finding | Disposition |
|---|---|---|
| agy 1, Savant 8 | Moment determinacy reads "among probability measures", wider than `unique_law`, whose `Represents` carries support on `[0, ∞)` | fixed in 3cce7695c: "among probability measures on [0, ∞)" |
| agy 2, Savant 3 | First seven moments omits the order-two, order-three and order-seven theorems | fixed in 3cce7695c and de35b2208: the proof column lists `target_small`, `second_limit`, `third_limit`, `uniform_mean`, the fourth to sixth limits and `uniform_seventh_limit`; the source line moves to 119, where the values stand |
| agy 3 | Witness quartic identity omits `GramWitnessTransfer.transfer_formula` | fixed in 3cce7695c: partial with that theorem |
| Savant 6 | Witness quartic: a finite range under a clause for every level | fixed in de35b2208: the clause names a result already in a proof tree |
| agy 4 | Octonion Gram moments under the analysis clause | fixed in 3cce7695c: partial with `dot_mul_self_of_le_three` under the fixed-algebra clause |
| agy 5, Savant 7 | Gaussian block enclosure drops `m ≥ 2` | fixed in 3cce7695c |
| Savant 1 | Mass beyond four and beyond 4.3933 are owed though `GramLimit.gramTail` proves positive mass beyond 4.3933 for every law with the listed moments | fixed in de35b2208: both partial with `gramTail`, open the seventh moment of the limiting law in the library; `tail_of_one_limit` and `tail_of_seventh_value`, which state the almost-sure lower limit of the empirical fraction, move to the row of that claim |
| Savant 1, 2, 3 | `lean/certificates` proves the seventh value, the lower enclosure and the root isolation | Boundary: `ci/check_claims_ledger.py` resolves proof entries in the library and the Rocq trees, and `lean/certificates` is the on-demand certificate tree outside the library, so those rows stay partial or owed and their notes name the certificate theorems |
| Advisor | The constants of the seventh moment appear in `rocq/quantum` | fixed in the record commit: First seven moments takes the both-axes clause with `GramOrbitSums.orbit_sum_7` and `GramSeventhCount.seventh_instance`, the Rocq check of the weighted orbit sum 5019681961/9035415, and the pencil root isolation moves to the certificate clause, owed in Rocq, its Lean certificate named in the note |
| Advisor | The other `rocq/quantum/Gram*.v` files may discharge owed rows | swept all 22 files: `GramStrict.v` proves the telescoping and absolute convergence of the tail series from the truncation bound as a hypothesis, and `GramWitnessTransfer.v` proves the witness closed form and its run form; both join the notes of Tail series rate and Witness quartic identity; the other files carry the transfer, sine and window steps behind Lean theorems the rows already cite |
| Savant 4 | Rational moment limits omits `Pairing.factorial_bound` | fixed in de35b2208 |
| Savant 5 | Spectral tail estimates says 0.0056, above the dimension-16384 mean 0.0055898 | fixed in de35b2208: 0.0055 |
| Savant 9 | Third path determinant names an undefined `G` | fixed in de35b2208: `det(zI − L_x^T L_x)` |
| Savant 10 | Junction closure and Enclosure width span several lines | Refuted: a source anchor names one line, and each anchored line carries the row's decisive value (the dimensions 7, 4, 10; the width bound) |
| Savant, coverage | Eight asserted claims carry no row: the weighted Hankel positivity, the seventh-order witness integral, mass beyond 4.18, the positive lower limit of the fraction, the pencil root isolation, the moment count for unit error, the finite moment recurrence, the seventh-order lower integrand | fixed in de35b2208: eight rows, and Mass beyond four keeps the threshold 4 alone |

## Conjecture (Savant)

The upper enclosure `p ≤ 5637793722697/195379853383612` follows from `exact_moments` by expanding `E Q²` and checking that `Q(4 + y)` has positive coefficients. Falsifier: a nonpositive coefficient of `Q(4 + y)`, or `E Q² ≠ 5637793722697 Q(4)` under the exact moments. Cheapest test: one certificate file with `norm_num` and `positivity`.

## Measured

On the build host with partial clones of gororoba-open and gororoba-quantum at the pins: `expected_sources.py --write` writes 1542 sources; `expected_sources.py` reports 1542 sources matching; `ci/check_claims_ledger.py` reads 1542 rows matching the library and the Rocq trees.
