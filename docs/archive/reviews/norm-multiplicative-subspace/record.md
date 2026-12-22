# Review record: the largest norm-multiplicative subspace and two-term zero divisors

Pull request 384, branch `lean/norm-multiplicative-subspace`. Tier T3 by the workspace guide (proofs under `lean/`).

Two readers read one brief (`brief.md` beside this file) at 38e9b3c34: `agy` on gemini-4-neon-low, and the free `opencode/nemotron-3.5-lightning-free` reader. Neither ran Lean. The fixes are in c2c5f63f1. The owner chose no further reader. The Advisor read 3aed24f4e last and found no fault in the statements or proofs. The hosted Codex round on 3aed24f4e found no major issue. The later commits complete this record and merge `main`; neither changes a Lean file of this pull request.

| Claim | agy | Nemotron | Disposition |
|---|---|---|---|
| 1. `isGreatest_finrank_normMul` is the dimension statement | holds | holds | holds |
| 2. Attributions to Moreno | scope differs: his Theorem 2.3 starts at level 4 | consistent; paper not opened | docstrings name the level |
| 3. `exists_mul_eq_zero_iff` is the full two-term criterion | holds | holds | holds |
| 4. The four-member set is maximal | true by hand; prose omits `0 < a < 2 ^ k` and has no theorem | prose without a theorem | proved as `Tower.doubledPair_maximal` |
| 5. "exactly when `a ^ 2 = b ^ 2 ≠ 0`" | false at `a = b = 0` | no mismatch | agy survives; docstring fixed |
| 6. `PureHalves` duplicates `DoublyPure` on purpose | holds | holds | holds |

## Findings and dispositions

1. agy 1, the module docstring at `a = b = 0`: fixed. The zero combination annihilates every element while `a ^ 2 = b ^ 2 ≠ 0` fails; the docstring now carries the hypothesis of the theorem. This refutes the second reader's verdict on claim 5.
2. agy 2, the Hurwitz-Radon line omitted `n ≥ 3`: fixed.
3. agy 3 and Nemotron's additional finding 1, the maximality of the four-member set: fixed by the theorem `Tower.doubledPair_maximal`, for `a ≠ 0` at level `k + 1 ≥ 4`.
4. agy 4, the level of Moreno's statements: fixed. On the page of arXiv:math/0404395, Lemma 2.1 and Theorem 2.3 are stated from level 4 on and Theorem 3.3 from level 3 on; the nullity bound gives the dependence at level 3 as well.
5. agy's list of duplicated lemmas: `star_eq_neg`, `mul_self_of_pure`, `re_smul_one`, `dot_mul_left_pure` and `dot_mul_self_pure` are private to the module, and the second and third are proved from the library lemmas agy names.
6. Nemotron's "simpler library lemmas": `common_column_or_row` and `finrank_le_map_add` are declared by this change, and `sum_sq_anticommEntry_eq_finrank` is one it uses. Refuted as duplicates.
7. agy's conjecture, that maximum pair-free sets span norm-multiplicative subspaces and conversely: proved as `Tower.normMul_of_mem_unitSpan`, `Tower.pairFree_of_normMul` and `Tower.mem_maximumPairFree_iff_normMul`.
8. Nemotron's conjecture, that the four-member set is the unique maximal set the recursion generates: refuted. The recursion generates the maximum sets, of `n + 5` members, and the four-member set is not one of them. Its proposed falsifier is settled by finding 3.

## Measured

On the compute workstation, Lean 4.35.0 over the built library of 59b098c8, at c2c5f63f1:

- `lean -DwarningAsError=true` with the options of `lean/lakefile.toml` exits 0 on both modules (`NormMultiplicativeSubspace.lean` sha256 c109fba0a55a0408…, `TwoTermSingularity.lean` sha256 f804f8e062e1189c…).
- `#print axioms` of seven headline theorems, in a file that imports `GororobaMath` and both modules: `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` exits 0 on each module.
- `sh ci/check.sh` and `ci/check_external_kernels.sh`: not run.
