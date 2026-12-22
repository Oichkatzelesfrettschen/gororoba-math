# Review record: the minimum of the Leech lattice and a table of prior formal work

Pull request 388, branch `lean/leech-minimum`, tier T3 (proofs under `lean/`). `agy` on gemini-4-neon-low read 24beb3864; the free `opencode-go/subq-savant-1.4-free` reader and `grok`, high effort, read febf24c49. None ran Lean. The owner chose grok high and the best free reader for the T3 pull requests of the same day; that answer covers this one. agy and grok enumerated the 4096 Golay words outside the repository: weights 0, 8, 12, 16, 24 with counts 1, 759, 2576, 759, 1.

| Claim | agy | Savant | grok | Disposition |
|---|---|---|---|---|
| 1. `leech` is the Leech lattice in its usual scale | holds | holds; determinant 1 not a theorem | holds; the same | holds, the docstring says what is unproved |
| 2. The docstrings claim no more than the theorems | one overstatement | the deep-hole sentence | the deep-hole sentence | see 2 and 3 |
| 3. The sentence on gororoba-open's E-054 | holds, program read | not reachable | not reachable | holds |
| 4. Apache-2.0 section 4 | NOTICE lines missing | met | met | fixed, see 1 |
| 5. The table rows | local rows hold | local half holds | local half holds | each upstream line was opened by the author |
| 6. The pin moves without a change | holds | not reachable | not reachable | holds |

## Findings and dispositions

1. agy 1, the notice cited `NOTICE` by path: fixed, the header and the pertinent lines are quoted.
2. agy 2, "a triangular basis" while spanning is unproved: fixed.
3. Savant 2 and grok 1, the module text names the deep-hole distance `√2`, which no theorem proves: boundary. The text says that it cites the covering radius without a proof.
4. grok 1, covolume 1 of the row span is stated for a determinant: accepted, `2 ^ 36 = √8 ^ 24` stands in the sentence.
5. The Advisor, a kernel evaluation needs its size and cost in a docstring: fixed for each, and the kernel rejects the Golay table with one exponent changed.
6. Savant and grok, private lemmas close to library facts (`word_rowNum_mem`, `ones` beside `Nat.popCount`): kept. The recursion of `ones` is what the kernel evaluates in 3.3 s.
7. Spanning by the 24 rows: open. grok sketches a count of `2 ^ 36` classes modulo 8 in about 70 lines.
8. agy's conjecture, that the lattice is integral: proved as `Leech.inner_leech`.
9. The Zen rows Muse, DeepSeek and HY4 refused on their usage limits; Savant stands in.

## Measured

On the compute workstation, Lean 4.35.0 over the built library of 59b098c8, on the committed file (sha256 4b854f97068d13d2847d489c775e547f8c87cb09430b938deaf6714d670e6303):

- `lean -DwarningAsError=true` with the options of `lean/lakefile.toml`: exit 0 in 7 s.
- `#print axioms` of four headline theorems: `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` on the module: exit 0. `sh ci/check.sh --quick`: pass at 24beb3864.
- `sh ci/check.sh` and `ci/check_external_kernels.sh`: not run.
