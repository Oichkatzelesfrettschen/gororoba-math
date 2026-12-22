# Review record: the pure norm-multiplicative elements of the next level

Pull request 394, branch `lean/norm-multiplicative-form`, tier T3 (proofs under `lean/`). `agy` on gemini-4-neon-low, the free `opencode/subq-savant-1.4-free` reader and `grok`, high effort, read ad33d3c20. None ran Lean. The owner chose grok high and the best free reader for the T3 pull requests of the same day; that answer covers this one.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. `normMul_mk_iff` is Moreno's Theorem 3.3 with the coordinate `s` | broader in level and in the degenerate cases | true; the attribution unclear | fixed, see 1 |
| 2. `mk_smul_add` holds at every level, no unused hypothesis | holds; purity could be dropped | holds | see 2 |
| 3. The module text | holds | holds, one missing `•` | fixed |
| 4. No declaration states either theorem | holds | holds | holds |

1. Moreno's theorem treats pairs with two pure halves, alternative exactly when both halves are alternative and linearly dependent: the text says so and says what `s` adds. The library's version starts at `n = 3`, since `Tower.NormMul.exists_eq` does.
2. agy and grok, the purity of `u` in `mk_smul_add` is needed by the proof and not by the statement: fixed. `Tower.NormMul.add_smul_one` shifts by a multiple of 1, and `mk_smul_add` drops the hypothesis.
3. grok, high effort, read ad33d3c20 as well: the reduction to the flexible law, the falsifiers of claim 1 and the absence of a duplicate hold.

## Measured

On the compute workstation, Lean 4.35.0 over the built library of 59b098c8 with `NormMultiplicativeSubspace` of main, on the committed file (sha256 18b8d8911ae2b67bc8a9eb420224710cc6cfcefbd4e1a3ed5287dfde2bba8bc9): warnings as errors, exit 0 in 4.3 s; `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` exit 0. `sh ci/check.sh --quick`: pass. The full gate: not run.
