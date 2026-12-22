# Review record: the pure norm-multiplicative elements of the next level

Pull request 394, branch `lean/norm-multiplicative-form`, tier T3 (proofs under `lean/`). `agy` on gemini-4-neon-low and the free `opencode-go/subq-savant-1.4-free` reader read ad33d3c20. Neither ran Lean. The owner chose grok high and the best free reader for the T3 pull requests of the same day; that answer covers this one.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. `normMul_mk_iff` is Moreno's Theorem 3.3 with the coordinate `s` | broader in level and in the degenerate cases | true; the attribution unclear | fixed, see 1 |
| 2. `mk_smul_add` holds at every level, no unused hypothesis | holds; purity could be dropped | holds | see 2 |
| 3. The module text | holds | holds, one missing `•` | fixed |
| 4. No declaration states either theorem | holds | holds | holds |

1. Moreno's theorem treats pairs with two pure halves, alternative exactly when both halves are alternative and linearly dependent: the text says so and says what `s` adds. The library's version starts at `n = 3`, since `Tower.NormMul.exists_eq` does.
2. agy, `hu` is needed by this proof and not by the statement, since `NormMul (c 1 + z)` and `NormMul z` are equivalent: open. A lemma for that shift would drop it; `normMul_mk_iff` needs pure `u` in any case.

## Measured

On the compute workstation, Lean 4.35.0 over the built library of 59b098c8 with `NormMultiplicativeSubspace` of main, on the committed file (sha256 45d0296ac5e465626dd490c1eb1c48797d5be6c9f5c9d811c80fda6c7b959a5a): warnings as errors, exit 0 in 4.3 s; `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` exit 0. `sh ci/check.sh --quick`: pass. The full gate: not run.
