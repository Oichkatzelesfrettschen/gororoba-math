# Stationary values of the real sedenion Gram moment

The T3 review covers the proof and warning inventory at 097c30d39.
The brief asks whether the source classifies every stationary value of
the normalized real Gram moment in dimension 16. It asks each reader
to seek a counterexample in the column convention, derivative, tangent
constraint, degenerate cases and endpoint witnesses.

## Statement check

- In `SedenionGram.column`, row r of column p
  selects i = r XOR p. The sign belongs to e_i e_p. The two ordered
  sums count both off-diagonal entries of the symmetric Gram matrix.
  The representation by functions on naturals allows every real
  16-tuple. Entries above index 15 affect neither form.
- `SedenionStationary.stationary` quantifies over every orthogonal
  velocity. Normalization in `moment` makes a tangent line equivalent
  for this derivative to its radial projection onto the unit sphere.
  `tangent_derivative` uses the real limit and the unit denominator.
- `critical_area` separates the zero determinant before cancellation.
  Rescaling each imaginary half and shearing the first along the second
  force both squared lengths to 1/2 and the dot product to zero in
  the remaining case. `stationary_values` proves attainment at e0 and
  (e1 + e2 + e11 + e12)/2, including stationarity in every direction
  tangent to the sphere.

## Local checks

Rocq 9.3.0 compiles both modules with `-w all,+default`. The warning
comparison accepts two existing Stdlib deprecation names per source.
`rocq check -silent -o CdSedenionStationary` passes at default conversion.
Its four axioms match `rocq/quantum/kernel-assumptions.txt`.
`Print Assumptions SedenionStationary.stationary_values` lists
`sig_forall_dec` and `functional_extensionality_dep`.
The separate replay of CdSedenionGram and CdTowerGramWick passes.
Both wick_gram_eq and wick_defect_succ are closed under the global
context in the ordinary assumptions report.

The upper witness refutes replacing 32 with 31 in the pointwise
identity. Specialization excludes 20. The repository quick checks
pass on the proof commit. Full repository builds remain outside
these targeted checks.

## Independent readings

The readers receive the same public proof sources, sign recursion and
questions through free OpenCode routes. These are static readings.
The kernel checks the terms separately.

- Muse Ember 1.1 finds the index partition, derivative, projected
  directions and witnesses consistent. Its reference to norms of 1/2
  means squared norms, as the equations in `critical_area` show.
- DeepSeek V4.1 Flash returns HTTP 429 at the free limit. It supplies
  no verdict.
- SubQ Savant 1.4 reaches the 180-second timeout after its start
  event. Nemotron 3.5 Lightning returns HTTP 429 at the free limit.
  Neither supplies a verdict.

## Analytic counterpart

The placement rule in `docs/statements-and-proofs.md` assigns real
analysis to Lean. At f45b31f8f the analytic theorem
`CayleyDickson.Sedenion.stationary_values` starts from the polynomial.
The Rocq instance also checks the finite trace expansion. The shared
convention uses scalar indices 0 and 8 and imaginary blocks 1 through 7
and 9 through 15. The comparison checks the same normalized quotient,
the derivative along every orthogonal velocity, the zero determinant
branch and both witnesses. The two kernels check their own statements
independently. The correspondence between encodings is a source review.

Lean 4.35.0 builds the module with warnings as errors. The module
passes leanchecker. The theorem uses propext, Classical.choice and
Quot.sound. Specialization excludes 20.

Muse Ember 1.1 independently compares the two statements on the free
route. Its check agrees on the quotient derivative, the projections
and the witness indices. The revised Rocq source passes kernel replay.

## Comparison of the two encodings

At eaec6beb2, `sh ci/compare_sedenion.sh` with ROCQ_BUILD_TREE set
to a build tree checks x_i = i+1 and v = e0+e1-e9. Both kernels prove
the same squared length 1496, pairing -7, block product 483, determinant
12544, directional derivative of the determinant -6944 and normalized
moment 36209664/2238016. Rocq proves that swapping either scalar with
its next coordinate changes the determinant. Repeating the comparison
with entries 0 and 1 exchanged on the Rocq side fails at the equality.
A source newer than its object stops the script with status 2.

The comparison tests a single input pair. The two classifications
remain separate universal proofs. The script expects an intact built
dependency tree and checks freshness of the two direct Rocq sources.

The additional free static readings of the comparison script yield
no verdict. Muse and SubQ time out. DeepSeek and Nemotron reach their
free limits. The local checks above exercise the script directly.
