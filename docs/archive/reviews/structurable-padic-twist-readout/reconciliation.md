# Review reconciliation: structurable tensors, parameterized splitting and twist readout

Tier T3. First reader: agy, Neon high, on `e77052f09`.

| # | Finding | Disposition |
|---|---|---|
| 1 | Row A5-755 says that the sign holds in the labeled basis and not up to isomorphism, and no cited theorem carries it | Fixed: `star_twMul` for every pure-preserving twist, `star_twMul_idPureTwist` for `I` and `-I`. |
| 2 | The probability theorems are stated on `probeVec`, not on `twMul`, and leave out that `a` and `b` are nonzero | Fixed: scale invariance of the three probabilities and `phaseReadout_twMul_eq` on the product itself. The five arm theorems stay as instances on the halved product. |
| 3 | The row omits `exists_probe_pair`, the normalized intensities and the bridge to `cd_sign` | Fixed: `exists_probe_phaseReadout_rat`, `qindTwist_twMul_intensity_eq_id`, and the row names what `PythonSign.cdSign_eq_sign` proves and what is read. |
| 4 | The module header overstates `H_2` in characteristic 2 and states a dimension without a theorem | Fixed: the header describes matrices with scalar diagonal, counts parameters and names the trivial case. |
| 5 | Two docstrings state a pointwise equivalence where the theorems are existential | Fixed: both docstrings state the existence form; the header lists `exists_normSq_eq_zero_two_iff_padic`. |
| 6 | `compare_structurable.py` rounds a float without a check, and its mutants act on the output text | Fixed for the rounding: the harness asserts integer values. Boundary for the mutants: they calibrate the comparison, and each side computes with its own library. |
| 7 | Three naming slips and one ambiguous count | Fixed. `structurableDefect_tensor_eq_zero` in `Tower` stays on the parameter `-1` form that its statement shows. |

The reader confirmed Allison's identity for `i, j <= 3`, the sedenion witness, and both splitting criteria with zero
parameters, by its own exact computation.
