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

## Second reader: opencode, DeepSeek high, on `7acbec472`

| # | Finding | Disposition |
|---|---|---|
| 1 | `Tower.structurableDefect_tensor_eq_zero` is stated on the parameter `-1` tower, and no theorem transports it along `equivTower` | Fixed in the text: the docstring and header say that the transport is not proved. |
| 2 | The document pairs `structurableDefect` with a crate method that returns the first failing tuple alone | Fixed: the text names what each side computes. |
| 3 | Two docstrings and row A5-755 leave out `2 ≠ 0`, the norm hypothesis, the factor 2 and the exclusion of column 0 | Fixed. |
| 4 | The level-2 criteria need nonzero parameters | Confirmed as stated; the hypotheses are in the theorems. |

The reader reproduced all 170 reference rows, the 32,768 octonion relations and the sedenion witness, and found the five
new theorems correct and not vacuous. The edits after this reading change prose alone.

Not run: the Advisor (the tool is absent from the session).
