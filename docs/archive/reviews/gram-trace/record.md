# Gaussian block window

The T3 review of a80f03f296be01dfb5f0a864c9e42d17196014ce tests the trace
derivative at ties, overlap normalization, signed primitives, division
at zero, the fourth moment, block centering, product order, rank,
diagonal energy, support endpoints and measurability. The brief asks
which conclusions require a concrete realization.

The acting check uses one Gaussian coordinate to distinguish variance
two from variance one. At a repeated eigenvalue the squared gap
vanishes independently of the eigenvectors. At outer radius 1/2 the
lower positive support endpoint equals 3/2. The common reference
removes every coordinate of the chosen block.

Neon low finds no blocking discrepancy. Two observations concern scope.

- The derivative proof allows a quadratic remainder constant L in
  place of L/2. Both constants vanish after division by the increment
  and passage to zero. The final estimate uses the ramp mass bound.
- The block size stays fixed. Zero padding can extend a linear map.
  A new product splitting still needs a measure-preserving equivalence.
  Padding alone supplies no such law.

The estimate bounds the integral of a measurable majorant that
dominates the count almost everywhere. It does not assert measurability
of an eigenvector selection. The operator identification, multiplicity
conversion and transfer to sphere inputs remain separate obligations.

Muse, DeepSeek Flash, HY4 Flash and Nemotron Super VL reach free
limits. Savant loses its transport at the deadline. Tidepool reports
unavailability. These attempts supply no mathematical verdict.

## Complementary coordinates

The follow-up T3 brief on 896ced175 tests independence, the zero-low
row, coordinate counts, signs, variance, the empty selection and the
linear response estimate. The acting check distinguishes the two
real coordinates per nonzero low label from two complex draws. The
negative imaginary sign comes from reading the conjugate. At k = 0
the pair is empty. The window theorem requires a positive block size.

Neon low identifies two application conditions. Both hold as limits
on the claim. Use pairOrder for k ≥ 1 with n = pairDim k − 1. At
k = 0 the selected set is empty. Define the symmetric linear maps
on transformed coordinates z. Prove the operator identities there.
Transfer the resulting expectation to raw g through array_law for
z i = row i (g i). The two Neon reports share a model family.

## Validation

Lean 4.35.0 checks 896ced175. The quick gate passes with
`sh ci/check.sh --quick`. From lean/, `lake build --wfail` builds
GramTrace, GramScore, GramWindowTest, GramBlockScore and GramResponse
under GororobaMath.CayleyDickson. Each passes a separate
`lake env leanchecker` invocation. The axiom audit reports only
propext, Classical.choice and Quot.sound for primitive_deriv,
score_second, window_test, pair_response, window_balance, mean_window,
High.amplitude_law, High.pair_law, response_integrable and
gaussian_mean_window in GramLimit. Full local library replay is
not run. Rocq sources stay unchanged.
