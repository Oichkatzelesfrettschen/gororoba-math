# Gauge response and lapse curvature

The T3 review covers the root import and GaugeTransit at 1c77465d5.
The fixed brief supplies the module for static review, asks for signs,
nonvacuity, counterexamples and missing assumptions in the field inversion,
trial and strain inequalities, and asks whether additive stress at a smooth
minimum satisfies the pressure floor. The acceptance commands in lean are
`lake build --wfail GororobaMath.Relativity.GaugeTransit` and
`lake env leanchecker GororobaMath.Relativity.GaugeTransit`. Both pass on
Lean 4.35.0. The 14 axiom reports use only propext, Classical.choice and
Quot.sound. The repository quick check passes.

## Reconciliation

The acting read identifies the bipartite sign rule, proper distance,
positive smooth lapse, unit reference volume and static response as
external premises. Neon medium, Muse free and Savant free check the same
brief. Neon high also returns comments, with a branch tracking change in
its wrapper check. The medium replay passes the tree check. Vibe GLM
exits on an unavailable keyring. Muse supplies the independent extra read.
The Neon reads share a model family.

- Neon and Savant flag simultaneous nonzero bulk and seam entries in
  twist. The identity applies to one matrix entry at a time. In the
  electric basis a bulk hop or diagonal energy preserves the seam bit,
  while a seam hop or Wilson reversal changes it. Their supports are
  disjoint. Equal signs admit bulk = 1 with zero seam and pin. Opposite
  signs admit seam = 1 with zero bulk and pin. Applying the identity
  directly to three nonzero total energies would fail.
- Muse distinguishes a sign similarity from a trial state. The seam
  transformation flips the pin. A separate alternating occupation phase
  flips every inter-partition hop and preserves electric and pin terms.
  Compare both states in the original Hamiltonian. Ground minimality then
  gives K <= 0. Same-partition hopping or a coupling changed by the phase
  invalidates that application. The theorems assume the trial comparison.
- The readers confirm the source signs. Signed scalar and Maxwell terms
  deliberately admit negative values. Physical kinetic positivity needs
  a separate test. The extra pressures add independently. The floor is
  positive only for F > 1 + eps. The density and the first speed sign
  need not enter the weaker necessary inequalities.
- The proper-distance and speed identities require geometric input.
  Use R' = sqrt(B) J' in a regular chart with B positive. At a smooth
  minimum R' vanishes. The curvature identifications and metric field
  equations enter outside the algebra.
- The support fit uses the Cataldo throat q = P/4, distinct from the
  ultrastatic target. Divide energies at both strains by the same
  reference volume. Include boundary work in the support balance.
  P = 6, K = -1, E = 5, U = -6, t = 2, plus = -3/2, minus = -3 and
  S = 1/2 saturate the bound. The readers agree that one path leaves
  all other modes and dynamical stability open.
