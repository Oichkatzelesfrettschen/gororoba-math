# Radial charge and stress

The T3 review covers the Lean module and its root import at `5cf1223b9`.
The acting check uses a constant displacement at zero screening to test
the strict sign. Neon high, Go Muse, Go Savant, Zen DeepSeek and Zen Flint
read the same public text. Vibe lacks a keyring and Sonnet reaches its
quota. The Go and Zen reports supply independent fallback reads.
The readers assess the proof and its hypotheses. The reviews do not
qualify numerical solvers.

## Characteristic and spatial signs

Set y to optical distance, t to time and s to ±1. Along y = y₀ + st,
the parameter in `mixedWard` is t. The matter model assumes
(∂t + s∂y)jₛ = s k Fᵧₜ for both bias and perturbed transport, with k
constant. Muse flags the sign error that reading t as y introduces.
Savant notes that reversing just the variation's direction changes the
identity. The derivative uses the same ray for both. At stationarity
the spatial derivative equals k Fᵧₜ for either direction.
Commit `cbe3543b9` proves this cancellation in `staticDirection`.

## Energy reference

The charge sector assigns each chirality jₛ²/(4k) relative to zero
bias at fixed geometry. DeepSeek and Savant distinguish the change from
a biased state, which can be negative, from the nonnegative square.
The linear coefficient is jₛ hₛ/(2k). A second copy of jₛ in place of
hₛ gives twice the energy by homogeneity. The model assumes a vectorlike
massless multiplet in monopole zero modes. Neon flags neutral flavor
currents. The added `flavorRemainder` exhibits the energy lost by
aggregating two flavors unless their current per susceptibility agrees.
Neither vacuum subtraction nor a four-dimensional field projection
follows from the algebra.

## Two ends

The static closure assumes D′ = charge density and Fᵧₜ = DN²/(4πr²).
The two-ended exterior has r ≥ 1 even at y = 0. DeepSeek and Savant's
origin singularity therefore belongs to a different domain. The proposed
half-line example D = r² gives D D′ = 2r³, which diverges at infinity.
Flint and Neon identify the importance of the boundary conditions.
With V = 1 the function exp(−y) fails the left limit. Muse's exp(−|y|)
has a derivative jump that represents an extra source. The theorem
assumes a regular full line and both limits. It does not exclude externally
driven fields, time-dependent excitations or a magnetic flux.

## Validation

Lean 4.35.0 on Linux checks the clean proof revision `cbe3543b9`.
Run `lake build --wfail GororobaMath.Relativity.MixedRadial` and
`lake env leanchecker GororobaMath.Relativity.MixedRadial` in `lean/`.
Each of five theorem reports lists propext, Classical.choice and Quot.sound.
The root gate uses `uv run --no-project --with ruff==0.14.11 sh ci/check.sh --quick`.
The full library audit runs separately on main.
