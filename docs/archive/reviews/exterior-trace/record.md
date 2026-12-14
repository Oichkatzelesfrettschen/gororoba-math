# Exterior trace and curvature calibration

The T3 review covers the proof at `5ab1e4be7` and its root import.
The acting check finds rank four for the profiles and five with the target.
Neon high, Go Savant and Go Muse independently restrict the conclusion
to constant coefficients. The free Vibe client fails at keyring startup
and supplies no verdict. The Sonnet high fallback reaches its quota.
The completed Muse read supplies the independent fallback.

## Input convention

Use unit throat radius, proper radial distance s, areal radius r ≥ 1,
shape B = 2/3 + 1/(3r), f = (dr/ds)² = 1 − B/r and N = 3r/(3r+1).
Primes in the following inputs denote r derivatives.

- A = −(f N″ + f′ N′/2)/N and X = −f N′/(Nr).
- C = −f′/(2r) and D = (1−f)/r².
- R = 2(A + 2X + 2C + D). The scalar Laplacian gives
  f R″ + [f′/2 + f(2/r + N′/N)] R′.

Muse flags the missing link to the input polynomials. Commit `d16d2db75`
adds the four sectionals multiplied by r⁴(3r+1) and the Laplacian scaled
by its square. Lean reduces the contractions to the polynomial and
transfers the contradiction. Differentiation remains an external input.
Savant flags overloaded names. In the matching polynomial b weights
the Laplacian and m weights a possible quantum trace proportional to
r⁻⁴. Classical Maxwell stress has zero trace. Matching the r⁶ and r⁵
coefficients would require both 9m = 12 and 6m = 4.

## Physical limits

The independent a and b in `identify` multiply R² and Ricci squared.
The inputs are stipulated local densities. Neon's unit Euler counterexample
adds (0,8) to the two values and biases the inverse by (1,−2).
The theorem assumes the two-term basis. An independent response
measurement must fix the physical coefficients.

All readers distinguish the zero-trace trial lapse 2 − x² from 3/(4 − x²),
where 1/r = 1 − x². Both endpoints represent infinity. The identity
uses both endpoint values and supplied derivatives. One endpoint leaves
a free homogeneous mode proportional to x√(4−x²) after renormalization.
The trial lapse has asymptotic mass −1 while the shape gives 1/3.
The proof establishes neither uniqueness nor a quantum state.

## Checks

The clean proof commit `d16d2db75` passes Lean 4.35.0 on Linux.
Run in `lean/` with `lake build --wfail GororobaMath.Relativity.ExteriorTrace`
and `lake env leanchecker GororobaMath.Relativity.ExteriorTrace`.
All five theorem axiom reports list propext, Classical.choice and Quot.sound.
The root check `uv run --no-project --with ruff==0.14.11 sh ci/check.sh --quick`
passes. The full workspace build and audit remain outside the local quick run.
