# Review record: Cataldo omega=3 wormhole formalization (PR #172)

Three local reviewers audited `lean/GororobaMath/Relativity/CataldoWormhole.lean`
and `lean/GororobaMath.lean` at fixed head `1b8a2f8ff` under the burgundy-team
brief: `codex` (`gpt-daybreak-blue-latest`, `high` effort), `opencode`
(`opencode-go/glm-5.3`), and `agy` (`gemini-4-neon-xhigh`).

## Brief summary

Claims under review:

1. `Relativity.CataldoWormhole` formalizes Cataldo's traversable `omega = 3`
   wormhole equations (`arXiv:2611.20168v1`) over Mathlib using only the
   standard axioms `[propext, Classical.choice, Quot.sound]`.
2. `traversable_w3_trace_pos` proves strict positivity of the exterior
   stress-energy trace `kappa (-rho + p_r + 2 p_t) > 0`, ruling out an
   everywhere-traceless sole source on the regular `omega = 3` exterior.
3. `coordNullEnergyIntegral_two_sides_w3` proves via Mathlib Lebesgue
   integration over `Set.Ioi r0` that the two-sided coordinate-volume
   null-energy integral equals `-(4/3) (c^4 / G) r0`, labeled strictly as
   coordinate-volume rather than proper-volume exotic mass.
4. The module's scope comment and `lean/GororobaMath.lean` import conform to
   `ci/check.sh`.

## Findings and dispositions

1. **Unproved derivative links and missing `phiW3` (Blocking — all three
   reviewers).** Upheld. `shapeDerivW3`, `phiDerivW3`, `phiDeriv2W3`, and
   the radial-pressure derivative in `bianchi_w3` were independent rational
   definitions without `HasDerivAt` proofs. Fixed by defining `phiW3`, proving
   `shapeW3_hasDerivAt`, `phiW3_hasDerivAt`, `phiDerivW3_hasDerivAt`, and
   `kappaPrW3_hasDerivAt`, and restating `einstein_tt_w3`, `einstein_rr_w3`,
   `einstein_thth_w3`, and `bianchi_w3` directly in terms of Mathlib's `deriv`.
2. **Implicit GR convention and equation attribution (Reachable — all three
   reviewers).** Upheld. Added an explicit `Convention:` paragraph in the
   module docstring fixing the Morris-Thorne line element in `(-, +, +, +)`
   signature, orthonormal `T^mu_nu = diag(-rho, p_r, p_t, p_t)`, and
   `einsteinKappa c G := 8 * pi * G / c^4`. Separated Cataldo eqs. 65-70
   (one-sided `-(2/3)`) from the two-mouth factor of `2` (Visser, Kar, and
   Dadhich `arXiv:gr-qc/0301003`) giving `-(4/3)`, and added full citation to
   Ford and Roman (*Phys. Rev. D* 53, 5496, 1996, `arXiv:gr-qc/9510071v1`).
3. **Inlined integrand, unused binding, and sign corollary (Reachable —
   `codex`, `opencode`, `agy`).** Upheld. Restated the coordinate-volume
   integrals in terms of `kappaRhoW3`, `kappaPrW3`, and `einsteinKappa c G`,
   removed the unused `hr_pos` binding in `hbound`, tightened `shapeW3_throat`
   (`0 < r0`) and `radialPressure_independent_of_omega` (`omega != 0`,
   `kappa != 0`, `r != 0`), and added `shapeW3_lt_self`, `shapeDerivW3_throat`,
   and `coordNullEnergyIntegral_two_sides_w3_neg` (`0 < G`).
4. **Arithmetic-only wording of `nearOrigin_pt_over_rho_at_three` and
   `freeFall_kinematics_w3` (Reachable — `codex`, `agy`).** Upheld. Clarified
   `nearOrigin_pt_over_rho_at_three` as the algebraic evaluation of Cataldo's
   eq. 26 coefficient at `omega = 3`, defined `lorentzBetaSq` and
   `boostedDensityRatio`, and coupled `freeFall_kinematics_w3` directly to
   `Real.exp (-phiW3 r0 r0) = 4 / 3`.
5. **General-`omega` exterior trace non-vanishing and exact `pi / sqrt(3)`
   proper-volume integral (Elucidation — all three reviewers).** Adopted.
   Added `kappaRhoOmega`, `kappaPrOmega`, `kappaPtOmega`, `kappaPtOmega_three`,
   `traversable_omega_trace`, and `traversable_omega_trace_not_everywhere_zero`
   proving no traversable regular Cataldo branch (`0 < omega \/ omega < -1`) is
   everywhere traceless on `r >= r0 > 0`. Added
   `properNullEnergyIntegral_one_side_w3`,
   `properNullEnergyIntegral_two_sides_w3`, and
   `proper_to_coord_nullEnergy_ratio_w3` proving via Mathlib Lebesgue
   integration and the exact antiderivative `-arcsin((r + r0) / (2 r))` that
   the proper-volume integral equals `-(4 pi / (3 sqrt 3)) (c^4 / G) r0` and
   its ratio to the coordinate-volume integral is `pi / sqrt 3`.
6. **External arXiv PDF verification in sandbox (Boundary — `codex`).**
   Recorded as boundary: equation numbers were verified against the filed
   reading copy of `arXiv:2611.20168v1` in the parent workspace.

## Post-fix verification

- `lake build --wfail GororobaMath.Relativity.CataldoWormhole`: green, 0 warnings.
- `lake env leanchecker GororobaMath.Relativity.CataldoWormhole`: exit 0.
- `sh ci/check.sh --build`: green (full library build, axiom audit, replay).
