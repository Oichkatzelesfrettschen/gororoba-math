# Exterior columns, outgoing data and the running width

The [Wigner calculation](../lean/GororobaMath/Analysis/CataldoWigner.lean)
supplies the indicial gap and the conditional coefficient identity.
Four Lean modules separate the analytic estimates from their application
to the rational radial equation. All declarations use the namespace
`GororobaMath.Cataldo`.

## From the coefficient norm to a pair of columns

[Exterior](../lean/GororobaMath/Analysis/CataldoExterior.lean) treats the
potential U as an unknown alongside the column correction H and the
exponent correction D. Move the linear forcing to the target (U, AU, JU).
Every remaining correction is bilinear or cubic, so the derivative at
zero is the identity. The analytic inverse in `exterior_columns` gives
both the equations and local recovery of the input.

[Bidisk](../lean/GororobaMath/Analysis/CataldoBidisk.lean) takes the
sum norm on complex coefficient families. For weight n = j − i and
real center r with 4.90 ≤ |r| ≤ 4.91, `strip_gap` gives |n+r| ≥ 0.09.
For each fixed complex s within 0.04 of r, `complex_gap` gives
|n+s| ≥ 0.05. Thus the reciprocal has norm at most 20. Off the diagonal A divides by n(n+s)
and B divides by n+s. Both vanish on the diagonal. J keeps only the
diagonal and **includes** division by s. For U near zero in the sum norm,
`bidisk_columns` gives

    H = A(U + UH) − 2D BH − (sD + D²) AH
    D = J(U + UH − D²).

Local uniqueness holds among triples (U,H,D) in a neighborhood of
(0,0,0) solving the augmented equation. Monomial weights add under
multiplication. A diagonal factor has weight zero, so
`diagonal_commutes` moves any bounded weight multiplier through multiplication
by that factor. Consequently `column_normalization` gives JH = 0 and
s JD = D for the nonlinear solution.

The convolution product evaluates multiplicatively on the closed unit
bidisk by `bidisk_evaluation`. The smallness neighborhood concerns the
sum norm of U. A pointwise bound alone does not supply this hypothesis.
The input to `scaled_mode` already contains the powers of an initial
radius ρ > 0 that place the series on the unit bidisk. For |ε| ≤ 1,
`scaled_mode` removes the constant and multiplies coefficient (i,j)
by ε^(i+j). Under the same restriction `scaled_bound` bounds the new
norm by |ε| times the initial norm. For fixed input, `scaled_small`
places the tail in every neighborhood of zero as ε tends to zero.
The physical radius after both scalings is ρε for positive ε.

## From infinity to a finite interval

[Volterra](../lean/GororobaMath/Analysis/CataldoVolterra.lean) sets
x = a/y and t = a/s, where a is the positive matching radius in the
scaled variable. For 0 < y ≤ s and Re c ≤ y, `carrier_integral` bounds
the norm of the integral from y to s of exp(−2(s−v) + c log(s/v))
by one. Re c ≤ a suffices for all y ≥ a. In `solve_carrier`, the
residual bound B/s² times
the Jacobian a/t² equals B/a. The triangular operator therefore gains
a factorial at each iteration, even when B/a exceeds one.
Each row must extend continuously to all real t, including t = 0.
The bound alone does not ensure this limit. Each column must be
continuous in x for 0 < t ≤ 1.
The corner (0,0) can have different directional limits. Both
`solve_kernel` and `solve_carrier` return `KernelSolution`. One witness T
determines the integral operator, its bound and the unique solution.
For fixed forcing g (one in `solve_carrier`), the map S ↦ (1 − S)⁻¹g
is analytic at T in the operator norm. Dependence of T on frequency
requires a separate proof.

## From a boundary zero to the logarithm

[Width](../lean/GororobaMath/Analysis/CataldoWidth.lean) proves
`continue_matching` for four functions analytic on a neighborhood of
a preconnected set U. Their cross product vanishes at points accumulating
at z₀ ∈ U in the punctured neighborhood. At a point z in the closure
of U, both products must be continuous at z within U. The conclusion
is equality of the products at z. Identifying lines requires nonzero
data vectors.

In `boundary_width`, A is a constant complex amplitude. The energy slope q,
rotation r, limit γ and error bound B are real constants. Both q and
Im A are nonzero. Y, W, ν, μ and d are real functions of k, while Q, T
and e are complex functions. The theorem allows any eventually nonzero
W satisfying the following equations as k approaches zero from above.
The physical application takes W(k) = k^(2μ(k)). Eventually Q + T = 0 and

    Im Q = Y(q + k²d)
    T = W((1 + i r k) A exp(p) + k²e)
    p = 2(ν − μ) log(k/√3).

The theorem assumes bounded d/q and Im e/Im A. It places no bound on
Re e. The application must incorporate any additional phase correction
into the expansion while preserving these bounds. The imaginary part
of the zero gives the leading factor −Im A/q and
the relative linear coefficient r Re A/Im A. If 2(ν−μ)/(−k²/3) tends
to γ, the relative residual after removing the constant and linear terms,
divided by k² log k, tends to −γ/3. Quadratic errors with bounded
coefficients vanish on that scale. The limit alone gives neither a rate
of convergence nor a bound at a finite frequency.

The separate `width_sign` proof requires μ > 0, the throat identity
3SP/2 = 2μ, a positive slope ratio Q/S and a negative factor F to
conclude −PF/Q > 0. Q here denotes the real slope.

## Application obligations

1. Prove absolute summability of the translated rational potential at
   the first radius ρ. Identify the constant removed by scaling. For
   each sign set r = ±2μ_* and s = 2ν₀ with the corresponding sign.
   Verify the real bracket and |s−r| ≤ 0.04. Prove parity in y, joint
   parameter analyticity and termwise radial differentiation. Extend
   the real differential identities to complex data. Derive opposite
   exponents from the Wronskian. Extract the (2,2) equation and verify
   `shift`, `tail`, `left`, `right` and `diag` in `wigner_log`.
2. Use c = −(4/3)κ in the carrier. The Coulomb coefficient 4/3 differs
   in meaning from the matching radius a. Prove a uniform residual bound
   and both continuity hypotheses. Justify the improper integral
   substitution and recover (w²f′)′ = w²Sf with derivatives in y. The
   change y = κ(x−h) gives uₓₓ = κ²uᵧᵧ. Establish operator analyticity
   in frequency and derivative data. Identify the normalized Whittaker
   ratio g and its first derivative. Verify the matching hypotheses on
   the right half disk. For the rotated ray away from zero, establish
   boundary continuity of the products or construct the continued line
   from the explicit matched data. Interior decay alone gives no uniform
   estimate as Re κ decreases to zero. Check nonvanishing of both vectors.
3. Identify the theorem's T with the entire outgoing term, including the
   throat factor P. At neutrality take q = Q_z and
   A = P g(0) 3^(−μ_*) exp(iπμ_*). Thus the sign theorem uses Q = q and
   F = g(0) 3^(−μ_*) sin(πμ_*), giving PF = Im A. Establish the slope,
   phase limit and choice of logarithm at the physical zero. Absorb
   quadratic variations of the amplitude, rotation and slope into e and
   d with the required normalized bounds.

## Replay

Run from `lean/` with the pinned toolchain.

```sh
set -eu
for name in Wigner Exterior Bidisk Volterra Width
do
    module=GororobaMath.Analysis.Cataldo$name
    lake build --wfail "$module"
    lake env leanchecker "$module"
done
```
