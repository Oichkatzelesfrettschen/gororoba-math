# Exterior columns, outgoing data and the running width

The [Wigner calculation](../lean/GororobaMath/Analysis/CataldoWigner.lean)
supplies the indicial gap and the algebraic exponent coefficient.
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
diagonal and **includes** division by s. Thus `bidisk_columns` gives

    H = A(U + UH) − 2D BH − (sD + D²) AH
    D = J(U + UH − D²).

The weight of a product adds. A diagonal factor has weight zero, so
`diagonal_commutes` moves any weight multiplier through multiplication
by that factor. Consequently `column_normalization` gives JH = 0 and
s JD = D for the nonlinear solution.

The convolution product evaluates multiplicatively on the closed unit
bidisk by `bidisk_evaluation`. The smallness neighborhood concerns the
sum norm of U. A pointwise bound alone does not supply this hypothesis.
For a summable family on an initial bidisk, `scaled_mode` removes the
constant and multiplies coefficient (i,j) by ε^(i+j). For |ε| ≤ 1,
`scaled_bound` bounds the resulting norm by |ε| times the initial norm.
Thus `scaled_small` places the scaled tail in every neighborhood of zero.

## From infinity to a finite interval

[Volterra](../lean/GororobaMath/Analysis/CataldoVolterra.lean) sets
x = a/y and t = a/s, where a is the positive matching radius in the
scaled variable. For 0 < y ≤ s and Re c ≤ y, `carrier_integral` bounds the integrated
ratio with decay exp(−2(s−v)) by one. Re c ≤ a suffices for all y ≥ a. In `solve_carrier`, the residual bound B/s² times
the Jacobian a/t² equals B/a. The triangular operator therefore gains
a factorial at each iteration, even when B/a exceeds one.
Each row must extend continuously to all real t, including t = 0.
The bound alone does not ensure this limit. Each column must be
continuous in x for 0 < t ≤ 1.
It permits a singular corner at (0,0). Both solvers return `KernelSolution`, which identifies the integral
operator, its bound, the unique solution and the analytic inverse
applied to the forcing. Analyticity concerns the operator norm.

## From a boundary zero to the logarithm

[Width](../lean/GororobaMath/Analysis/CataldoWidth.lean) continues a
vanishing cross product from accumulating matches to a boundary point.
Identifying two lines also requires nonzero data vectors.
For k approaching zero from above, set W = k^(2μ(k)) in `boundary_width`.
Write q for the real energy slope and A for the complex outgoing amplitude.
The theorem assumes real Y, W, ν, μ, d, r and q, with q and Im A
nonzero. Eventually W is nonzero, Q + T = 0 and

    Im Q = Y(q + k²d)
    T = W((1 + i r k) A exp(p) + k²e)
    p = 2(ν − μ) log(k/√3).

Here r is the real rotation coefficient. The ratios d/q and Im e/Im A
are bounded. Any complex phase correction outside p must fit this
expansion. The imaginary part of the zero gives the leading factor −Im A/q and
the relative linear coefficient r Re A/Im A. If 2(ν−μ)/(−k²/3) tends
to γ, the relative residual after removing the constant and linear terms,
divided by k² log k, tends to −γ/3. Quadratic errors with bounded
coefficients vanish on that scale. The limit alone gives neither a rate
of convergence nor a bound at a finite frequency.

The separate `width_sign` proof requires μ > 0, the throat identity
3SP/2 = 2μ, a positive slope ratio Q/S and a negative factor F to
conclude −PF/Q > 0. Q here denotes the real slope.

## Application obligations

1. Prove absolute summability on an initial bidisk for the translated
   rational potential. Identify the constant removed by scaling. Establish
   parity and the differentiated radial equation for the evaluated columns.
   Extend fixed complex s to joint analytic dependence on the physical parameter.
2. Prove the residual estimate and continuity hypotheses for the actual
   carrier kernel. Justify the improper integral substitution, recover
   the equation (w²f′)′ = w²Sf and control continuation off the scaled
   real ray. Establish operator analyticity in frequency, recover
   derivative data and identify the normalized Whittaker ratio and its
   first derivative. Verify continuation and nonvanishing for the two
   physical data vectors.
3. Derive the slope, phase limit and bounded amplitude errors at the
   physical zero, with the running power and the physical branch of the
   logarithm. These inputs distinguish the physical conclusion from
   the conditional transfer theorem.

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
