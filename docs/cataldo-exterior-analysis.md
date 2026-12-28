# Exterior columns, outgoing data and the running width

The [Wigner calculation](../lean/GororobaMath/Analysis/CataldoWigner.lean)
supplies the indicial gap and the conditional coefficient identity.
The remaining Lean modules separate the analytic estimates from their application
to the rational radial equation. The namespace is
`GororobaMath.Cataldo`. The physical kernel and overlap application in
`CataldoHalfPlane` and `CataldoMatching` use its `Physical` subnamespace.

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

## Complex flux and coefficient transfer

[Flux](../lean/GororobaMath/Analysis/CataldoFlux.lean) takes the radial
solution u and its derivative p at x = y/κ + h. For nonzero κ and w(y),
write U(y) = u(x) and f = U/w. Then

    F = w p(x)/κ − v U
    f′ = F/w²
    F′ = w² (1 + aκ/(y+hκ) + V/κ² − W) f.

The proof of `scaled_flux` differentiates U and p(x) in y. Each
derivative contributes 1/κ. The two mixed terms cancel in F′.
Pointwise derivative data p(x) = u′(x) and v(y) = w′(y) suffice for
the first identity with F defined using v. The second uses p′(x)
and v′(y) = Ww(y). Identifying those derivatives as second derivatives
requires the first-order equations locally. The theorem `flux_derivative`
assumes those equations throughout a neighborhood. It proves the derivative
of w²f′ itself by local equality. Apply it along the ray only where w
is nonzero, y+hκ ≠ 0 and the static potential is regular. Lean uses
total division even at a pole.

For w′ = (−1−b/y)w, `coulomb_curvature` gives the derivative of that
right side at y ≠ 0. Taking b = aκ/2 yields W = 1 + aκ/y + (b+b²)/y²
when the first-order identity holds locally. This b denotes the carrier
parameter, distinct from the inverse-cube coefficient in `wigner_log`.

The theorem `running_width` uses W(k) = k^(2μ(k)) as the running power.
Here W has a different role from the curvature above. Assume
ν(k) = μ(k) − k²g(k²)/6 eventually, where g is continuous at zero and
g(0) = γ. This g denotes the exponent correction, distinct from the
Whittaker ratio. Cancelling the nonzero k² recovers the phase limit.
With the recurrence and boundary hypotheses, the relative coefficient is

    [c/(2m(m²−1)) + 2ab/(m(4m²−1)) − 3b²/(2m(m²−1)(4m²−1))]/3.

The theorem `rotation_slope` assumes a real factor L with amplitude
components L cos θ and L sin θ, both sine and cosine nonzero, and
r = aπ tan θ/(2√3). Then r Re A/Im A = aπ/(2√3). The physical
identification uses θ = πμ_* and the Whittaker derivative in the ledger.

The application sets m = μ_* and identifies a, b and c from the
potential. The recurrence, the continuous correction and the physical
zero estimates enter as inputs.

## Application obligations

The [exterior ledger](plans/cataldo-exterior.tsv) orders the proof dependencies.
Each row names one mathematical obligation. A theorem locator expands from
`Potential.translated_bidisk` to `CataldoPotential.lean` and the declaration
`GororobaMath.Cataldo.translated_bidisk`. A dash in the theorem field marks
an obligation without a linked proof. A dash in the dependency field marks
a starting theorem or task. The edges describe the application plan.
A theorem can carry hypotheses even when it starts a path. The quick gate
checks the graph and the reviewed binding of each row to its source
statement. The build resolves each linked name in the compiled namespace.
Lean checks the theorem statements. The mathematical correspondence between
a statement and its application requires review.

[Potential](../lean/GororobaMath/Analysis/CataldoPotential.lean) clears the
powers of t in the quotient at x = 1/t + h. The three squared denominator
factors have the form 1 + d t for d = h, h + 1 and h + 4/3. For fixed C
and h, choose ρ positive with |ρ d| < 1 for each d. Each reciprocal has a
geometric series in the sum norm. Convolution and finite sums therefore
represent the full tail. Its static constant is (C² − 8C + 384)/64.
The second scaling evaluates this same tail at radius ρε and drives the
coefficient norm to zero. For fixed real C in [3.27, 105/32], `translated_columns`
retains both analytic maps in the coefficient input, local recovery near
the origin and their equations at the same scaled input. The [translation proof](../lean/GororobaMath/Analysis/CataldoTranslation.lean)
chooses one neighborhood before the radius for the physical shift h = b/(2B)
at B ≠ 0. It proves joint analyticity of the rational input at (C,0,0).
[Parameters](../lean/GororobaMath/Analysis/CataldoParameters.lean)
constructs the three pole factors by operator inversion in the sum norm.
A backward shift removes one power of t, then powers of y on the remaining
axis. The constant mode of its resolvent evaluates a series near zero.
[Gap](../lean/GororobaMath/Analysis/CataldoGap.lean) transports the fixed
gap s to s + 2δ. The change in the squared indicial root is sδ + δ².
Adding that constant to U and subtracting δ from the exponent correction
preserves the total exponent. The transported multipliers and both signed
columns vary analytically near each center. The gap varies independently
of C until the radial equation imposes the indicial identity.

[Radial](../lean/GororobaMath/Analysis/CataldoRadial.lean) differentiates
evaluation along (t exp(−z), y exp z). The product stays fixed. Acting on
evaluation keeps the unbounded weight j − i off the sum space. The two
first derivatives recover the second order equation wherever the coordinate
relations, denominators and local logarithm derivative hold.
[Period](../lean/GororobaMath/Analysis/CataldoPeriod.lean) uses a full
imaginary period inside the domain of both solutions. A nonzero constant
determinant forces the exponential of 2πi times the sum of corrections
to equal one. The sum is an integer of modulus below one, hence zero.

[Forcing](../lean/GororobaMath/Analysis/CataldoForcing.lean) extracts
coefficients by dropping one axis degree three times and comparing the
continuous remainders. Write h = b/(2B), V = c − 3bh/2, s = 2μ.
The physical input has U₀₀ = U₁₀ = 0, U₂₀ = ρ²V, U₀₂ = ρ² and
U₂₂ = −4hρ⁴/3. The condition s + D₀₀ ≠ 0 selects D₀₀ = 0 from the
constant equation. On the small branch it holds by continuity at zero.
For ρ ≠ 0 put p = H₂₀/ρ² and q = H₀₂/ρ². The weights −2 and 2 give

    4(1 − μ)p = V,    4(1 + μ)q = 1.

Parity kills the odd y modes. The vanishing linear terms leave exactly
U₂₀ H₀₂ and U₀₂ H₂₀ in the mixed convolution. The diagonal correction D
depends only on the product. Evaluating at a fixed small nonzero y gives
a one-variable expansion valid for every sufficiently small pair. For
κ = (ρt)(ρy) the correction equals κ²R(κ), with R continuous at zero and

    μ · 2R(0) = −4h/3 + p + Vq,    R(0) = D₂₂/ρ⁴.

For real C in the neutral bracket and the positive indicial root μ > 2,
`real_resonance` eliminates p and q and identifies 2R(0) with the real
coefficient in `wigner_log`. The conditional width limit uses −2R(0)/3.
The theorem
`small_resonance` selects the normalized pair for every sufficiently
small nonzero complex scale, including small positive real scales.
After fixing that scale, take r sufficiently large, then κ sufficiently
small for that r. The determinant at the centered chart is nonzero and
the two corrections are ±κ²R(κ). The radial determinant multiplies the
logarithmic one by exp(z)/r. A change of logarithm normalization can
rescale the columns. The fixed-radius calculation uses the principal logarithm.
Varying physical parameters require separate control. Reality of the leading
coefficient alone gives no reality statement for the full function.

[Reflection](../lean/GororobaMath/Analysis/CataldoSymmetry.lean) multiplies
mode (i,j) by (−1)^j. Averaging the input with its reflection preserves the
even potential. The character respects convolution. Local recovery then
fixes both column corrections and both exponent corrections under reflection.
The proof constructs an even representation and needs no uniqueness theorem
for expansions from pointwise values.

Near t = 0 the translated static coefficients are b − 2Bh and c − 3bh + 3Bh².
The physical shift leaves c − 3bh/2 as the quadratic coefficient of the
static tail. The remainder equals t³ times a function continuous at zero.
The [residual proof](../lean/GororobaMath/Analysis/CataldoResidual.lean)
uses t = κ/y. Multiplying the residual by y² leaves a function continuous
at (κ,t) = (0,0) with value B. Since |t| ≤ |κ|/a on y ≥ a > 0, one
frequency neighborhood gives the bound (|B| + 1)/y² on the entire ray
for fixed C and h.

The [kernel proof](../lean/GororobaMath/Analysis/CataldoKernel.lean)
sets u = s − v. With s = a/t and y = a/x, the cutoff u ≤ s − y becomes
a t ≤ x(a − t u). This form stays finite at t = 0. On its support,
a log(a/(a − t u)) ≤ a t u/(a − t u) ≤ u. The exponential therefore
has norm at most exp(−u) when Re c ≤ a. The moving cutoff has at most
one exceptional integration point away from the corner. Dominated
convergence gives the two continuity properties of the solver.

For x > 0 the limiting exponential exp(−2u) integrates to 1/2.
The Jacobian cancels the inverse square and leaves the endpoint
residualCore(C,h,κ,0)/(2a). The row at x = 0 vanishes identically.
At κ = 0 and B ≠ 0 the two limits differ, so joint continuity at the
corner would exclude the physical kernel.

The inverse map t ↦ a/t sends (0,a/y] onto [y,∞). Its absolute
derivative a/t² accounts for the reversed orientation. `outgoing_ray`
proves integrability of the tail and a continuous solution of the
integral equation with limit one at infinity. The same operator T
provides the triangular bound, the integral action and the analytic
resolvent evaluated at one. The amplitude evaluates that resolvent at
a/y. The derivative step uses the real ray.

The [real-ray proof](../lean/GororobaMath/Analysis/CataldoRay.lean)
writes W for the squared carrier, J for a primitive of 1/W and
H = W S g. The integral at y has density (J(s) − J(y)) H(s).
Subtract the row at a nearby b < y on their common tail. The difference
is (J(b) − J(y)) H(s). Since J′(y) ≠ 0, some such b gives a nonzero
coefficient. This proves integrability of H on the tail. Adding back
J(y) H(s) gives integrability of J H as well.

The two derivatives of the lower limits now cancel in the product
rule. What remains is W(y) g′(y) = −∫_y^∞ H(s) ds, hence
(W g′)′ = H. The construction starts at a/2 to give two-sided real
derivatives at a. On any compact subinterval the pair (g,W g′)
solves a linear system with bounded coefficients. If both entries
vanish, uniqueness forces g to stay zero, contradicting its limit one.
This proves nonvanishing of the data pair. The integrable flux tail
tends to zero. The amplitude stays nonzero for sufficiently large y.
Individual entries at a fixed radius can
require separate estimates. The real derivative proof leaves analytic
dependence on the complex frequency to the operator argument. The
complex radial flux identity enters at matching for nonzero κ. The
real-ray proof also covers κ = 0.

## Analyticity in frequency

[Schwarz](../lean/GororobaMath/Analysis/CataldoSchwarz.lean) tests
an operator by applying it to a unit vector and evaluating at a point.
Those tests recover the operator norm. On a disk of radius r where a
scalar test has modulus at most M, subtracting its center value gives
a bound of 2M. Schwarz's lemma bounds the extended difference quotient
by 2M/r. Apply the same estimate to that quotient. Its deviation from
the center derivative is at most 4M times the distance divided by r².
Two nearby quotients therefore approach each other uniformly over the
tests. Completeness gives a derivative in operator norm.

The first estimate also bounds the difference quotient of an integrand
by twice its integrable majorant divided by r. Dominated convergence
then passes a scalar derivative through the integral. The exceptional
set must work for every parameter in the disk at once.

[Frequency](../lean/GororobaMath/Analysis/CataldoFrequency.lean)
applies that argument first to the lag with majorant exp(−u), then to
the row on (0,x]. The lag cutoff is independent of frequency. The row
estimate uses the positive integration coordinates, so it tolerates the
corner discontinuity. The operator supplied by the real-ray theorem
acts by these integrals. Composing its analytic inverse solution map
with the operator gives the normalized amplitude in the uniform norm.

For a > 0 the cutoff a/2 gives the evaluation coordinate (a/2)/a = 1/2.
On y ≥ a and |c| ≤ 1 the squared carrier has modulus at most
exp(−y) exp(|log a|). The residual is bounded by (|B| + 1)/a² and the
amplitude is locally bounded in the uniform norm. The integrated flux
is therefore analytic. Dividing its negative by the nonzero carrier
square gives the real radial derivative at each fixed y ≥ a as an analytic function of
complex frequency. The witness in `outgoing_frequency` retains the
Volterra bound, flux equation, nonvanishing pair and normalization
at infinity. The Coulomb witness in `whittaker_ray` supplies the
kernel action, invertibility and both data. The matched columns also
require their diagonal normalization.

## Whittaker connection

Fix μ with 4.90 ≤ 2 Re μ ≤ 4.91 and set d = 2μ, t = 2κ/3,
A = 1/2 + μ + t and B = A − d. The singleton numerator and denominator
in Mathlib's regularized hypergeometric series give the
[regularized confluent series](https://dlmf.nist.gov/13.2.E3).
Multiplication by Γ(1 ± d) restores its constant term to one.
The [nonintegral Tricomi formula](https://dlmf.nist.gov/13.2.E42)
defines U here in regularized form. Gamma reflection gives the two
weights from π/sin(π(1+d)). The lower term has a minus sign because
sin(π(1+d)) = −sin(πd).

The [Whittaker definition](https://dlmf.nist.gov/13.14.E3) at z = 2y
gives W with first index −t. The carrier convention multiplies W by
2^t. Removing y^(1/2−μ) leaves two continuous unit columns with
multipliers L and H y^d. Their coefficients satisfy

    L = 2^t 2^(1/2−μ) Γ(d)/Γ(A)
    H = 2^t 2^(1/2+μ) Γ(−d)/Γ(B).

Taking y down to zero recovers L since Re d > 0. After subtracting
the entire lower column, evaluation at any sufficiently small positive
y recovers H. This argument fixes the coefficients uniquely even when
the lower column has several Taylor terms larger than y^d.

For ‖κ‖ < 0.03 both coefficients are nonzero. In H/L the common
factor 2^t cancels and the radius change retains 2^d. Gamma duplication
at μ and −μ gives g(0) = 2^(−d) Γ(−μ)/Γ(μ). Digamma reflection
at 1/2−μ gives g′(0) = g(0) (2π/3) tan(πμ) at fixed μ.

The series definition supplies the pure Coulomb connection. The linked
statement includes the full series and the positive real scaling law.
Uniqueness uses a right neighborhood of zero. The public expansion
`whittaker_connection` applies at every fixed y > 0.

## Coulomb equation and first variation

For the regularized series F with coefficients cₙ and parameters A, b,
the Euler operator zD multiplies cₙ by n. The recurrence

    (n + b)(n + 1)cₙ₊₁ = (n + A)cₙ

therefore gives (zD + b)DF = (zD + A)F. At b = −n the reciprocal
gamma factor kills cₙ. The recurrence remains valid without division
at that index. The entire series and both derivative series converge
at each argument. Substitution of z = 2y and multiplication by
exp(−y) Γ(1 + 2μ) give the unit column f with

    y f″ + (1 + 2μ) f′ = (y + 4κ/3) f.

Restoring y^(1/2+μ) gives the potential
1 + 4κ/(3y) + (μ² − 1/4)/y². Reversing μ preserves it. The real
positive axis connection then gives the equation for the combined W.

The equation alone permits a zero solution. At integer 2μ the sine
denominator in the nonintegral formula vanishes, and Lean assigns zero
to division by zero. A pole of Γ(1 + 2ν) also destroys the unit
normalization for the signed column ν. The characterization therefore
requires μ ≠ 0 and both Γ(1 ± 2μ) nonzero.

Write f₊ and f₋ for the signed columns and [u,f] = u f′ − u′ f.
Their Wronskian [f₋,f₊] is constant by the common equation. The powers
multiply to y and cancel the derivative denominator. At zero the two
unit factors tend to one and the scaled slopes tend to 1/2 ± μ.
The Wronskian therefore equals 2μ. For each ν = ±μ put r = 1/2 + ν
and t = 2κ/3. Gamma recurrence and the connection coefficients give

    [outgoingSeries, fν] = 2 Dν
    Dν = 2^(t−r) Γ(2r) / Γ(r+t).

These two equalities determine the Cauchy data uniquely at any positive
radius. They provide a test of the absolute scale even though a common
multiple preserves the differential equation and coefficient ratio.

For fixed C with B = indicialBase C nonzero and the physical shift h,
write t = κ/y. Subtracting the Coulomb residual from the rational one
leaves κ²(P(t)/y² + Q(t)/y⁴), where P(t) = −4h/(3(1+ht)) and
Q(0) = inverseQuartic C − 3h inverseCube C/2. Both functions are
continuous at zero. For each a > 0 one neighborhood of κ = 0 bounds
them simultaneously for every y ≥ a.

In the compact coordinate the density ratio D equals the Coulomb core
divided by the rational core. Both cores equal B at κ = 0. Scalar
analyticity and a uniform bound give analyticity in the continuous
function norm. The defect estimate gives D(0) = 1 and D′(0) = 0.
For the physical operator T, composing T with multiplication by D
gives the Coulomb operator S. The two operators share their value and
derivative at zero. Analytic inversion transfers both identities to
the amplitudes (1 − T)⁻¹1 and (1 − S)⁻¹1.

The integrated flux controls the radial derivative separately. The
row input can differ from its output, so the physical row acts on
D times the Coulomb amplitude. The difference from the physical input
is κ times an analytic function that vanishes at zero. Applying the
flux integral to that function gives the same first variation of the
radial derivative at each fixed y ≥ a. Both compact solutions tend to
one on the ray. The Coulomb amplitude v satisfies (W v′)′ =
W flatCore v/y² with W the squared carrier. Under μ² = B + 1/4,
`flat_residual` identifies flatCore/y² with the Coulomb potential
minus the carrier curvature, including the t² term.

## Absolute scale on the positive ray

Put r = 1/2 + ν, t = 2κ/3, A = r + t and c = r − t. For Re A > 0 and
Re c > 0, the regularized Kummer function F satisfies

    Γ(A) Γ(c) F(A,A+c,R) = ∫₀¹ exp(Rx) x^(A−1) (1−x)^(c−1) dx.

The exponential series converges under the integral by the absolute
beta bound. The limit below assumes Re A > 1. Multiplication by
exp(−R) R^c and the substitution
s = R(1−x) give exp(−s) s^(c−1) (1−s/R)^(A−1) on 0 < s ≤ R.
Its norm is bounded by exp(−s) s^(Re c−1). The integral tends to Γ(c).
The derivative shifts A to A+1, keeps c fixed and multiplies by A.
Thus both scaled limits equal 1/Γ(A).

Write H(y) = exp(−y) y^(−t) and f for the signed unit column with
its radial power restored. At R = 2y the two limits H f and H f′
equal D = 2^(−c) Γ(2r)/Γ(A). The derivative of exp(−y) contributes
−D and the chain rule contributes 2D. The power contributes a term
that tends to zero. For ν = −μ three upward shifts give Re A > 1
throughout 4.90 ≤ 2 Re μ ≤ 4.91 and ‖κ‖ < 0.03. Indeed, both real
parts at the shifted exponent exceed 3.5 − 2.455 − 0.02 = 1.025.
At each descent
the operator d/dy + r/y + t/r maps the next column to (2r+1) f.
The same factor relates the limits through (1+t/r) D(r+1) =
(2r+1) D(r). Lean checks each denominator on this strip.

The normalized amplitude v tends to one. Its flux equation makes
u = H v a solution of the same radial equation as f, so
W = u f′ − u′ f is constant. For large y the quotient H f / v
tends to D. Its derivative is

    (W − 2(1+t/y) H f v) / v².

This derivative tends to W − 2D. A convergent function whose derivative
has a finite limit has derivative limit zero, by the mean value bound
on unit intervals. Thus W = 2D for each sign. This argument uses
neither division by D nor an assumed limit for v′. The two Wronskians
determine both data. The theorem `whittaker_ray` identifies the
Coulomb resolvent for each fixed a > 0 near κ = 0 on y ≥ a. The
frequency neighborhood can depend on a, C and μ. The disk ‖κ‖ < 0.03
controls the signed growth estimates. It supplies no lower bound for
the resolvent neighborhood. Fix the matching radius before taking κ
to zero. The radial derivative has the explicit form

    v′ = outgoingSeries′ / H + (1 + t/y) v.

For the physical comparison, apply `ray_identification` to the
Coulomb amplitude supplied by `outgoing_comparison`. This keeps both
operators and the common value and first frequency derivative of each
radial datum at zero. The comparison leaves the quadratic variation open.

The identity B(8−C) = B(C) follows by expanding the quadratic
indicial coefficient. The Coulomb equation alone therefore cannot
select a physical bracket. The strip allows complex μ. Reality of the
physical path and the signs at the upper zero require separate proofs.

## Signed column recurrence

In scaled coordinates (t,y), the potential has only vertical degrees
zero and two. The quadratic coefficient is
ρ²(1 + 4ρt/(3(1+hρt))). Its first horizontal coefficient is 4ρ³/3.
The translated static term starts at horizontal degree two. The
diagonal correction D vanishes at degrees zero and one by normalization,
the nonzero gap and parity. Set Aₙ = H(0,n) + δₙ₀ and Bₙ = H(1,n)
for the column correction H and signed gap s. Then `forcing_jet` gives
A₀ = 1, A₁ = B₀ = B₁ = 0 and

    (n+2)(n+2+s) Aₙ₊₂ = ρ² Aₙ
    (n+1)(n+1+s) Bₙ₊₂ = ρ² Bₙ + (4/3) ρ³ Aₙ.

The different denominators come from the mode index j−i. At fixed
positive radius a the coordinates are (κ/(aρ), a/ρ). Write cₙ for the
Taylor coefficients of the Coulomb unit in a. Its radial equation gives

    (n+1)(n+1+s)cₙ₊₁ = cₙ₋₁ + (4/3)κ cₙ,    c₋₁ = 0, c₀ = 1.

Consequently Aₙ = ρⁿcₙ(0) and Bₙ₊₁ = ρⁿ⁺²cₙ′(0). The extra vertical
power cancels the inverse radius in the horizontal coordinate. With
|k+s| ≥ 1/20 for every integer k and |κ| ≤ 1, induction bounds |cₙ|
by 60ⁿ. The geometric majorant permits differentiation in κ for
60|a| < 1. The bidisk evaluation also requires a sufficiently small
radius at fixed nonzero ρ.

`column_unit_jet` sums the two rows and shows that D contributes zero
value and first variation. `signed_column_jet` restores the power
a^(1/2 + s/2 + D) on the principal slit plane. For the column
difference F, Schwarz estimates in frequency bound F(κ,z)/κ by a
constant times |κ| uniformly on a disk about a. The radial derivative
estimate on that disk preserves the bound. Thus both data differences
have zero value and zero first frequency derivative. `column_comparison`
uses the same sufficiently small positive a for both signs by intersecting
the two neighborhoods. The signed column and its radial derivative
are analytic in frequency at zero. Both signed and Coulomb columns
are complex differentiable in radius near that frequency. Restriction
to the real ray preserves the derivative by `HasDerivAt.comp_ofReal`.

The comparison assumes two solutions of the column equations, reflection
of each diagonal correction and the two nonzero gaps at the constant
mode. It applies for fixed parameters and nonzero scale. It supplies
neither an explicit radius nor a uniform radius over the bracket. The
physical application still needs the indicial identity, the actual
solution witnesses and their independence. The opposite-exponent
result enters the vector comparison.

## The ratio at fixed positive radius

[Connection](../lean/GororobaMath/Analysis/CataldoConnection.lean)
takes the two column agreements at a fixed radius a > 0, the nonzero
indicial base, the indicial identity and the strip 4.90 ≤ 2 Re μ ≤ 4.91.
Write L and U for the lower and upper signed value and derivative
pairs. With carrier
w and resolved amplitude u, the outgoing pair at a is

    V = (w u, w (u′ − drag u)).

Define M(X) = det(V,X). The upper to lower coefficient ratio is
g = −M(L)/M(U). The minus sign reverses the numerator orientation.
The carrier occurs in both entries and cancels from the quotient.

The two Coulomb minors follow directly from `ray_wronskian` on the
Coulomb member of `outgoing_comparison`. The Gamma recurrence gives

    M(U) =  2μ whittakerCoeff(−μ,κ)
    M(L) = −2μ whittakerCoeff( μ,κ)

for the Coulomb data. The proof matches the physical and Coulomb minors
through first order at zero. Both Coulomb coefficients are
nonzero there. Continuity therefore permits division on a neighborhood
of zero, which can depend on the radius. The physical ratio is analytic
there after shrinking the neighborhood. Its value and derivative are

    g(0) = 2^(−2μ) Γ(−μ)/Γ(μ)
    g′(0) = g(0) (2π/3) tan(πμ).

The theorem supplies one physical operator family T. Its row action,
invertibility of 1 − T and both nonzero minors hold for frequencies
sufficiently close to zero. The comparison identifies the value and
first derivative at zero. Higher orders can differ. The physical kernel constructs
the unscaled ray at sufficiently large radius.

The signed basis determinant equals 2μ at zero under the two Gamma
nonvanishing hypotheses. Wherever it and M(U) remain nonzero, the
outgoing pair is M(U)/det(L,U) times L + g U. Both pairs are nonzero.
The signed basis uses a fixed scaled radius a. In physical distance
the same point moves as a/κ for positive κ.

Independently, `inner_vectors` takes the determinant from
`small_resonance` at each sufficiently large fixed real radius.
For complex frequencies close enough to zero the centered lower
column plus any multiple of the upper column has nonzero data.
This conclusion includes zeros of either individual component.
Identifying the transported coefficient still requires the scale
change and the common logarithm.

## Nonzero data on a common frequency disk

[Vectors](../lean/GororobaMath/Analysis/CataldoVectors.lean) uses
`small_resonance` once. Both gaps stay nonzero by continuity at zero
scale. The same four column series enter the outer minors and the
inner determinant. For sufficiently small nonzero scale, fix a small
positive outer radius a, then a sufficiently large inner radius r.
The disk radius δ can depend on all three choices. On |κ| < δ,
`shared_vectors` gives nonzero scaled pairs, both signed corrections
±κ²R(κ), and nonzero centered data for every coefficient. Its ratio
uses the same operator as the scaled ray and retains the Whittaker
value and derivative at zero.

For the unscaled carrier c = exp(−κr − (2κ/3) log r), let W = c².
The product rule gives (cv)′ = c(v′ − (κ + 2κ/(3r))v).
The flux p = Wv′ satisfies p′ = W V v with the residual V evaluated
at inverse radius. The three static denominators stay regular past
a cutoff independent of κ. If the restored data vanish, c ≠ 0 gives
v = v′ = 0 and hence p = 0. Uniqueness for (v, p) on each compact
interval contradicts v → 1. This proof permits zeros of either
component and applies to every normalized solution on the half ray.

At every sufficiently large fixed radius, `Physical.outgoing`
constructs normalized data analytic in κ on Re κ > 0. On a neighborhood
with Re κ > d > 0 the delay kernel has exponential majorant exp(−d u).
The kernel sets the row at inverse radius zero to zero. Continuity of
the lag integral excludes the corner where both coordinates vanish.
The integral ignores the single endpoint of the integration interval.
The flux tends to zero by the integrable tail formula. This estimate
uses a positive d and supplies no uniform control at the imaginary axis.

For positive κ, the scaled coordinate y = κx changes the carrier by
the constant exp((2κ/3) log κ). The derivative gains another factor κ.
The residual gains κ². Both normalized solutions have vanishing flux,
so the conserved determinant of their value and flux pairs vanishes.
If their values differ at one point, a linear combination normalized
to one at infinity has zero data there, contradicting uniqueness.
This argument avoids division by either solution. `Physical.unscaled_ray`
identifies values and derivatives on x ≥ a/κ for sufficiently small
positive κ under the row action and invertibility hypotheses.
`Physical.moving_match` supplies these hypotheses from `shared_vectors`
and matches both restored data at a/κ. The common multiplier includes
the carrier conversion. The radial derivative also gains κ.
`Physical.transport_match` preserves a zero determinant on a closed
interval given two solutions for one potential.

## Matching at fixed radius

[Matching](../lean/GororobaMath/Analysis/CataldoMatching.lean) proves
`Physical.fixed_radius_matching` for 3.27 ≤ C ≤ 105/32, μ > 2,
and μ² = 6 + (C − 4)²/64. The real indicial base equals
((C − 4)² + 368)/64, so it stays positive. At C = 105/32 the square
of 2μ equals 393745/16384. It lies between 4.90² and 4.91².
The distance to the nearest integer is at least 0.09 throughout
the interval. A complex displacement of size at most 0.04 therefore
leaves a denominator of modulus at least 0.05.

Choose a sufficiently
small nonzero scale ρ, then small positive a and sufficiently large
physical radius r. The frequency disk can depend on all three.

For real 0 < κ < a/r, the segment r ≤ x ≤ a/κ satisfies
1/x ≤ 1/r and κx ≤ a. These bounds keep both coordinates
(1/(ρx), κx/ρ) in one chart. The carrier c has logarithmic derivative
−b where b = κ + 2κ/(3x). The restored slope equals
(c²v′)/c − bcv. Differentiation cancels the v′ terms and adds
b² − b′ to the residual. The result equals the signed columns’
radial potential. Their Wronskian with the outgoing solution therefore
transports the zero at a/κ to r. The derivative in x gains κ relative
to the derivative in the scaled argument.

At fixed r the two products are analytic on Re κ > 0, |κ| < δ.
The identity theorem uses an interior point of the positive interval.
The singular point κ = 0 plays no role as an accumulation point.
For ν = μ + D(1/(ρr), κr/ρ), the opposite correction gives the ratio
(κr)^(2ν) g(κ). The principal logarithm splits because r is positive.
The same function R satisfies D = κ²R(κ) and E = −D throughout
the disk. Its value at zero comes from the shared recurrence.
The exponent therefore depends on κ even at fixed radius.
The centered ratio `ratioAt` includes r^(2ν). Moving that factor into
the radial basis leaves the coefficient κ^(2ν) g(κ). The derivative
of D along the fixed-product orbit vanishes, so the same conversion
holds for the slopes.
`CenterMatch` and the outgoing nonvanishing statement exclude zero
vectors even when a single component vanishes.

[Dereziński and Richard, equations 2.18–2.19](https://arxiv.org/abs/1712.04068v2)
give the Wronskian convention for the Coulomb comparison.
[Gao, Appendix A](https://arxiv.org/abs/1307.4161v1) treats a running
characteristic exponent for an inverse fourth-power potential.
The Lean proof uses the rational potential and its own bidisk recurrence.
[Dereziński, Faupin, Nguyen and Richard, (2.1) and Appendix A](https://arxiv.org/abs/2001.10598v2)
use the same determinant order and exhibit a dependent pair at exceptional parameters.
The present proof checks the signed determinant locally before dividing.

## Boundary data and transfer

`Physical.boundary_matching` retains the multiplier
N = exp(whittakerShift(κ) log κ) times the positive signed minor divided
by the signed Wronskian. The quotient is analytic at zero. The logarithm
uses the slit plane away from zero. On the real segment, uniqueness for
the two-component ODE with terminal data at a/κ transports the value and
slope separately. The identity theorem then continues both equalities.
At κ = i k/√3 with k > 0 and |κ| < δ the two products tend to N L U,
where L is the matched value and U its physical derivative. N stays
nonzero. This argument avoids an exponential majorant at zero real part.
It gives limits from the open half disk. It imposes no normalization
condition on a solution evaluated directly on the axis.

[Transfer](../lean/GororobaMath/Analysis/CataldoTransfer.lean) separates
the following inputs to the upper-zero calculation.

- The neutral rotation gives A = P g(0) 3^(−m) exp(iπm).
  Euler reflection gives g(0) 3^(−m) sin(πm) =
  −2^(−2m) 3^(−m) π / (Γ(m) Γ(1+m)) for 2 < m < 5/2.
- The determinant of the two static solutions stays constant. At the
  throat subtract c times the minus column from the plus column before
  rescaling. For X = x^(1/4) the derivative coefficients give
  5SP/4 − (−SP/4) = 3SP/2. At infinity use Z = x^(m−1/2).
  The difference of the powers is 2m. `throat_identity` requires the
  eight value and derivative limits in these charts.
- For κ = k u(k), u(k) → i/√3, the bounded log u(k) disappears after
  division by log k. If 2R → γ, then 2κ²R log κ divided by k² log k
  tends to −γ/3. The off-axis error in the full amplitude needs a rate.
- The vertical mean value theorem bounds the imaginary secant error
  from a derivative bound on the whole vertical segment. The product
  error budget is B + M C + D L for off-axis error B, connection error C,
  amplitude error D and the two factor bounds M and L.
- `normalized_width` gives the positive leading coefficient and the
  linear coefficient 2π/(3√3) under the stated zero, phase, endpoint,
  slope and remainder hypotheses. Its logarithmic limit is −γ/3.

The width calculation still needs reality of the coefficients,
the neutral endpoint limits, a family of upper zeros, its derivative
bounds and the off-axis remainder estimates. The fixed-stiffness disk
alone does not supply this family. The open rows track each use.

## Varying stiffness at fixed translation

The inverse for the exterior columns uses a fixed gap s = 2μ at
the reference stiffness C. Write B(c) = (c² − 8c + 384)/64.
For a nearby stiffness c the input includes the constant
u₀ = B(c) − B(C). The normalized amplitude has H₀ = 0.
The constant projection of the exponent equation gives
sD₀ + D₀² = u₀. Completing the square gives

    (μ + D₀)² = μ² + B(c) − B(C) = 6 + (c − 4)²/64.

At c = C, continuity from small input keeps s + D₀ nonzero.
Thus D₀ = 0 there and the signed root passes through μ.
The three stiffness slices at 0 and ±1 reconstruct the entire
quadratic dependence at fixed translation. Only the input at
the center has to shrink to zero for the local analytic inverse.
The theorem applies separately to either sign of μ. Identifying
the resulting data with the physical translated columns and
descending from frequency to energy remain separate steps.

## Local throat coordinates

Set x = r − 1 and z = 3κ². The constant term of x²V is 5/16.
Removing the square root of x in logarithmic radius adds 1/4.
The resulting 9/16 gives exponents ±3/4 before restoring that
square root. The singular and regular powers are −1/4 and 5/4.

The remainder consists of the rational static term less 5/16 and
z(x²/3 + 4x/9). It lies in the span of 1, C, C² and z. The four
slices at (0,0), (1,0), (−1,0) and (0,1) have weights
1 − C² − z, (C² + C)/2, (C² − C)/2 and z. The polynomial identity
in `throat_family` holds throughout the parameter space. Shrinking
x = εt/2 makes the input norm small at each chosen center.

The signed gaps ±3/2 stay at least 1/2 from every integer.
On the bidisk axis (t,0) the diagonal correction vanishes.
Reversing logarithmic radius changes the first derivative's sign
and preserves the second derivative. Each mode is x^a F(x) on the
principal slit plane, with F analytic and F(0) = 1. Scaling its
derivative leaves aF + xF′. The exponents sum to one, so the
Wronskian loses its branch powers. Its limit in singular, regular
order is 5/4 − (−1/4) = 3/2. The common radial equation makes
the Wronskian constant on a small positive interval.
The two columns and their derivatives are analytic on a common right
half-disk. The identity theorem extends the determinant value 3/2
to every point of that half-disk. Both `throat_coordinates` and
`throat_transport` retain the identity for the very columns used in
the projection. The exterior determinant still requires separate data.

At a sufficiently small fixed slit radius, `throat_coordinates`
gives analytic coefficients for any supplied analytic value and
slope. Joint analyticity supplies a product neighborhood. For each
parameter the radial equation holds on a short positive interval.
Both sides are analytic on the same right half-disk because all
poles have nonpositive real part. The identity theorem extends the
equation to that disk. The smaller of the two radii works for both
modes and all nearby parameters.

The algebraic lemma `throat_neutral` takes the exterior determinant
2m and the coefficient pairs (S,0) and (R,P) as hypotheses. Bilinearity
cancels R and gives 3SP/2 = 2m. Applying the lemma requires a proof
that the regular coefficient of the first exterior column vanishes.

## Transport between positive radii

[Segment](../lean/GororobaMath/Analysis/CataldoSegment.lean) takes
analytic initial data at a positive radius a. Set d = b − a and
x(t) = a + dt for 0 ≤ t ≤ 1. The interval stays positive for a
positive destination b. The rescaled potential is d²V(x(t)).
The initial slope becomes dv. The kernel at t integrates the
rescaled potential times the solution against t − s for s ≤ t.
Extending the lag by zero above the diagonal preserves continuity.

The operator factors through multiplication by the potential
followed by a fixed integration operator. The factorial estimate
for Volterra iterates gives invertibility for every bounded
potential. Analytic inversion gives dependence on both parameters
in the uniform norm. Two primitives recover the derivatives,
including at the endpoints. Dividing the terminal slope by d
restores the physical derivative even for inward transport.

## Energy coordinates and the two physical columns

[Energy](../lean/GororobaMath/Analysis/CataldoEnergy.lean) evaluates both
signed exterior columns at one fixed throat coordinate a. The translated
radius r = a − physicalShift(C) changes with stiffness. Fixing r instead
would change the initial point of the transport. At fixed stiffness,
dr/da = 1, so the radial derivative gives the physical slope.

The auxiliary analytic formulas extend to ρ = 0 by field division,
which reduces the energy evaluation to the constant coefficient.
The physical construction takes ρ > 0 before choosing a.
Write t = 1/(ρr), y = κr/ρ and z = 3κ². Reflection gives
uᵢⱼ = (−1)ʲuᵢⱼ. Every odd coefficient vanishes. The linear map
sending the monomial (i,j) to (i,⌊j/2⌋) has norm at most one on the
absolutely summable coefficients. On even input its series at
(t,z(r/ρ)²/3) equals the original series at (t,y). The map would
combine adjacent coefficients on arbitrary input. Reflection is
essential. This argument covers the factor H and exponent correction D
and avoids differentiating a square root at zero energy.

For either signed central index m₀, set J(c) = 6 + (c − 4)²/64 and
m(c) = m₀ exp(log(J(c)/J(C))/2). The logarithm starts at one in its
argument. The two branches stay opposite near the center because their
squares agree and their difference stays nonzero. At a large fixed a,
the unscaled candidate is

    F = exp((1/2 + m + D) log r) (1 + H).

Here H and D denote the energy evaluations. The joint derivative in
direction (0,0,1) supplies the slope without differentiating along a
moving matching point. For positive real r and nonzero κ in the
evaluation neighborhood, `energy_overlap` separates the original mode
as exp((1/2 + m + D) log κ) times F. The slope and branch identification
uses the same witnesses as `boundary_matching` through `SelectedColumn`.

`analytic_amplitudes` takes both signs at one positive scale, one a
and one smaller b. Write the minus and plus coordinates as (S,Q)
and (R,P). On [b,a] the two terms containing the common potential
cancel in the derivative of YW − VZ, where V and W are the slopes
of Y and Z. The determinant at b therefore gives

    (3/2)(SP − QR) = Y(a) W(a) − V(a) Z(a).

The factor 3/2 belongs to the throat basis. The right side belongs
to the exterior columns. At neutrality the singular mode f must
satisfy f(b)V(b) − f′(b)Y(b) = 0. This minor equals 3Q/2 even
when a component vanishes. Once the independent exterior determinant
equals 2μ, the neutral identity gives 3SP/2 = 2μ and excludes S = 0
and P = 0. `CataldoStatic` evaluates the exterior determinant and proves the
contact implication under the neutral solution hypothesis.

### Static normalization and threshold contact

`small_resonance` retains the selected analytic germs through
`shared_vectors`, `moving_window` and `boundary_matching`. The constant
equation is D₀₀(s + D₀₀) = 0. The small branch excludes s + D₀₀ = 0.
This step fixes which solution decays. At zero frequency one unit
of logarithmic translation carries (t,0) to (t/e,0). The opposite
exponents cancel. The logarithmic Wronskian is constant on this step,
so continuity and iteration give its value at the origin, −s in
plus, minus order. Reversing the columns gives 2μ. The two factors
of the radial square root cancel the inverse radius in the slope.

`energy_center` differentiates the orbit with log x − log r at r.
The exponent has zero derivative on that orbit. Thus the same
multiplier acts on the value and slope. `outgoing_identification`
transfers the nonzero centered pair and its vanishing minor with
the outgoing data to the energy combination. The multiplier of the
plus column is κ^(2(μ+D)) g. The complex power uses the principal
logarithm. The nonzero outgoing pair comes from `boundary_matching`,
which takes the scale in a punctured neighborhood. At scale zero,
Lean division sets the inverse coordinate to zero. The determinant
identity extends to that auxiliary case. The physical tail and
contact theorems explicitly require a nonzero scale.
`physical_projection` specializes the projected determinant to those
germs at zero energy.

`static_tail` uses the orbit through (1/ρ,0) and the real translation
x = r + physicalShift(C). Both minus data tend to zero. A neutral
solution in `NeutralSolution` agrees with the normalized singular
throat mode near zero and has decaying value and slope. Its Wronskian
with the minus solution tends to zero and stays constant on each
overlap interval. `threshold_contact` carries this zero through any
valid inward transport. `neutral_projection` gives Q = 0 and
3SP/2 = 2μ. The compact construction below supplies the neutral
solution for the selected throat mode at an interior stiffness.

[Dereziński and Faupin](https://arxiv.org/abs/2111.04109v2),
Propositions 1.7 and 1.8, distinguish nonzero frequency from the
zero-energy problem for perturbed Bessel operators. Here the
energy-dependent Coulomb term has a 1/r tail at nonzero energy.
The short-range assumption on the perturbation in Proposition 1.7
does not cover that term. The series argument concerns a local
energy representation at finite radius.

Run `python3 -I ci/check_cataldo.py` from the root to list the next
obligations. After reviewing a change to an obligation, its prerequisites
or a theorem statement, run the same command with `--render` into a
temporary file. Inspect its diff before replacing the ledger. The last
column hashes the first four fields and the normalized declaration
header. The graph lists application prerequisites. Lean checks the
names emitted by `--lean` in the full gate. Review checks the meaning
of each statement and the definitions it uses.

## Replay

Run from `lean/` with the pinned toolchain.

```sh
set -eu
for name in Wigner Exterior Bidisk Potential Symmetry Translation Parameters Gap Radial Period Forcing \
    Residual Volterra Kernel Ray Schwarz Frequency Whittaker Coulomb Comparison Growth Infinity Column Connection Vectors Width Flux \
    Unscaled HalfPlane Matching Segment Energy Static Transfer
do
    module=GororobaMath.Analysis.Cataldo$name
    lake build --wfail "$module"
    lake env lean --run ../ci/replay_modules.lean "$module"
done
```

### Compact threshold certificate

Set u = x/(1+x) and y(x) = (1+x)v(u). Differentiation gives
y′ = v + v′/(1+x). The two terms in v′ cancel in y″, leaving
v″/(1+x)³. The change preserves the oriented Wronskian. At the
right endpoint t = 1−u reverses the derivative.

For either local coordinate t, remove the indicial term s(s−1)
from t² times the potential. The remaining positive coefficients
pⱼ come from the two simple and double pole pairs. The throat uses
s = −1/4 and the tail uses s = 1/2 + √(6+(C−4)²/64). The recurrence
n(n−1+2s)aₙ = ∑ⱼ₌₁ⁿ pⱼ aₙ₋ⱼ starts at a₀ = 1. The linear bound
32(j+1) has weighted sum 512 at radius 3/4. For n ≥ 24 even the
smaller denominator n(n−3/2) exceeds 512. A bound K for the first
24 weighted coefficients therefore controls the full series.

At t = 1/2 write V and D for the sum and its first index moment.
The discarded terms starting at m contribute at most 3K(2/3)ᵐ
and (6+3m)K(2/3)ᵐ respectively. After removing a positive factor
the minor is −Vₗ(sᵣVᵣ+Dᵣ)−(sₗVₗ+Dₗ)Vᵣ. The exact rational replay
in `ci/cataldo_compact.py` uses m = 120 and rounds outward to a
192-bit fractional grid. The lower and upper signs enclose a crossing.
The sign change gives a zero of `compactMismatch`. Uniqueness of
the stiffness remains open.

`threshold_from_jets` consumes both finite tests, compact solutions
with the required endpoint behavior and their midpoint data. The
Python replay supplies separate arithmetic evidence. Lean checks both
signs and constructs the normalized neutral solution in the open
bracket. The [application ledger](plans/cataldo-exterior.tsv) tracks
the identification with the physical columns.

### Running midpoint sums

For each pole ratio z in {1,r}, let G and H store the geometric
sum and its weighted counterpart. With the current coefficient aₙ,
the next pair is z(aₙ+G), z(2aₙ+G+H). Both updates use the old G.
The factor 2 comes from the weight j+1 at the first positive index
j = 1. Combining the two pairs with the pole coefficients A, B, D, E
gives the next numerator. The divisor (n+1)(n+2s) starts negative
at the throat. Taking reciprocals reverses the interval endpoints
on either side of zero.

The initial state already contains a₀. For 120 terms the last state
has index 119. The replay checks overlap with direct convolution for
the first 24 coefficients of each column, then carries the same four
sums through the last term. The update count grows linearly with the
prefix length. Both calculations share the same pole parameters.

`prefix_walk_exact` identifies the two accumulated sums.
`endpoint_test_of_streamed` transfers the finite sign criterion to
`EndpointTest`. The kernel evaluates both rows in `compact_tests`.
An interval of radius 2⁻⁵⁶ covers each omitted sum and moment. On
the 192-bit grid this adds 2¹³⁶ units at each end.

### Normalized endpoint solutions

The coefficient bound at radius 3/4 dominates both differentiated
series on smaller disks. The recurrence cancels the Cauchy product
in the differential equation. At the far end the regular sum tends
to one and the first moment tends to zero. The indicial exponent
exceeds two, so both lifted data decay. A vanishing midpoint pair
would force the entire tail to vanish by Gronwall’s inequality,
contradicting the regular limit.

At the throat, substituting u = x/(1+x) into (1+x)u⁻¹ᐟ⁴ leaves
x⁻¹ᐟ⁴ times (1+x)⁵ᐟ⁴. The latter multiplies the regular series to
give an analytic factor with value one. Its complex derivative
restricts to the real derivative on the positive ray. The midpoint
minor then matches the two columns up to a scalar. The theorem
`neutral_solution_exists` supplies a decaying solution and its slope.

The singular power alone leaves a possible admixture of the regular
solution. Analyticity of the factor removes that ambiguity. Write
the two normalized factors as F and G. The differential equation
makes the full Wronskian W constant on a short positive interval.
The derivatives of the common power cancel, leaving

    A = F G′ − F′ G,    A(x)² = x W².

Continuity gives A(0) = 0. The right derivative at zero now gives
0 = W². The quotient is constant where the denominator stays
nonzero. Both factors tend to one, fixing the quotient at one.
Thus the same stiffness works for every normalized analytic singular
germ satisfying the equation. The theorem `neutral_basis` selects
such a germ with its regular partner of Wronskian 3/2.

### Neutral projection

For each sufficiently small nonzero scale, the two selected energy
columns determine analytic pairs A = (S,Q) and B = (R,P). The first
component multiplies the singular throat mode and the second multiplies
its regular partner. The theorem `neutral_exterior_contact` retains
the transported data at both radii in `ProjectedCoefficients`.
The neutral exterior column lies on the singular line, so Q(C,0) = 0.
At the center the determinant identity reduces to 3SP/2 = 2μ with
2 < μ < 5/2. This gives two nonvanishing complex coefficients. The
sign of the real slope ratio needs additional information.

The vertical secant uses the real part of the energy derivative.
Along the segment z + iy the chain rule gives Im(i Q_z) = Re(Q_z).
Analyticity bounds the derivative variation by a constant times the
distance to (C,0). Thus the error after dividing by the positive height
Y is O(k²) throughout any fixed quadratic window, even when Y is much
smaller than k². The subtraction disappears when Im Q(c,z) = 0. Real coordinates
alone do not imply this condition.

At fixed stiffness, `moving_window_jet` ties R to the signed series
and gives a quadratic Taylor remainder for the connection ratio.
The phase limit −γ/3 requires κ/k → i/√3. The radius and remainder
constant may depend on the selected scale and stiffness. The upper-zero
family still needs that tangent, the real base identity, the quadratic
window and uniform control as the stiffness varies.

### Real base data

Coefficientwise conjugation of a bidisk family is conjugate-linear,
fixes every monomial and commutes with the Cauchy product. At a real
gap every column multiplier has a real symbol. The conjugated triple
then solves the column equations at the conjugated input, and local
recovery near zero identifies it with the branch value there
(`star_branch`). The translated tail has real coefficients, so at real
stiffness, translation and both scales the averaged family
(u + ū)/2 represents the same tail. Averaging after the reflection
keeps the input even. `translated_reality` gives a real even input with
real corrections of both signs for every small real second scale.
This family is defined at fixed stiffness and is not the selected
analytic germ of `moving_window`. The punctured scale filter of
`moving_window` already contains small positive real scales, so the
complex scale is no obstruction. The obstruction is the interface.
`ProjectedCoefficients` keeps the throat normalization and one
Wronskian at b, but drops the throat equation; 0 < b < a stays
available from the filters of b and a. Without the equation, the jets of f + λg at b satisfy the same conditions and
change Q to Q − λS. `neutral_exterior_contact` also drops the analytic
germ data of `selected_germ`. The proposed route has three steps,
each a hypothesis until proved. First, a real
physical series has real coefficients by uniqueness, and with
u(0,0) = H(0,0) = D(0,0) = 0 the column equations fix every coefficient
by induction on total degree, so the selected columns are real. Second,
the normalized throat modes are real for real (c,z). The singular mode
follows the A(x)² = xW² argument of `compact_mode_eq_throat`, and the
regular mode has a Wronskian with its conjugate that vanishes at the
throat. Third, real transport on [b,a] and the Wronskian 3/2 give Q, S
and P real. The rows real-selection and real-data track these steps.
The zero family also needs uniform constants as the stiffness moves
(row uniform-jet). The sign of its height follows from positivity.
