# Exterior analysis review

The T3 review tests the analytic statements against their intended use
in the radial equation. Neon high reads the public packet at 42a0a708e.
The in-session checks cover the revisions through 83e355e11.

## Findings and disposition

1. The initial kernel theorem hides the operator after proving uniqueness.
   `KernelSolution` now exposes a common witness for the integral formula,
   triangular estimate, analytic inverse applied to the data and solution
   equivalence. Frequency analyticity of the operator remains an input.
2. The width limit needs a real phase, nonzero imaginary amplitude and
   slope, and bounded normalized slope and imaginary amplitude errors. The theorem map gives
   the precise expansions. The real solution of the phase limit does not
   control a complex correction by itself.
3. Row continuity includes the endpoint at infinity. An inverse-square
   bound permits an oscillating scaled residual. The application must
   also establish the continuous extension of each row.
4. The inverse initially loses local recovery in the bidisk specialization.
   The theorem now retains that implication. Weight addition proves that
   diagonal factors commute with every bounded weight multiplier. The two
   projection equations follow for the constructed solution.
5. A bound of 12 on the real bracket fails on its complex neighborhood.
   For r = 4.91, s = 4.95 and n = −5 the reciprocal has norm 20.
   The revised multiplier accepts arbitrary bounded complex symbols.
   The gap theorem gives 20 throughout the closed perturbation disk.
6. The carrier integral requires Re c ≤ y. The matching radius a ≤ y
   makes Re c ≤ a sufficient. The decay exponent −2 applies on the
   scaled real ray. The continuation theorem assumes analytic data.
7. The theorem map identifies the missing improper substitution and
   differential equation and gives the hypotheses of the sign theorem.

## Independent checks and limits

The in-session review traces the Jacobian a/t² against the residual
B/(a/t)², the diagonal divisor 1/s, and the conversion from the energy
−k²/3. Kernel replay passes separately for the four modules and
CataldoWigner. The 28 public theorem reports in the four new modules
use only propext, Classical.choice and Quot.sound.

Lean rejects each isolated change to the theorem statements with
unchanged proofs. The controls replace 2D by D, erase the resonant
symbol, double the projected exponent, increase the complex gap to
0.06, shift n! to (n+1)!, reverse the decay sign and replace −γ/3
by −γ/2. These are proof sensitivity tests. The gap endpoint also
gives an explicit mathematical counterexample.

The radial application still needs the complex differential identities,
opposite exponents from the Wronskian, extraction of the (2,2) coefficient
from the solution, joint parameter analyticity and the physical matching
and error estimates in the [theorem map](../../../cataldo-exterior-analysis.md).

## Review of the revised estimates

The in-session review, Neon High, Muse Ember 1.1 Free and SubQ Savant
1.4 Free examine the public proofs at 2d9920265. The external readers
inspect text. The build, kernel replay, axiom audit and mutation tests
come from local runs. The packet supplies no independent numerical replay.

- Neon and Muse identify missing conditions on local recovery, the initial
  radius, the rescaling and continuation. The map now specifies the joint
  neighborhood, bounded multipliers, unit scale restriction, interior
  accumulation and continuity of the two products at the boundary.
- Neon clarifies that the second multiplier acts on H directly. The
  docstring now identifies the composition. The map separates fixed
  parameters from functions and the generic scale from the running power.
- Muse distinguishes the matching radius from the Coulomb coefficient,
  and the operator argument from frequency. The map gives the complete
  carrier integrand, the two solver names and the identifications needed
  for the gap, recurrence, Whittaker matching and sign.
- SubQ questions the scaling of the carrier equation. With y = κ(x−h),
  differentiation in x gives uₓₓ = κ²uᵧᵧ. Multiplying the original
  residual by w/κ² gives (w²f′)′ − w²Sf with primes in y. SymPy 1.14
  simplifies the difference to zero for arbitrary w and f. For the free
  equation the proposed u = exp(κy) gives (uₓₓ − κ²u)/u = κ²(κ²−1),
  whereas exp(y) gives zero. The proposed counterexample fails the
  original equation for positive κ other than one.
- SubQ also identifies the unrestricted real part of e. Only the
  normalized imaginary error and normalized slope error require bounds.
  The physical application remains conditional.

## Rational potential and application ledger

The T3 brief at 9c69fb12f asks the readers to compare the rational
quotient with the static equation, attack its scaling, gap and derivative
domains and challenge the [application ledger](../../../plans/cataldo-exterior.tsv)
with false links. The proof inputs use the public numerator of
`equation` in gororoba-quantum and the Wigner derivation.

- The in-session check recovers 5184 from the third pole and identifies
  a substituted theorem name that passes the original name check.
  Four altered copies of the initial module fail on the leading
  numerator, pole sign, scale and bracket.
- Neon Medium and Muse Ember Free identify the loss of local uniqueness
  in the existential column witness. Revision 69a55b6cf retains the
  analytic maps, their values at zero, recovery and equations at the
  scaled input. The two neighborhoods intersect at a fixed parameter.
  A uniform complex parameter neighborhood remains a separate obligation.
- Neon identifies the missing reverse derivative transformation and
  the distinction between zero derivative and constancy. The revision
  proves the reverse under the local logarithm derivative, the indicial
  identity and Wronskian constancy on connected open domains. The
  continued product identity has its own ledger row.
- Both readers distinguish conditional theorems from the application.
  The graph records application prerequisites. For example, the operator
  theorem assumes continuity. The kernel and substitution rows require
  the physical instance. The same separation applies to local flux
  equations, coefficient extraction and the normalized zero estimates.
- The readers reproduce weak source checks. The revision binds each
  obligation, prerequisite list and declaration header by digest,
  checks distinct links and emits qualified names for Lean. Nine
  negative graph and binding tests accompany a positive control.
  A reviewed digest detects subsequent drift. It cannot establish
  that the original mathematical interpretation is sound.

The warning-strict build and single-module kernel replay pass for the
revised potential. Fourteen axiom reports use only propext, Classical.choice
and Quot.sound. Lean resolves all 21 ledger names in the imported modules.
Five mutations of the revision fail, including a sign change in the
inverse transformation. SubQ Savant Free times out on the original
packet and its retry. Both attempts supply no verdict.

## Reflection, translation and the exterior residual

The T3 brief at 9c3e9ca34 asks reviewers to test the sign action on
convolution, local recovery, both branches, the shift factors, pole
exclusion, uniformity and the six new links in the application graph.
The boundary cases are zero frequency and the start of the exterior ray.

The in-session check traces the input average through the two evaluations
at y and −y. It constructs an even representation. The reflected triple
tends to zero, so local recovery applies to the reflected solution.
The common input radius precedes the choice of parameter in the regular
neighborhood. Pointwise analyticity of the input leaves the analytic
column response to prove. The pole exclusion uses nonzero κ. The bound
at zero uses the continuous extension.

The warning-strict build and separate kernel replays cover Potential,
Symmetry, Translation and Residual. All 16 new public theorem reports use
the standard axioms. Lean rejects four mutations. They shift the parity
exponent by one, drop the mirrored sign, replace the quartic divisor two
by four and change the residual denominator from a square to a cube.
The ledger checker resolves 27 source references among 46 obligations.

Neon Medium and Muse Ember Free catch the difference between an even
input inside the proof and the data available from its type. The revised
theorem exports the input symmetry and zero constant mode. Kernel replay
and the axiom audit pass again. The stale parity binding fails before
regeneration. Neon also identifies a stale module count. The replay
loop now supplies the module list. Muse checks the shift and the regular
center restriction. The graph specifies locality at zero. The frequency
guard stays in place. A separate Lean check gives residual B/a² at
frequency zero and y = a, including the value six for C = 0 and a = 1.

SubQ Savant Free reaches the 400-second limit without a verdict.

## Compactified ray

The T3 review at 2afc0bba2 covers the lag bound, the moving cutoff,
the corner and the substitution. The in-session review and Muse Ember
Free check the exceptional singleton and the independent integrability
proof. Neon Medium identifies the hidden operator and the solver edge.
Revision 0be03beaa retains the same T for the kernel action, bound,
analytic inverse and evaluated ray solution. The ledger now orders the
solver before the physical kernel. The in-session check covers both
revisions. The ray theorem gives a canonical solution through the compact
inverse. Uniqueness among all functions on an unbounded ray remains a
separate question. The pole-free quotient follows by intersecting the
frequency neighborhood with that of `physical_residual` at nonzero κ.

The warning-strict module build and `lake env leanchecker
GororobaMath.Analysis.CataldoKernel` pass on both revisions. The four
public theorems report only propext, Classical.choice and Quot.sound.
Replacing the endpoint half by one breaks `physical_endpoint`. Replacing
the squared Jacobian denominator by a cube breaks the derivative in
`invert_tail`. The sandboxed Vibe route lacks a keyring backend.
SubQ Savant Free times out at five minutes without a verdict.

## Real-ray data

The T3 review at 0100f7236 tests the two-row difference and the
derivative sign. The in-session check, Neon Medium and Muse Ember Free
distinguish real differentiation from complex continuation. The complex
flux identity requires nonzero κ and moves to matching. The carrier
exponent −4κ/3 doubles the exponent −2κ/3 of the original carrier.
Starting at a/2 changes the bound and can shrink the frequency
neighborhood. The construction uses that single cutoff throughout.
It makes no comparison between solutions at different cutoffs.

Neon requests the original integral equation and control at infinity.
Revision 48b62edca retains integrability and the equation, proves the
flux tends to zero and gives eventual nonvanishing of the amplitude.
At a fixed radius the proof excludes simultaneous zeros only.
The in-session check covers the revision. The operator varies with κ.
Analyticity of its inverse as a function of the operator leaves frequency
dependence open.

Both revisions pass the warning-strict build and kernel replay of
`GororobaMath.Analysis.CataldoRay`. The three public theorems use only
propext, Classical.choice and Quot.sound. At 0100f7236 the proof rejects
a positive derivative tail and fails when the conclusion demands scalar
nonvanishing in place of pair nonvanishing. The second check tests the
proof boundary and supplies no example of a zero. The Vibe sandbox
lacks a keyring backend.
SubQ Savant Free times out at five minutes without a verdict.

## Moving gap and mixed coefficient

The T3 review covers 3a0a4b07b. The in-session check tests the determinant
before cancellation, the second root of the constant equation, the slice
at nonzero y and the real interpretation of the complex recurrence.
Removing δ² in the transport fails the ring check. Reversing the sign
of 4h/3 fails against the mixed mode equation.

Neon Medium identifies the fixed centers in the period theorem and the
missing radial determinant link. Muse Ember Free tests the order of the
scale, radius and frequency choices. SubQ Savant Free distinguishes the
arbitrary translation in the radial equation from the physical shift.
All three request a stronger application of the complex equations. The
Vibe sandbox lacks a keyring backend and returns no verdict.

Revision 05304c0f9 moves both centers, rules out the other constant root
and proves the determinant multiplier exp(z)/r. The in-session replay
checks the physical shift and gap together in small_resonance. For each
sufficiently small nonzero scale, the proof reaches every sufficiently
large real radius, then sufficiently small frequencies at that radius.
It gives opposite evaluated corrections, the centered derivatives and
the real leading coefficient. The positive scale case follows by
restriction. The proof makes no quantitative radius claim. A prescribed
matching point, branch normalization, reality along a varying physical
path and the upper zero still require separate arguments. The identity
for the two evaluations suffices here without a coefficientwise
uniqueness assertion. In running_width, g(0) equals γ = 2R(0).
The rotation and the logarithm give the relative limit −γ/3.

The five modules pass warning-strict builds and kernel replay. All 18
public theorem reports list only propext, Classical.choice and Quot.sound.
The reviewed ledger binds 35 of 46 obligations.

## Operator and ray frequency

The T3 review covers a92ee2826. The in-session check follows the two
centered Schwarz estimates, the common set of full measure for the
frequency disk and recovery of the operator norm on unit vectors.
The moving lag cutoff is independent of frequency. The row integral
uses positive t, which avoids a joint continuity assumption at (0,0).
The proof rejects a reversed flux sign. Dropping the second factor of
two breaks the centered disk argument. The test concerns that proof
and leaves optimality of the constant undecided.

Neon Medium requests the full ray equation, integrability, bound,
nonvanishing and normalization on the same operator witness. Muse Ember
Free tests evaluation away from a. Revision 5d3ade73b retains the ray
conclusions and proves analytic dependence of both entries for each
fixed y ≥ a. The evaluation convention now states the cutoff a/2.
The in-session replay checks the revised projections from outgoing_data
and the negative tail. SubQ Savant Free times out at five minutes.
The Vibe sandbox lacks a keyring backend. Neither supplies a verdict.

The warning-strict build and kernel replay cover Kernel, Ray, Schwarz
and Frequency. The 11 public declarations checked in Kernel, Schwarz
and Frequency use propext, Classical.choice and Quot.sound only.
The frequency argument fixes both C and h. The normalized connection
to the Whittaker solution requires its own comparison.

## Whittaker connection

The T3 in-session review and Neon Medium compare 563869e85 with
DLMF 13.2.3, 13.2.42 and 13.14.3. The sine sign, powers of two,
pole exclusions and derivative agree. Vibe Free lacks a keyring
backend. Muse Free and SubQ Savant Free reach the 270-second limit.
These three routes supply no verdict.

Neon identifies a gap in testing only the leading term. Changing z to
−z alone already breaks the continuity witness. Replacing μ by −μ
in the numerator parameter and the corresponding witness passes the
earlier proof. Revision 8b391065c rejects this substitution at the
full series sum. The linked statement includes that sum and the
scaling identity. Its digest covers the header. Changes to supporting
definitions still require source review. Removing the common factor
from the reduced function, deleting the gamma normalization and
reversing the derivative sign each break the earlier proof.

The public connection holds at fixed positive radius. Uniqueness uses
a right neighborhood of zero. The comparison row joins the frequency,
column and Whittaker branches and requires the differential equation,
infinity condition and first-order comparison. The proof fixes μ.
Rotation and quadratic estimates stay downstream. The warning-strict
build and kernel replay pass at 8b391065c. All five public theorems
use only propext, Classical.choice and Quot.sound.

## Coulomb equation and first variation

The T3 in-session review, Neon Medium, Go Muse Ember Free, Go SubQ
Savant Free and Zen DeepSeek V4.1 Flash Free inspect a8e1f239a.
The three OpenCode routes request high effort. Vibe Free lacks a
keyring backend. The external reviews inspect source. The kernel
replay and mutation tests run separately.

The readers identify a quadratic ambiguity in a first-order test.
At 8340c1c7b a shared core satisfies the exact residual identity
under μ² = B + 1/4 and the comparison exports its flux equation.
Doubling the squared shift fails the identity. Changing the
potential coefficient from 4/3 to 2/3 breaks the column equation.
Replacing the density ratio by core/core breaks the row conversion.
Omitting the multiplier breaks the comparison of the row inputs.

Neon and Muse identify the undetermined overall scale of a homogeneous
equation. The signed Wronskians now fix that scale. Multiplication of
the combined series and both combining weights by seven preserves
the differential equation and fails the outgoing Wronskian proof.
The first column derivative is public. The characterization requires
nonzero gap and regular gamma factors. SubQ questions the pole index.
At A = 1 and b = 0, Lean verifies c₀ = 0 and c₁ = 1. The factor n+b
annuls the left side at n = 0, and c₀ annuls the right side.

The warning-strict build and kernel replay cover Kernel, Ray,
Frequency, Coulomb and Comparison. Fifteen audited declarations
use only propext, Classical.choice and Quot.sound. The ledger retains
the separate infinity and column comparisons. The former includes
the flux prerequisite. The physical connection still needs both.

## Absolute normalization on the real ray

The T3 static review at fcc882b38 tests the integral endpoints, gamma
normalization, parameter strip, lowering steps, derivative signs,
operator witness and the scope of the TSV entries. The separate local
checks replay Coulomb, Growth and Infinity. All 17 audited declarations
use only propext, Classical.choice and Quot.sound. Lean rejects a
missing shift, a halved Wronskian and a reversed derivative correction.

Neon Medium identifies the narrower limit hypothesis and an extra
ledger edge. The Euler representation requires positive real parts.
Dominated convergence uses Re A > 1. The Wronskian proof takes its
flux equation from RaySolution. The independent flux derivative
theorem remains a prerequisite of matching. The revised ledger and
derivation distinguish the hypotheses and give the derivative formula.

Neon Medium and Go Muse Ember identify the scope of the operator
witness. Changing S outside a neighborhood of zero preserves the
theorem. The radius a stays fixed and the neighborhood can depend on
the parameters. The theorem gives neither uniformity as a tends to
zero nor equality of the physical and Coulomb solutions at nonzero
frequency. Applying ray_identification to the Coulomb member of
outgoing_comparison preserves its physical companion for subsequent
first-order matching.

Zen Flint checks the coefficient and sign conventions. Zen Nemotron
Lightning questions poles, branches and circular descent. The proposed
real parts 2.55 and 2.5 lie outside [2.45, 2.455]. The negative gamma
strip at index −4 applies to 1−2μ. The duplication identity
Gamma_mul_Gamma_add_half applies at both signs. The slope uses the
nonintegrality of 1/2−μ. The complex powers in rescale have positive
real bases. The second call to grows_positive takes ν = −μ+3, so
Re A > 3.5−2.455−0.02 = 1.025. The lowering steps then reach −μ.

Zen HY4 identifies the symmetry B(8−C) = B(C) and the distinction
between complex μ and a real physical exponent. The Coulomb result
selects neither a physical bracket nor a real path. The final witness
obtains the flux and normalization from outgoing_comparison. The
static packet omits the upstream row proofs. The TSV hashes detect
changes against a reviewed binding. Regenerating a binding requires
review of the statement and its scope. The physical-width row stays open.

Zen DeepSeek and Nemotron Super VL check the strip, derivative and
absolute scale. The source of the nonvanishing pair and Volterra
bound is outgoing_frequency. The proof of whittaker_ray uses the
Coulomb data of outgoing_comparison. The ledger binds declaration
headers, so narrowing the strip in signed_growth changes its digest.
The prose remains subject to review. Widening the upper endpoint to
4.92 alone still gives a shifted lower bound of 1.02. The proof
retains the original domain. The conditional transfer, rotation,
continuation and sign lemmas retain their existing theorem bindings.

A control narrows only the signed_growth lower endpoint from 4.90 to
4.905. The original passes and the edited copy fails at signed-growth
under `python3 -I ci/check_cataldo.py`. The proof sources retain the
reviewed bytes. Go Muse and Zen DeepSeek, HY4 and Nemotron Super VL
run at high effort. Flint and Nemotron Lightning use default effort.
The Nemotron reports share a family. Go SubQ Savant and Zen MiMo
time out. Zen Tidepool reports model unavailability. Vibe Free lacks
a keyring backend. Those four attempts supply no verdict.

Hosted review of 7f55b1c76 identifies a nonterminal simplification
in limit_slope. The correction pins its three lemmas and the three
analogous real-part simplifications in Growth to the lists from
`simp?`. The warning-strict build, three kernel replays, 17 axiom
checks and the exterior ledger check pass with those lists.

## Signed data at a common radius

The T3 static review at 3e881e8b9 checks the horizontal mode, the
scale exponent, differentiation of both series and the radial
estimate. Neon Medium identifies a gap in the interface. Equal
nondifferentiable functions also have a difference with derivative
zero. The revision cdbc7b2e0 exports frequency analyticity of each
signed column and its radial derivative, plus radial differentiability
of both families for nearby frequencies. Subtraction then gives the
individual Coulomb frequency derivatives. The real restriction uses
HasDerivAt.comp_ofReal.

Go Muse Ember, Go SubQ Savant and Zen HY4 at high effort identify
the conditional physical scope. The ledger removes the opposite
exponent dependency from column comparison. The vector step retains
it. Zen Nemotron Lightning questions the common radius. Intersection
of two eventual sets in the same right neighborhood supplies it for
each fixed set of inputs. Zen Flint questions global uniqueness.
The coefficient proof uses local uniqueness of power series. The
normalizations and bounds in the notes follow from scaled_rows,
coef_bound and unit_sums. Reflection, the gaps and column witnesses
are hypotheses. The real path and matching denominator remain open.

The warning-strict Column build and kernel replay pass at cdbc7b2e0.
All three public theorems use only propext, Classical.choice and
Quot.sound. Changing n+2 to n+1 fails in scaled_rows. Moving the
positive radius limit from zero to one fails the column-comparison
binding. A regenerated header digest still requires semantic review.

The sandboxed client lacks routes for Beam, LongCat, MiniMax Flash,
GLM Flash and Nemotron Ultra from the default client catalog.
Tidepool reports model unavailability. Vibe lacks a keyring backend.
DeepSeek, MiMo and Nemotron Super VL time out. These attempts supply
no verdict.

## Outgoing determinants and inner data

The T3 review at 8763fc4cb checks both Wronskian orientations, the
carrier derivative, the exact scale and the domain of nonvanishing.
With M(X) = det(V,X), reversing the numerator puts the upper
coefficient over the lower one. The determinant at zero is 2μ.
Continuity keeps the denominator nonzero near zero at fixed radius.
The inner argument allows every coefficient of the upper column.
It leaves the identification of that coefficient to transport.

Go Muse Ember identifies a scope ambiguity. Adding κ² preserves a
value and first derivative at zero. Changing T outside the frequency
neighborhood preserves the local conclusions. The comparison row and
notes now name the first-order equality at zero and the local operator
witness. The Coulomb identities inside the proof apply to the Coulomb
solution. The physical solution uses a different kernel.

The warning-strict build and kernel replays of Coulomb and Connection
pass. Six axiom reports contain only propext, Classical.choice and
Quot.sound. Lean rejects the reversed quotient sign, reversed drag,
inverted data scale and omitted lower column. The ledger rejects a
changed radius hypothesis and a reversed scale in the exported header.

Neon High, Zen DeepSeek, HY4 and Nemotron Super VL and Go SubQ
Savant reach the six-minute limit without a finding. Tidepool reports
model unavailability. Vibe lacks a keyring backend. These routes supply
no verdict. The free high-effort selection excludes contributor and
Iceman selectors and models without advertised high effort.

## Common matching disk

The T3 packet at b5a84f9a8 asks readers to test the signed gaps,
the common column witnesses, the carrier signs and the distinction
between nonzero data and existence. The acting review finds one
choice of H, D, G and E at each admissible scale. The disk comes
from intersecting the inner window, operator and basis conditions
after fixing a and r. The interval uniqueness proof starts at r
and propagates zero data forward to a point where v is nonzero.

Muse, HY4 and Nemotron identify the empty-family test. The
unscaled implication holds even for an empty family. The vectors
row states the conditional explicitly. The unscaled-ray row
requires construction and holomorphic dependence before matching.
The scaled pair and the centered combination use the same signed
columns. Equality across charts still needs transport.

The checker pins text. In a scratch copy, replacing the vectors
goal with an existence claim and regenerating the digest passes.
Review compares the quantifiers with the Lean statement. The
specific duplicate link to Connection.inner_data_ne_zero proposed
by Nemotron fails because inner-data already uses that declaration.
Changing the radius inequality alone fails the reviewed binding.

At b5a84f9a8 the warning-strict build and kernel replays of Ray,
Forcing, Connection and Vectors pass. Six axiom reports use only
propext, Classical.choice and Quot.sound. Lean rejects a reversed
exponent correction, an omitted lower value and a zero carrier.
The nonvanishing argument works for every derivative shift.
The separate product rule at 7e92a6ebb fixes the sign and factor
in the actual derivative. The Vectors build and kernel replay pass
again. Seven reports use the same standard set. Reversing the sign
in restored_derivative leaves an unsolved goal.

Neon High identifies the missing derivative check and two discarded
conclusions. The joint statement retains the real formula for 2R(0)
and the scale M(U)/det(L,U) from connection_data. A fifth mutation
inverts the scale and fails. All five fail against the strengthened
proof. The graph puts flux uniqueness before outgoing data and
resonance before the common columns. Its edges track application
requirements. They include the separate inner-vectors result as
a check on the inner formula. The joint proof directly uses
inner_data_ne_zero to preserve the shared witnesses.

SubQ distinguishes the signed constant gaps from the integer bounds.
The row now names the constant gaps. Comparing the two residuals
at the same numerical argument misses the change y = κx. For
positive κ, κ/y = 1/x and κ²/y² = 1/x². The scaled carrier differs
by the factor κ^(−2κ/3). Proving transport remains part of the
positive overlap. The flux assumption alone gives neither existence
nor uniqueness of a family on the full disk.

Neon also notes that a header digest omits definition bodies. A
change to NormalizedRay needs source review. Replacing its body by
False would invalidate the existing projections in the proof. A
replacement proof by contradiction could still pass vacuously.
A construction on the open right half disk tests that possibility.

DeepSeek also flags the distinction between conditional and actual
data. The row explicitly requires a normalized ray for the restored
conclusion. The common columns use parameters and gap through
resonance, forcing and radial. The ledger records these prerequisites
directly as well. Tidepool reports model unavailability. The other
six readers complete the static review at b5a84f9a8. The proof at
af9936c06 passes the warning-strict build and Vectors kernel replay.

## Physical radius and moving data

The T3 brief on 68c3103ba asks whether the lag bound includes the
corner, the three pole guards suffice, the analytic radius stays fixed,
and the conversion and determinant give the stated overlap. The acting
review checks the separate factors κ and κ² and both zero flux limits.
Neon High, Muse Ember and HY4 Flash complete static readings. Tidepool
returns no report. DeepSeek Flash, Nemotron Super VL and SubQ Savant
reach the time limit without a usable reading.

The readers distinguish analyticity at r from agreement on x ≥ a/κ.
For 0 < κ < a/r the fixed point lies outside that interval. The proof
at 71436103a applies the row and unit hypotheses from shared_vectors
to the same operator. It matches the signed data at a/κ. Propagation
still requires two solutions for a common potential across the segment.
The index calculation evaluates the imaginary rotation and assumes
the path identity and coefficient limit. The physical zero stays open.

The kernel row masks the origin. The lag continuity statement excludes
the corner. The three guards exclude poles past the chosen radius.
The physical application requires a nonzero indicial base. The updated
replay lists both modules and the namespace. The graph distinguishes
the scaled data prerequisites from the later choice of operator.
The binding covers a statement header and its row. It does not cover
definitions or prove the correspondence to prose. The full check in
ci/check.sh executes the generated Lean names.

The warning-strict build and kernel replay cover CataldoKernel,
CataldoUnscaled and CataldoHalfPlane. All 17 reports use standard
axioms. Lean resolves all 81 names from the 89 rows. It rejects
loss of the pullback factor, reversal of damping, a reversed derivative,
loss of κ in the moving slope and a real rotation. Removing κ from
the moving slope also fails the TSV binding. The readers assess the
initial head. The revision receives the local checks and hosted round.

## Fixed-radius determinant

The T3 brief on 4091579aa checks carrier cancellation, segment bounds,
the principal logarithm, derivative factors, nonvanishing and the scope
of the application. The acting reading checks the interior accumulation
point and the extra κ in the physical derivative. Neon High and Muse
Ember return static reports. SubQ Savant times out. DeepSeek Flash,
HY4 Flash and Nemotron Super VL exhaust the free quota. Tidepool is
unavailable. These routes supply no verdict.

Both reports distinguish the centered ratio from the scaled coefficient
and identify a reversed graph dependency. The window retains the full
data and supplies the moving match. The graph now lists the window
first. Its edges express application prerequisites. The checker binds
row text and statement headers. Definition semantics and the actual
proof dependencies require source inspection.

Neon identifies the need for one correction witness across matching
and the exponent calculation. Revision 2bd8fa0a8 exports R before
choosing a or r. The same R supplies the coefficient at zero and
D(p) = κ²R(κ) = −E(p). The theorem exports both analytic products.
The principal power split uses the interior hypothesis Re κ > 0.
The real interval lies in the bidisk by the two coordinate bounds.
The fixed-radius disk can shrink with ρ, a and r. The rotated axis and
varying physical parameters still require separate analysis.

The readers examine the initial head. The revision uses the warning-strict
module build, two kernel replays, nine axiom reports and the generated
Lean checks. The radius-filter control changes atTop to the neighborhood
of one in a separate copy. The binding check rejects it. The Lean controls
alter the carrier drag, chain factor, principal power sign, half-plane,
centered slope and quadratic correction.

## Normalization and rotated limits

The T3 static review at 43fa36f1f checks the moving data, common
normalization, derivative factor, branch and transfer hypotheses.
The acting review follows the signed minor over the Wronskian from
shared_vectors through moving_window. The principal carrier conversion
uses the positive shift in exp(whittakerShift(κ) log κ). The derivative
gains κ by the chain rule. The conversion multiplies both components.
The two analytic identities therefore extend separately. The argument
requires a disk for each fixed choice of parameters.

The boundary predicate packages four limits. To bind their statements
and exclude a vacuous approach filter, c2c6746ce adds axis_limits.
The path x + rotated t for real x decreasing to zero supplies approach
points. The limits hold from the entire open half disk. The statement
assigns no normalized solution at zero frequency.

Neon High, Muse Ember and SubQ Savant time out on the full packet.
DeepSeek Flash, HY4 Flash and Nemotron Super VL reach the free limit.
Tidepool is unavailable. Those routes supply no verdict.
Neon High separately checks the endpoint addition at c2c6746ce and
confirms the four limits and nontrivial filter under the stated hypotheses.

Lean 4.35 builds the transfer target with warnings as errors. Separate
kernel replays cover Connection, Vectors, HalfPlane, Matching and
Transfer. Fourteen axiom reports contain only the standard three.
The generated Lean checks resolve 103 names in 109 ledger rows.
Changing one product limit by one, reversing the angular power,
flipping the logarithmic sign or replacing 2m with 3m in the throat
identity breaks the respective proof. Removing the nontrivial filter
condition in a copy breaks the axis-limits binding.

The static determinant evaluation depends on eight spatial limits.
The path phase uses a converging rescaled frequency. The normalized
width requires quantitative slope and amplitude bounds at actual zeros.
The fixed-stiffness theorem cannot supply a varying family.
