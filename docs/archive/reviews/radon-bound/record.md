# Matrix families, composition dimensions and tangent fields

The T3 review covers a81a71f84715d2b892ccfefd3bb10c8f55dee433.
The common brief asks readers to challenge the matrix maximum at every
positive dimension, the two-copy argument, coordinate recovery and the
continuous interpretation. A ninth generator in dimension sixteen,
a lost generator during halving or an unguarded inverse refutes a claim.

The acting check traces the residual generators through four halvings.
The upper bound uses arbitrary real endomorphisms. Only the construction
of orthonormal fields needs skewness. The zero matrix sends 1 to 0
modulo 2, so ideal closure alone cannot recover the input. Applying
the left inverse to the output gives the reverse implication.

Neon medium reports a clean isolated read. Two earlier wrapper checks
flag concurrent changes to branch tracking alone. One read asks how
the stunted projective space parameter depends on the sphere dimension.
Adams §9 uses an odd multiple of n. The proposed shortcut using a
power of two minus n omits the duality period. The scope guide uses
the period and the stable range from the paper.

Free Go Muse returns text before a wrapper timeout. Its two scope
findings apply. The crosswalk now states the normalized form hypotheses
and restricts the sphere interpretation to positive ambient dimension.
The timeout supplies no verdict. Free DeepSeek and HY4 Flash report
quota exhaustion. The Vibe catalog lists a free GLM selector but
omits both unit prices, so the price check excludes it.

Free Flint, MiMo, Nemotron Lightning and Nemotron Super VL report
quota exhaustion. Go SubQ times out without a report. The first round of independent
free review ends without a verdict.

The five modules pass the strict Lean 4.35.0 build, individual kernel
replays and external axiom queries. The proof head passes the quick
gate. A Lean consumer verifies the maximum eight at dimension sixteen.
Changing eight to nine produces a type mismatch. A separate consumer
checks the arithmetic of the Adams reduction under the oddness,
divisibility and positivity conditions. The continuous upper bound
and real algebra isomorphism classification remain open.

## Matrix and composition review

The fixed inputs are fcadaed04 for the matrix package, 8ca063fc0 for
inertia and 48e4ee282 for the Adams arithmetic. The extension briefs
ask readers to check both signs, the radical, the powers of two, the
odd boundary and the difference between integer and continuous results.

The acting check uses Q(tx+y) to detect radical vectors and the
factorization of a difference of squares to track the power of two.
Neon medium, free Go Muse, DeepSeek and HY4 check the matrix head.
Neon and DeepSeek flag the signature wording. A normalized unit
excludes negative definite forms. The crosswalk now distinguishes
positive definite and indefinite forms. The half-turn sign comes from
squaring the quarter-turn. It commutes with the diagonal action on the
two copies. Distinct doubled generators still anticommute. The Adams
guide now labels the assumed extra field as a contradiction hypothesis.

For the inertia extension, Muse requests the kernel argument in prose.
Neon points out that the final numerical corollary omits the isometry
and rank equation. The general theorem `dichotomy` retains both.

Neon medium, Muse and DeepSeek ask how the denominator enters Adams §8.
Theorem `operation_obstruction` supplies the calculation in an additive
commutative group. If v has order 2^(f+3), cancellation of the common
term makes that order divide cN − (c−1)/2 − N. Doubling this relation
forces 2^(f+4) to divide (2N−1)(c−1), contradicting `obstruction`.
This theorem still needs the topological construction of the classes,
the torsion order and the operation identity. The arithmetic of §9 uses
the paper's sufficient condition 2n dividing qr. A weaker hypothesis
on the two-part alone is unnecessary for that application.

The boundary check now covers every odd exponent. The case f = 0
starts induction. The paper works with f ≥ 1 in this argument.
A Lean consumer checks that sixteen does not divide eight at a = f = 0
and N = 1. Replacing sixteen by eight fails. The composition extension
uses the imported dimension theorem at its stated assumptions and
gives necessary signatures. The model isomorphisms remain open.

HY4 raises possible elaboration failures for the normalization,
the isometry constructor and the induction step of `factor`.
The strict builds and independent kernel replays of Inertia and
AdamsArithmetic settle all three. The induction squares 1 + 2^(f+3)w.
After dividing the difference from one by 2^(f+4), the new odd
factor is w + 2^(f+2)w². The signature and Adams scope findings agree
with the restrictions above.

Free Nemotron Super VL checks the matrix and signature arguments and
confirms the distinction between inertia and model classification.
It times out on the Adams diff. Free SubQ times out on all three
inputs. These attempts supply no verdict. Muse, DeepSeek and HY4
return reports on each input. The independent review requirement
is satisfied by completed reports.

## Finite decision costs

Hosted review requests the sizes and costs of the finite decisions.
The measurements use Lean 4.35.0 on Linux, one thread and a 2 GiB
job limit. Take the SphereFields prefix through `generators`, close
the namespace and run `lake env lean -j1 -DElab.async=false
-Dtrace.profiler=true -Dtrace.profiler.threshold=1 Tables.lean`.
The docstrings give elapsed seconds from Elab.command and the nested
Kernel events for the generated proofs. The times come from one run.
They include profiler overhead. For each seed dimension n, the r = n−1
generators give n²(2r + r(r−1)) scalar equalities after excluding equal
indices from anticommutation. The largest decision compares the
ordered distinct pairs among the seven octonion generators.
