# Spectral counts, kernel tests and Gaussian energy

The T3 review compares 446b373da with 3e523af8f.

## Brief

Test threshold ties, the direction of the defect inequality, interval
endpoints, the primitive estimate and the Gaussian scaling. Check
the assumptions on the singular list. Try to break the purity argument
at the first dimension. Test the sine bound at zero order and negative
arguments. Distinguish the analytic inputs from their applications.

## Direct checks

At the threshold, the shifted eigenvalue is zero. The injection keeps
that coordinate on the nonpositive side. Only the lower endpoint
costs a dimension loss in compression_interval. The primitive uses an
open upper endpoint, matching the strict counts even at ties.
Each column has H entries of mean squared modulus 1/(mH).
The threshold theorem requires a measurable list with exactly that
pointwise total energy.

At d = 16 the parent lower bound is 16. Testing the full second half
would cost all 16 dimensions. Orthogonality removes the scalar test.
Z3 and cvc5 reject the weakened parent inequality with d−1 tests and
admit d tests in this arithmetic control. Rocq supplies the projection
and purity proof. The child upper bound remains a hypothesis.
The sine argument starts from the global bound by one and uses oddness
for negative arguments.

Lean 4.35.0 builds both modules with warnings fatal and replays them
with imports assumed. Fifteen axiom queries report only propext,
Classical.choice and Quot.sound. Rocq 9.3.0 checks GramTurn and
GramSine with default conversion. Both use the two tracked standard
library warning classes. The quick gate passes. Full local library
replay does not run.

## Independent findings

Neon medium and free Muse distinguish the one-sided inequality from
equality of the shifted forms. The revision states the inequality
and identifies the half-open interval by its cardinality. The reverse
interval comparison follows by using the two opposite endpoint bounds.
Both readers flag the application to a list of singular values.
The list hypothesis counts each singular value once. As Neon notes,
the full dilation duplicates the squared energy. The text now records
the factor of two. Neither the realization of the Gaussian operand nor
the singular-value energy identity follows from the abstract list bound.

Muse confirms the quarter-purity argument given the imported kernel
identities and the Taylor argument on both half-lines. The separation
bounds remain explicit inputs. Neon asks whether the two Rocq warnings
come from Arith.Factorial. A control containing only
`From Stdlib Require Import Reals.` reproduces both warnings under
`rocq compile -w all,+default`. The warning inventory records them
without silencing the compiler.

The static packet omits some imports and version metadata. The direct
checks use `lake build --wfail` and `lake env leanchecker` for each
module and `rocq check -silent -o` for each Rocq file. Repeating the
arithmetic control with Z3 4.16.0 and cvc5 1.3.0 gives unsat then sat.
The comparison has n ≥ 0, d ≥ 16+4n and p = 2d−16−4n. Test p ≤ d−1
first. Then replace that test by p ≤ d at n = 0 and d = 16.

Free Savant times out at 600 seconds without a report. Free vibe GLM
cannot start because the sandbox lacks a keyring backend. The two
completed reports supply the independent coverage.
