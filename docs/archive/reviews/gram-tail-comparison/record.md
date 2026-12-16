# Reflected radial estimates and the tapered sine integral

The T3 review examines proof commit 0b251a1ed6963cf5240069a3022d26a8e7f7352c.
The static brief asks for counterexamples to the fifth derivative,
zero endpoint, strict ties, phase, normalization, row charge, reproduction
identity and root intervals. It asks which applications require extra
hypotheses. The acting read checks the derivatives, the difference
1/m − 1/(m+1), the zero root at cutoff zero and the nonzero direction
needed for a strict inequality.

Neon low and Muse high return reports. DeepSeek Flash and HY4 Flash
reach their free limits and supply no verdict. The static readers share
one input. Kernel checks supply a separate test.

## Findings and disposition

- Both readers ask for the omitted exponential polynomial.
  GramFrequency.lean defines e5(t) = 1+t+t²/2+t³/6+t⁴/24+t⁵/120.
  Adding 2 and t⁶/720 gives the polynomial in GramComparison.v.
  The comparison proves an inequality of functions. The joint law and
  spectral realization remain separate. Muse distinguishes the polynomial
  value one at zero from the additive gain 1/8. The docstring names both.
- Both readers flag the moment inputs. GramNodes.form fixes eight
  rational values. Theorem reproduce verifies the scaled identity
  against these values. The link to the tower moments, positive weights
  and optimality require separate proofs. Neon observes that low_nodes
  uses only six signs. Theorem signs exposes the positive leading
  coefficient separately. The existence claim needs only continuity
  and the signs.
- Neon checks the zero denominator. GramIntegrated.v proves quotient_cont
  at zero using the zero derivative and the real division convention.
  A floating-point implementation needs an explicit zero case.
  Muse checks the index shift. Lean uses k ≥ 1, Rocq uses k = n+1.
  With m = 2k, GramApproximation.remainderBound has denominator m! m.
  The triangular integral adds the divisor m+1.
- Muse identifies the empty high index as a fixed point. Theorem
  prefix_ne takes h+1 bits. The normalized matching itself includes
  h = 0 and requires a nonzero low input. At a negative cutoff the zero
  root contributes to the count. Theorem block_count requires x ≥ 0.
  The zero vector defeats a strict quadratic inequality. Theorem
  retained requires a nonzero coordinate and strict row margins.

## Checks

Individual Lean 4.35 compilation and leanchecker pass. The axiom audit
of seven principal results reports propext, Classical.choice and Quot.sound.
The hosted build flags six style warnings. Commit 825defaca fixes the
spaces and line length. Rocq 9.3 compiles both modules and
`rocq check -silent GramIntegrated GramComparison` passes.
Print Assumptions reports the classical Dedekind real decision principles,
dependent functional extensionality and classical logic.

Hosted review identifies the missing cross-prover comparison. Commit
be7989379 adds `sh ci/compare_radial.sh`. It appends the same three
expressions to scratch copies of both modules and checks the identities
for every real argument. Both provers accept all three and reject a
reference that changes the sixth-degree denominator from 45 to 44.
The check needs a built Lean dependency, the Rocq 9.3 switch and trash-cli.
