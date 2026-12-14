# Opposite rotations and Gaussian coordinates

Commit 232c2b03c adds proofs and changes the Rocq warning inventory.
The review covers the difference from 91fc7901f at tier T3.

## Brief

Check purity, signs, six scalar constraints, the zero cases, the rank
gap and both base dimensions. Compare the Rocq hypotheses with the
Lean conclusion. Test the retained diagonal, the scale and dependence
of complementary frequencies, the integration hypotheses and the
independent reference. Identify a falsifier for each claim about the
limiting window, seventh moment or decimal.

## Direct checks

GramSplit.maximal_turn obtains nonzero maximal halves before applying
pure_parts. At child dimension 16 the two child bounds give 4+4.
Six constraints give at most 14 against the required 16. Eight would
allow equality. Z3 4.16.0 and cvc5 1.3.0 reject the six-cut system
and accept that weakened control. The solvers check the integer gap.
Lean proves the kernel bound and handles dimension eight separately.

GramTurn.combine_tests permits dependent tests. Its signed conclusion
still requires purity and bounds on separating families. On retained
rows the diagonal term uses low operand zero. Complementary amplitudes
are conjugates. The real coordinates have product normal law.
GramRadial.radial_product subtracts a function of the other variables
alone. A reference that depends on the integrated variable would
invalidate the derivative step.

Lean 4.35.0 builds GramSplit, GramNormal, GramRetained and GramRadial
with warnings fatal. Independent kernel replay assumes imports.
Fourteen axiom queries return only propext, Classical.choice and
Quot.sound. Rocq 9.3.0 compiles GramTurn and rechecks its dependencies
with default conversion. The quick gate passes. Full local library
replay does not run.

## Independent findings

Free Muse flags the distinction between the two signed-form results.
The revised wording identifies the Lean theorem explicitly. The Rocq
statement assumes purity and separation bounds. Muse lacks some imported
sources. GramSigns.MaxKernel uses the offset 12+4n. At level n+4,
AnnihilatorBound.finrank_ker_mulLeft_add_le subtracts 4(n+4)−4 from
the child dimension, giving exactly that offset.

Muse also flags the omitted input row, the dependence of complementary
frequencies and the growth of a polynomial trace. The revised wording
separates input compression from the zero operand label and restricts
the amplitude formula to nonzero low labels. The intended test uses a
primitive of a smooth compactly supported function. A general polynomial
would violate the uniform bound. Proving the trace hypotheses for the
intended test remains open.

Neon medium confirms the algebra and flags the unestimated diagonal,
the uniform bounds on the trace test and the conditional Rocq result.
The diagonal estimate and matrix derivative remain open. For unit
operands of dimension 32 with nullity 16, the equivalence forces
squared Gram trace 88. A relaxed list giving 86 cannot occur.
GramPower.lean supplies extremal_tests at every dimension in scope.
The static review bundle omits some imports and compiler logs. Direct
checks of the imports and replay results supplement those reads.

Free Savant reaches the 600-second limit without a report. The review
uses the two independent reports above.

## Hosted review

At a6837ac9b the hosted review finds two proof hygiene issues.
GramNormal now pins the intermediate simplifications in flip_phase,
energy and frequency_pair using the lemmas reported by `simp?`.
In a scratch copy with Mathlib.Util.CountHeartbeats,
`#count_heartbeats in` reports 258602 for GramSplit.maximal_turn.
The declaration records the measurement. Both modules rebuild with
warnings fatal under Lean 4.35.0.
