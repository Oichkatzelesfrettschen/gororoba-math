# Gram descent and the binary trace

The T3 review covers 42cb653d7. Sonnet high reports an exhausted
third-party quota. Muse provides the independent static review.

## Brief

Review change.diff at 42cb653d7 using file read tools only. Never edit, execute commands, use network, delegate or start jobs. Return severity, theorem locator, evidence, falsifier and remedy per finding in at most 18 lines. Challenge whether the two scaled clipped sums descend at every threshold for real tower halves including zero, whether the dimension sixteen converse uses the correct nonzero kernel and the left Gram convention, and whether terminal transfer equals the unnormalized trace including depth zero. Check Rocq scope against Lean. Separate verified identities from assumptions. The claim concerns the transfer total only. Higher dimensional nullity converse and Rocq spectral reconstruction remain open. State untested assumptions.

## Findings

The acting review and Muse check the following boundaries.

* GramClip.variational and GramPrefix.towerCompression give two
  contributions per half. Each threshold uses that half's squared norm.
  GramClip.all_levels includes zero. At a zero operand the lower and
  upper sums both vanish. The two branches meet at one.
* GramClip.nullity gives the parent rank. A nonzero half has nullity
  divisible by four. This rounds the lower estimate up by three and
  meets the upper estimate. Z3 4.16 and cvc5 1.3 reject a smaller
  child nullity and accept one after dropping divisibility. Both tests
  use integer arithmetic with d positive and divisible by four,
  parent nullity 2d − 4k and parent nullity at most d − 1 plus child
  nullity. Lean proves the tower hypotheses.
* Left multiplication annihilates the input vector. Reflection
  preserves nonvanishing. The two octonion cancellation laws give
  eigenvalue two, and GramClip.forced gives its quartet. The converse
  proved here concerns dimension sixteen.
* GramWitnessTransfer.run_formula uses n + 1 iterations. At n = 0
  the trace is eight. GramExtremum.liftWitness normalizes at each
  step. GramExtremum.scale_moment removes a factor of four per step.
  The equality of terminal values leaves intermediate states open.
* Muse flags the narrower Rocq scope. GramDiagonal.reflected_kernel
  gives a bilinear identity. OrderedGram.child_nullity handles integer
  arithmetic. OrderedGram.descend handles a positive-weight component
  with supplied compression, trace and rank. Reconstruction of the
  spectral data and a zero-weight bridge remain open.

## Checks

Lean 4.35.0 builds GramDescent with warnings fatal and replays the
module with leanchecker. The axiom reports for descent, descent_rank,
sedenion_iff, binary_scaled and binary_trace list only propositional
extensionality, classical choice and quotient soundness.

Rocq 9.3 compiles both files and checks both objects. Each file reports
the two inventoried Stdlib import warnings. The integer result is
closed. The real results use the Stdlib real decision principle and
dependent functional extensionality.

Vibe GLM reports an unavailable file read in headless mode. Supplying
the diff inline also reaches the time limit without a verdict.

## High binary coordinates

The additional T3 review covers b68b03909.

Review change.diff at b68b03909 with read tools only. Do not execute commands, edit, delegate or use network. Return at most 12 lines with severity, locator, evidence, falsifier and remedy. Challenge the big-endian high bit order, bijection, XOR law, nonzero and distinct low label hypotheses, complex unit phases and the character transform of each signed convolution. The theorem uses counting measure and concerns one low pair. Full matrix assembly and Gaussian independence remain outside it. Check h=0 and state untested assumptions.

The acting review and Muse check the following boundaries.

* Tower.e_succ_of_msb assigns the newest bit to the upper half.
  BitVec.cons prepends it. A Lean check at k = h = 2 extracts u 0
  and u 1 by taking the high bit before and after truncation to three
  bits. With low value one the high pairs (1,0) and (0,1) give 9 and 5.
  BitVec.cons_xor_cons and flag_add prove the XOR identity. The zero
  test and equal finite cardinalities prove bijectivity.
* Tower.negSign_cons uses both nonzero tests and the inequality of
  the labels. The proof splits all four new bit pairs. On the stated
  domain the correction is their Boolean disjunction. Equal labels
  and zero labels lie outside the theorem.
* phaseI multiplies by one or the imaginary unit. The output phase
  cancels at u + (x − u). GramLimit.walshBlock requires only the
  multiplicative identity on sums. This includes the zero function.
  At depth zero the identity reduces to idempotence of the value at
  zero, checked in Lean. The sums use counting measure. Unitary
  normalization, matrix assembly and Gaussian independence remain open.
* Lean builds and replays GramHigh. The reports for phase_block,
  index_bijective, idx_xor and phase_norm use only the three axioms
  listed for GramDescent.
