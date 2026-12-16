# Quaternion strict counts and complementary rays

The T3 review covers the seven Lean modules at 87b43b73c. The base is
1b573e67a. Lean 4.35.0 builds every module with warnings fatal. The
per-module axiom audits cover 98 declarations with zero outside the
allow list. Independent kernel replay accepts each module. The quick
gate passes with Ruff 0.14.11.

## Mathematical review

The acting review checks zero amplitude, a threshold tie, the signs
of all six off-diagonal entries, the upper clipping of the beta
integral, and the orientation of the open ray. The complement of
(-infinity,b) includes b. For b strictly above x it lies inside
(x,infinity), even when the limit carries an atom at x.

The independent Neon medium review of the initial derivation identifies
the difference between real restriction of one complex block and
complexification of a real matrix. The former doubles dimension. The
latter preserves singular multiplicities. The four-direction result
applies to the restricted block. Transport to the full tower stays open.
The probability interpretation of the radial integral uses nonnegative
cutoffs and half-dimension at least four.

The revised review requests an explicit ambient dimension and the
measure convergence input for selection. The proposed eight-coordinate
block calculation counts two directions per high label in dimension
eight times the number of labels. The arithmetic theorem takes the
normalized loss inequality as a premise. The complementary-ray theorem
uses the existing almost-sure limit through open_bound and accepts
measurable envelopes. It requires a separate finite bound at each
shifted threshold.

The five-node certificate assumes the moment equalities and the order-22
cap. Positivity alone proves neither existence nor optimality. The
paired estimate supplies the radial and compression assumptions to
the series theorem. Product rounding applies to a finite tensor of
weights and leaves truncation and the cell observable to the application.

## Reader availability

OpenCode Zen lists Muse Ember 1.1, HY4 Flash and DeepSeek V4.1 Flash as
free selectors. Each returns a free usage limit. Go Savant times out.
These attempts supply no independent verdict.

## Gaussian normalization

The final Neon medium review flags the loss of independence on the
sphere. For a Gaussian vector G of coordinate variance 1/d, write R for
its norm and U for its direction. Independence enters the edge estimate
for G before normalization. The normalized number of singular values
above s for U dominates the corresponding count above (1 + ε)s for G
minus the indicator of R > 1 + ε. Indeed, every singular value scales
by R. The mean and variance of R squared are one and 2/d. Chebyshev
bounds the expected indicator by 2/(d ((1 + ε)² - 1)²). Send d to
infinity at fixed positive ε, then ε to zero, then s down to two.
The comparison supplies a written route. The distributional inputs,
measurability and the operator transport still require proofs.

The product review identifies an explicit way to retain truncation
error. Include a bin for the discarded mass with lower weight zero.
The bound then charges its entire probability. A table that drops
the bin before applying product_loss covers rounding alone.

## Selection assumptions

The isolated repeat on the same commit confirms the missing global
transport, sphere pushforward and selection hypotheses. The bit count
in GramSliceAction is the logarithm to base two of the high label count.
In the eight-coordinate calculation let h denote the label count. For
a selected vector v put u at each site equal to the diagonal block
applied to v there, divided by its top singular value. Then u and v
have equal norm. Each undirected interaction of magnitude R costs at
most R times the sum of its endpoint squared norms. The real inner
product of u with the selected output therefore exceeds the threshold
times the squared norm of v. Cauchy-Schwarz gives strict gain. Restoring
the omitted output rows increases or preserves the norm by orthogonality.
This argument assumes the block structure and incident cost bounds.

The scalar endpoint uses an upper bound of 56/5 for the relative slope.
The Rayleigh integral estimate and the probabilistic selection bound
remain external to the kernel proof. The static review checks the
argument under its stated assumptions. The kernel checks only the
declarations named by the modules.
