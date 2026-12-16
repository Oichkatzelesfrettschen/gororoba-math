# Strict Gram probability from contracted moments

The T3 proof review covers c4ea0f7c7 against af34fdee0. The acting
reader and Neon medium examine the same proof snapshot. The independent
review finds the strict inequality, normalization and error signs sound.

## Boundary and convergence

At the boundary singular value two, contraction by 1 − 2⁻ⁿ leaves a
gap of 2 · 2⁻ⁿ. Its product with the smoothing scale grows as 2 · 4ⁿ.
At zero scale index the contracted law is concentrated at zero and its
zeroth moment remains one. The bound by three permits dominated
convergence before the moment approximation replaces the kernel.
Each term of Gram degree k acquires the factor (1 − 2⁻ⁿ)^(2k).

For a point above four the moving test can still underestimate the
indicator. The kernel floor bounds overshoot during that crossing.
Combining the pointwise allowance 2 · 4⁻ⁿ and the integrated Taylor
allowance 4⁻ⁿ gives a lower estimate. The running maximum begins at
zero, so its increments sum to the probability without an initial
offset. The formula gives neither a uniform upper bound on the
remaining sum nor a proof of an atom-free window.

## Evidence

Lean 4.35.0 builds GramKernel and GramStrictReadout with warnings fatal.
The module audits cover 32 and 37 declarations respectively with zero
outside the allow list. Both modules pass independent kernel replay.
The local quick check passes with Ruff 0.14.11.

Grok high times out at 360 seconds. Go Savant returns only a start event
in seven minutes. Zen Muse, DeepSeek, HY4, Flint, MiMo and both Nemotron
readers reach the free usage limit. Tidepool returns an upstream request
error. The client lists no configured OpenRouter or Hugging Face route.
Only the completed Neon report supplies independent mathematical findings.
