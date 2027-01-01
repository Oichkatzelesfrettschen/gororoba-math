# Review of the regularity of horizon records

## Brief

The claims: Propositions A and B of `docs/horizon-record-regularity.md`, each with its scope, and the two sentences of `docs/literature-crosswalk.md`
that cite them. Each reader was asked to derive every step before comparing it with the text, and to read Section 7 of Paper I of openai/math
family 390 at a2bbc6fd79 first. The falsifiers: an analytic reading outside every K(Q, A, R); an exponent that depends on the order; a count that
fails to beat the covering; a step of the construction that loses derivatives; a choice that depends on a later one.

## Readings

Gemini Neon high, DeepSeek V4.1 Flash and Grok read 0e36f7bbe. Gemini Neon and Andorra read 1e035ba2c. Gemini Neon read 9570e8e37 in full, the last head with a change of argument.

| # | Finding | Disposition |
|---|---|---|
| 1 | B sets no uniform Gevrey bound on the admissible controls, so the strip width and the time have no uniform choice (Gemini, DeepSeek) | Fixed in 6d57cab4a: the bound is part of admissibility, and the choices are ordered |
| 2 | the evolution estimate leaves out the base algebra norm, A⁰, the source terms, the bound on the coefficient sums and the closure on finite sums (Gemini; the first two also DeepSeek) | Fixed in 6d57cab4a |
| 3 | submultiplicativity alone does not bound an analytic composition; for s > 1 the multinomial gives the bound (Gemini) | Fixed in 6d57cab4a |
| 4 | the passage to slices and a chart of class G^s is missing (DeepSeek) | Fixed in 1e035ba2c |
| 5 | two radii are needed in the contraction (DeepSeek) | Declined: the composition bound is finite at every bounded norm for s > 1, so the contraction closes at one radius through the strip width |
| 6 | mollification moves support across the edge (Gemini, Grok) | Fixed in 6d57cab4a: directions are supported in the interior, as in Lemma 7.4 |
| 7 | the inverse function theorem in G^s, the lateral cutoff and the product over patches are unnamed (Gemini) | Fixed in 6d57cab4a |
| 8 | the condition of Step 3 for empty K, and the scope sentence on it (DeepSeek) | Fixed in 1e035ba2c |
| 9 | a reading analytic from the later side alone is excluded at every p in some K (Grok) | Fixed in 410dc4bfa: the open case is the one without a holomorphic past |
| 10 | the sum over multi-indices costs a factor 2^m (Grok) | Refuted: the binomial of α and β is at most C(m, b), and each pair occurs once; the text says so since 410dc4bfa |
| 11 | cutoffs of class G^s at a fixed radius are circular (Gemini, second reading) | Fixed in 410dc4bfa: cutoffs of class G^s', in another order |
| 12 | the factor 1/j! of the composition formula, the triple products of A⁰, the cutoff for the harmonic coordinates (Gemini, second reading) | Fixed in 410dc4bfa |
| 13 | the composition bound is one factor j! too strong (Andorra) | Refuted: the 1/j! of the composition formula cancels the j! of the derivative. Andorra's own numerical test agrees with the bound |
| 14 | the harmonic measure needs the slit disc (Andorra) | Fixed in 9570e8e37 |
| 15 | the sign argument of the absorption and the constant of the strip operator are implicit (Andorra) | Boundary: the text takes −dτ/dt at least C, and the operator acts on each derivative at one fixed level |

Each of the six readings derived Steps 1 to 4 of Proposition A and found them right. Mistral 5 Flash ended after 13 minutes without an answer.

Gemini Neon on 9570e8e37: verdict proceed, four minor points, all fixed in the commit that adds this record: the time axis of the chart for the harmonic
coordinates of P, the base level k ≥ 4, four compressed phrases of the norm and the energy estimate, and "non-homothetic" in place of "inequivalent".

## Checks

`sh ci/check.sh --quick`, `ci/main_gate.sh` and `ci/check_us_spelling.py` ran by hand. Hosted checks: not run, since GitHub starts no job. No
Lean source changes, so no build ran. Neither proposition is machine-checked, and no lemma of Paper I was replayed.

## Advisor

Asked before the landing. Its points on the unread final head, the one-sided case, the earlier work on the evolution estimate and this record are met.

## Second round: Propositions C and D

The claims: a chosen family whose readings leave every prescribed derivative bound at each small positive time; a model of the source orbit that is
smooth and of no Gevrey class; and the scope of its transfer to the collapse data. The falsifiers: a label at which the correction cancels the wave; a second phase that
meets the event; a condition that is not open; a step that claims more than its proof.

Gemini Helium and Iceman read 9a1876f30. Nemotron Lightning and Gemini Neon high read b806fa15a. Both Gemini readings compared the text with the paper.

| # | Finding | Disposition |
|---|---|---|
| 1 | Step 1 counts the order n = 0, whose term does not depend on A, so an analytic family with large readings meets every condition (Gemini Helium) | Fixed in b806fa15a: 1 ≤ n < r |
| 2 | at a label where the amplitude is not transverse the correction has the size of the wave and can cancel it (Iceman, Gemini Helium) | Fixed in b806fa15a: the symbol of L in (H, K) has constant coefficients, so the leading constraint term vanishes at every label |
| 3 | R has order −1 on the vector source (Gemini Helium) | Fixed in b806fa15a |
| 4 | the supports were narrowed after the finite cover was taken (Gemini Helium) | Fixed in b806fa15a |
| 5 | the roots of the eikonal equation and the conjugate nodes are mixed (Iceman) | Fixed in b806fa15a |
| 6 | the norm and the remainder of the nonlinear step are unnamed (Iceman) | Fixed in b806fa15a |
| 7 | the block index grows toward the past (Gemini Helium) | Fixed in b806fa15a |
| 8 | the gain is undefined in Proposition D, and the opening names two statements (both) | Fixed in b806fa15a |
| 9 | the vanishing of the leading constraint term at every label needs a check (Nemotron) | Answered by the text: the symbol has constant coefficients (p. 47 of the paper), and the pair (φ, a) is fixed in (H, K) |
| 10 | the correction must be expanded as a wave, and R must be pseudolocal, or the loss of κ^(3/2) exceeds the gain (Gemini Neon) | Fixed in the commit that adds this section |
| 11 | the correction equation closes at level 4 first and then order by order (Gemini Neon) | Fixed there |
| 12 | λ_i ≥ 1, the factor one half, N ≥ 40, a bounded g (Gemini Neon) | Fixed there |
| 13 | the count of the blocks, and not Proposition D, gives the statement on the method of the paper (Gemini Neon) | Fixed there |
| 14 | new results that a record cites need Lean proofs (Codex, hosted round on PR 490) | Met for Proposition D: `lean/GororobaMath/Relativity/SourceOrbitGain.lean` proves it and the existence of its blocks. Boundary for Proposition C: its objects are the vacuum extensions of Theorem 7.2, which no prover library holds |
| 15 | docstrings of the module: the bounded derivatives, the sign of the series, the range of b and β, "contracted"; the logarithm for C ≤ 0 (Gemini Helium on cfaf50856, verdict proceed) | Fixed in the commit after it |

Four readings derived Step 4 and Proposition D and found them right. No local reader has read the text of findings 10 to 13 as it now stands. The Advisor
was asked and timed out, so its round is not run.

## Left open

- Whether the collapse development of Theorem A is of class G^s near a part of its horizon. The estimates of the paper do not show it, and Proposition D is a model.
- In the Gevrey families of Proposition B, readings that are analytic on the later side alone.
