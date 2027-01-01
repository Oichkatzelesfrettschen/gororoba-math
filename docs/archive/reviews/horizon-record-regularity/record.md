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

## Left open

- Whether the collapse development of Theorem A can be of class G^s near a part of its horizon.
- Records that equal their Taylor series on the later side alone while the past reading has no holomorphic extension about the crossing.
