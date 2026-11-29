# Justifications: gororoba-math PR 164 review round 1

Reviewers: codex gpt-daybreak-blue at high effort (codex.md) and agy gemini-4-neon-low (agy-neon-low.md), one brief (brief.md), head 862c2860b. Both confirm claims 1 to 4 as proved and the general entry formula as new; both raise the same top finding.

| Finding | Source | Disposition |
|---|---|---|
| The module docstring reads the ring-valued sum of squares as a Frobenius norm and infers "anticommute iff not a zero divisor" over every ring; over ZMod 2 every entry vanishes while aligned pairs still give a kernel (TwoTerm.lean:168, alignedPairCount 4 1 10 = 4) | codex 1, agy 1 | Fixed: the docstring states the identity as a sum of squared entries over every such ring, and the norm and kernel reading over ℝ only, naming the right factor x with (e i + e j) * x = 0 and the ZMod 2 failure. |
| "the norm is 4 * 2 ^ k" at i = 0 needs a characteristic assumption and the word "squared" | codex 1, agy 1 | Fixed: stated over ℝ as "the sum is 4 * 2 ^ k". |
| `e_mul_e_mul_e_signed` is less general than its proof and has an ambiguous public home | codex 2, agy 2 | Fixed: the lemma is private; it supports `anticommEntry_eq` only. |
| `repr_signed` duplicates an inline helper of TwoTermGramMoment.lean | codex 3, agy 3 | Boundary: the helper is a seven-line private coordinate lemma; promoting it would edit the merged TwoTermGramMoment.lean for no new statement. |
| Hypotheses i ≠ 0, j ≠ 0 are sufficient, not individually minimal (both zero also works) | codex claim 3, agy claim 3 | Boundary: the both-zero case is the operand 2 e 0, outside the two-term family the module describes; the hypotheses match the docstring. |
| Novelty: AnticommutingAssociator.lean already identifies the operator as minus a sum of associators, and TwoTermGramMoment.lean carries the same scalar 8N as the Gram excess | codex novelty | Recorded in the PR body: the contribution is the entrywise formula and its all-level count. |
