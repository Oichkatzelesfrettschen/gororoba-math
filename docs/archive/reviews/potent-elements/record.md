# Review record: counts of k-potents and commutator eigenvectors

GLM 5.3 (reasoning high) and Mistral 5 Flash (reasoning max) read commit 7b5b275f7 with one brief of five claims. Both
enumerated the counts at small fields with programs of their own and searched for counterexamples to the nilpotency bound.

| Finding | Reader | Verdict | Action |
|---|---|---|---|
| The bound 3 is shown sharp at k = 3 alone | GLM | survives | `exists_sq_ne_zero` covers every odd k |
| No theorem names the possible eigenvalues | GLM, Mistral | survives | `exists_root_pair` |
| The docstring of the ideal lemma names an inner step | Mistral | survives | the docstring names the conclusion |
| "Inside the unit circle" describes points on the circle | Mistral | survives | reworded |
| The complex numbers could be any field of characteristic 0 | Mistral | boundary: stated over the complex numbers; both readers have counterexamples in positive characteristic | none |
| The case of characteristic 2 of x (x x) = x is unstated | Mistral | boundary: the module takes 2 != 0 | none |
| Both hypotheses k >= 2 and c != 0 are needed | GLM, Mistral | holds, with counterexamples | none |
| No source known for the bound N^3 = 0 | both | one web search each | the crosswalk keeps its wording |

Iceman, a free OpenCode Go model, read commit 9bef2745f with these dispositions; the paid row ahead of it was closed by its
allowance. It enumerated every statement of PotentCounts at q = 3, 5, 7 and n = 2 and at q = 3, n = 3.

| Finding | Reader | Verdict | Action |
|---|---|---|---|
| The crosswalk row sets the published count 2p² + 2p + 1 beside `card_nonscalar_tripotents`, which counts another set | Iceman | survives | the row relates the two counts |
| `leftPow_eq_self_iff_dvd` needs its exclusion of scalars | Iceman | holds, and the statement says so | none |
| `exists_sq_ne_zero` also covers k = 1 | Iceman | holds; harmless | none |
| Conjecture: the count for general k is the sum of `card_re_norm` over the quadratics that divide X^k - X, scalars apart | Iceman | follows from the two theorems, the scalars of each fiber removed; not formalized | open row of the work ledger |

## Closed count (PotentCountClosed)

DeepSeek V4.1 Flash (reasoning high) and GLM 5.3 (reasoning high) read commit 9ab0ac1d9 with one brief of five claims. Each enumerated the
same 40 cases, q = 3, 5, 7, 9 at n = 2 and q = 3 at n = 3 with m = 2 to 9, and all agree with the theorem. The fixes came after
both readings; the Advisor read the resolved text, and no further local reader saw it.

| Finding | Reader | Verdict | Action |
|---|---|---|---|
| `card_pow_eq_one` proves again what `IsCyclic.card_powMonoidHom_ker` of Mathlib states | both | survives | the lemma is now its corollary |
| X^m - X != 0 has a Mathlib lemma | DeepSeek | survives | `X_pow_sub_X_ne_zero` |
| The module text omits 2 != 0 and gives no reason for m >= 2 | both | survives: at m = 1 the polynomial is 0 and every quadratic divides it | the text says both |
| The module text does not name the main theorem | GLM | survives | a section names it |
| The namespace PotentCount differs from the neighbors, which use Tower | both | kept: these lemmas are about polynomials over a field and name no element of the tower | none |
