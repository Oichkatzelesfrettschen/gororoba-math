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
