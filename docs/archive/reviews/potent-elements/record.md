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
