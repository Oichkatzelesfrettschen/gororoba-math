# Review record: the stationary lift of the normalized Gram moment

Pull request 393 of gororoba-math, branch `lean/newest-lift-stationary`. Tier T3 (a path under `lean/`, over 300 lines), read
by `workspace/review_tier.py`.

Readers: `agy` on gemini-4-neon-low and the free `opencode-go/subq-savant-1.4-free` at high effort, one brief (`brief.md`),
head 8fcf14d84; then the Advisor. The owner declined a further reader through the question tool.

## agy, head 8fcf14d84

| # | Finding | Disposition |
|---|---|---|
| 1 | "at every level" hides that the hypotheses are empty in dimensions 2, 4 and 8. | Fixed in c9ea5eea2: the docstring and the claims row state the range, and `exists_stationary` proves that the hypotheses hold in every dimension from 16 on. |
| 2 | "The associator vanishes on that span" rests on local steps. | Fixed in c9ea5eea2: `Perp.associator_span`. |
| 3 | `assoc` duplicates `CayleyDickson.associator`. | Fixed in c9ea5eea2: the module uses the library definition. |
| 4 | `sum_dot_mul_dot_assoc` proves `map_eq_sum_dot_e_smul` again. | Fixed in c9ea5eea2: the module uses the library theorem. |

## Savant, head 8fcf14d84

| # | Finding | Disposition |
|---|---|---|
| 1 | The same empty range. | Fixed with agy 1. |
| 2 | The prior-work note leaves open which multiplicity belongs to `a` and which to the pair. | Fixed in c9ea5eea2: four times for `a`, eight times for the pair. Corollary 6.5(b) of arXiv 0905.2987v1 reads "the multiplicity of 1 is equal to 8 + dim Eig 1/2 (a)". |
| 3 | The `Tower.sign` sentence of the claims row is a fact about the tooling. | Boundary: the sentence is context that another row of the ledger also carries. |
| 4 | `cs` and `gramEnd_add_cs` arrive through transitive imports. | Fixed in c9ea5eea2: direct import of `GramEigenspaceQuaternion`. |

## Prior work

- Corollary 6.5 of Biss, Christensen, Dugger and Isaksen gives the spectrum of the lifted operator, and the value identity
  `R (x, J x) = 4 R x - 8` follows by squaring and summing.
- The stationarity of the lift and the curvature signs were searched for in that paper (Sections 6 to 9 read), by text
  search in the Cayley-Dickson transcriptions of the two documents repositories, and in OpenAlex with two queries (one hit,
  Pixton, "Alternators in the Cayley-Dickson algebras", doi 10.1515/forum.2009.042, abstract read, full text not held). None
  states them. zbMATH answered one of five queries, so the search is bounded by these sources.

