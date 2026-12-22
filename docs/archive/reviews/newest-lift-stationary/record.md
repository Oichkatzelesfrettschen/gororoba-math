# Review record: the stationary lift of the normalized Gram moment

Pull request 393 of gororoba-math, branch `lean/newest-lift-stationary`. Tier T3 (a path under `lean/`, over 300 lines), read
by `workspace/review_tier.py`.

Readers: `agy` on gemini-4-neon-low and the free `opencode-go/subq-savant-1.4-free` at high effort, one brief (`brief.md`),
head 8fcf14d84; then the Advisor. The owner declined a further reader through the question tool.

## agy, head 8fcf14d84

| # | Finding | Disposition |
|---|---|---|
| 1 | "at every level" hides that the hypotheses are empty in dimensions 2, 4 and 8. | Fixed in c9ea5eea2: the docstring and the claims row state the range, and `exists_stationary` proves that a stationary point with `R` above the dimension exists in every dimension from 16 on. |
| 2 | "The associator vanishes on that span" rests on local steps. | Fixed in c9ea5eea2: `Perp.associator_span`. |
| 3 | `assoc` duplicates `CayleyDickson.associator`. | Fixed in c9ea5eea2: the module uses the library definition. |
| 4 | `sum_dot_mul_dot_assoc` proves `map_eq_sum_dot_e_smul` again. | Fixed in c9ea5eea2: the module uses the library theorem. |

## Savant, head 8fcf14d84

| # | Finding | Disposition |
|---|---|---|
| 1 | The same empty range. | Fixed with agy 1. |
| 2 | The prior-work note leaves open which multiplicity belongs to `a` and which to the pair. | Fixed in c9ea5eea2: four times for `a`, eight times for the pair. Part (b) of Corollary 6.5 (arXiv 0905.2987v1) counts eight for the pair, plus the multiplicity of the eigenvalue 1/2 of `a`. |
| 3 | The `Tower.sign` sentence of the claims row is a fact about the tooling. | Boundary: the sentence is context that another row of the ledger also carries. |
| 4 | `cs` and `gramEnd_add_cs` arrive through transitive imports. | Fixed in c9ea5eea2: direct import of `GramEigenspaceQuaternion`. |

## Prior work

- Corollary 6.5 of Biss, Christensen, Dugger and Isaksen gives the spectrum of the lifted operator, and the value identity
  `R (x, J x) = 4 R x - 8` follows by squaring and summing.
- The stationarity of the lift and the curvature signs were searched for in that paper (Sections 6 to 9 read), by text
  search in the Cayley-Dickson transcriptions of the two documents repositories, and in OpenAlex with two queries (one hit,
  Pixton, "Alternators in the Cayley-Dickson algebras", doi 10.1515/forum.2009.042, abstract read, full text not held). None
  states them. zbMATH answered one of five queries, so the search is bounded by these sources.

## Advisor, head 0af3fa16f

| # | Point | Disposition |
|---|---|---|
| 1 | The witness of `exists_stationary` is a maximizer without a direction of positive curvature, so the hypotheses of `lift_saddle` stay without a witness, while the text reads as if they had one. | Fixed: `exists_saddle` proves that a stationary point with both curvature signs exists in every dimension from 32 on, through `Perp.stationary_double` and `Perp.curvature_double`; the docstring, the claims row and this record separate the two statements. In dimension 16 `Sedenion.stationary_values` leaves only the least and the greatest value. |
| 2 | The record quoted the paper from a private transcription. | Fixed: paraphrase with the arXiv number. |
| 3 | The root import is checked by the hosted build alone. | Open until the `build` job of the final head passes; the merge waits for it. |
| 4 | The predictions and the numerical checks lived outside the repository. | Fixed: next section. |
| 5 | Pixton's paper is not held. | Boundary for this repository: an acquisition row of the work pool of gororoba-infrastructure. |

## Numerical checks before the proof

Double precision, `cd_core.cd_sign` of gororoba-quantum, pairs drawn by NumPy's default generator with seed 757. `F` is the
moment, `J` the newest unit of the algebra `A_n` and `V` the complement of `1` and `J` in it. P1 to P6 were written before
their run at n = 3, 4, 5.

| # | Prediction | Result |
|---|---|---|
| P1 | `(p, q) -> (J p, J q)` keeps `F` on `V x V`. | Holds to about 1e-12. |
| P2 | `(p, q) -> (-J q, J p)` keeps `F`, fixes `(x, J x)` and negates `(h, -J h)`. | Holds to about 1e-12. |
| P3 | `F (p + s J, q + t J) = F (p - s J, q - t J)` on `V x V`. | Holds to about 1e-12. |
| P4 | `F (x, J x) = 16 F x - 32 \|x\| ^ 4`. | Holds to about 1e-12. |
| P5 | Control: P1 with a unit `e_1` in place of `J` fails for n >= 4. | Missed: it fails at n = 5 and holds at n = 4. |
| P6 | The derivative of `F` at `(x, J x)` along `(J, 0)` and `(0, J)` is zero. | Holds to about 1e-12. |

A second run at n = 3 to 6 tested the associator formula, its orthogonality to `1, J, x, J x, x e, J (x e)` and the transverse
cancellation; each held. One prediction of that run, the transverse cancellation for each `e` alone, missed: it holds for
`e` off the span of `1, J, x, J x` and for the sum over a basis, which is the form `Perp.variation_transverse` proves.
