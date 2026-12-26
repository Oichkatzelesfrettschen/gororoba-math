# Review of basis index keys and the four-coordinate section

The [brief](brief.md) covers the [guide](../../../cayley-dickson-sections.md),
the [integer checker](../../../check_cayley_dickson_sections.py),
the two Lean modules and their library imports. All reviewers receive
public material. The owner authorized external review and publication.

## Independent checks

Before reading external reports, the acting Codex session checked
`2a93399c` for the active range, two isolated indices, trace, Gram
interpolation bounds, origin and limits of the spectral claim.
The preliminary check accepted the overlap identity but missed the
distinction between keys of planes and keys of basis indices.
The acting session reconciles the reports directly with the sources.

## Gemini 4 Neon high

The Google reviewer read `2a93399c` under the existing plan.
All seven findings have corrections in `ca58aaae`.

| Finding | Disposition and evidence |
|---|---|
| Off-diagonal terms | Fixed in ca58aaae. Expanding the upper triangle gives two terms in blocks 0 and 3. Blocks 1 and 2 have four signed monomials from twice the products ab, ad, bc and cd. The scalar statement of `gram_radius` holds unchanged. |
| Plane rows versus basis indices | Fixed in ca58aaae. Every permutation preserves the plane overlap matrix. The 336 products give six keys per active index and four per plane. Theorem `participation_from_keys` compares the closed index lists. The 21 edges in each half occur 16 times each and the 42 crossing edges occur 32 times each. |
| Mutations invisible to Gram spectra | Fixed in ca58aaae. The checker compares all 1,280 basis entries with the sign recursion before using the spectra. It tests the opposite convention at one pair, a changed table sign, and three alterations to labeled incidence. Simultaneous changes to the two reference algorithms remain outside the comparison. |
| Characteristic two | Fixed in ca58aaae. The tuple (1,1,0,0) in the binary field separates G = 0 from Δ = 0 on Q = 0. The field theorem `vesica` assumes 4 ≠ 0. |
| Polarity | Fixed in ca58aaae. The labeled spectrum uses the bit pairing. The singular values determine the bipartite spectrum under independent permutations. |
| Convention and scope | Fixed in ca58aaae. Both modules give the product and index order. Lean proves the finite predicates and polynomial identities. The bridge to tower multiplication uses separate computations. |
| Section and limit statements | Fixed in ca58aaae. The guide restricts the summary to unit inputs, includes (2,1,1,0) on one sphere and states the normalized seventh trace and strict tail bound. |

## Checks of the corrections

Lean 4.38.0-rc2 builds both modules with warnings fatal and replays both
in the kernel. The 17 theorem reports cite only subsets of `propext`,
`Classical.choice` and `Quot.sound`. The guide lists the replay commands.
The checker passes with warnings fatal in ordinary and optimized modes.

A separate elimination check used column j with entries at i XOR j
equal to coefficient i times `census.sign(32, i, j)`. Rational elimination
of these columns on all tuples in {−2,−1,0,1,2}⁴ gave the following counts.

| Nullity | 0 | 4 | 8 | 12 | 16 | 32 |
|---|---:|---:|---:|---:|---:|---:|
| Tuples | 368 | 144 | 32 | 64 | 16 | 1 |

The single tuple of nullity 32 is the origin. The other 624 agree with
four times the number of vanishing factors among Q and the four forms.
The finite check supplements the interpolation argument.

## DeepSeek V4.1 Flash high

The paid OpenCode Go route stopped at its weekly allowance gate.
OpenCode Zen listed zero input and output prices for
`deepseek-v4.1-flash-free`. The reviewer read `ca58aaae`, checked
the [brief](brief.md) and all seven dispositions, and recommended
proceeding. The run recorded zero dollars. The stream omitted some
token counts, so the record makes no total token claim.

| Finding | Disposition and evidence |
|---|---|
| Name the intersection explicitly | Fixed in c8372667. The guide identifies Q = G = 0 on the unit sphere. |
| External references | Boundary: the reader worked offline. The guide distinguishes the external sources and the repository evidence and makes no priority claim. |
| Independent product agreement | Boundary: comparison of the two Python algorithms gives finite evidence. The Lean modules prove no equivalence to the product in a second proof assistant. |
| Mutation coverage | Boundary: the guide names five targeted mutations. An exhaustive mutation claim would exceed those tests. |

## Reconciliation

The acting session accepts the seven corrections and the clarification.
The second reader checked the polynomial formulas by integer expansion
and the two Lean files by direct compilation. The separate kernel replay
covers the same Lean sources. The only change from `ca58aaae` to
`c8372667` names the common locus in the guide. Neither the section nor
its fixed embeddings determine the unrestricted limiting measure.
The repository's quick checks and hosted review govern the merge.
