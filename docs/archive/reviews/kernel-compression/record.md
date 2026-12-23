# Review record: characteristic polynomial of a compression to a kernel

Pull request 419, tier T3: `lean/GororobaMath/CayleyDickson/KernelCompression.lean` and one row of
`docs/literature-crosswalk.md`. Raw reports stay in ignored files.

| Pass | Reader | Model | Commit read | Outcome |
|---|---|---|---|---|
| pair, first | agy | gemini-4-neon-low | cf1be1299 | 2 findings |
| pair, second | opencode | opencode-go/subq-savant-1.4-free#high | cf1be1299 | 6 findings, 3 structure leads |
| later | NVIDIA | nvidia-api/auto | none | two attempts at acd889d00 and c5fade7e2, no report: the largest model dropped the connection and three others reached their output limit |
| later | grok | grok-4.7 high | acd889d00 | 1 finding, 1 structure lead |
| later | vibe | mistral-5-0-flash | c5fade7e2 | 2 structure findings, 1 nit |
| delta | agy | gemini-4-neon-low | 0cd52cfaf | no finding |

## Findings and dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| A1, S3 | agy, opencode | the matrix, product and square-root lemmas are stated over the reals, and y != 0 is assumed; the proofs need less | Fixed in acd889d00: a commutative ring, any exponent, a field with 2 != 0, and every y |
| A2 | agy | the module names no convention | Fixed in acd889d00 |
| S1 | opencode | no search backs the absence of these lemmas from Mathlib | Checked by name search at the pinned commit (charpoly with sq, pow, mul_self or expand; coefficient membership with sq or pow): no equivalent lemma. A name search can miss one |
| S2 | opencode | at levels 2 and 3 a nonzero y has zero kernel, so the law is trivial there | Fixed in acd889d00: the module docstring says so |
| S4, S5 | opencode | a circular docstring; the crosswalk row omits the coefficient clause | Fixed in acd889d00 |
| S6 | opencode | statement 9 and row A5-773 of gororoba-quantum cannot be read from this checkout | Refuted: both stand on the main branch of gororoba-quantum; vibe fetched them there |
| G1 | grok | the docstring of `four_dvd_finrank_eigenspace` omits its hypotheses and is false as a bare sentence | Fixed in c5fade7e2 |
| S7, G2, V2 | opencode, grok, vibe | the proof shows that s has only real roots, at most -w_h^2, and no theorem says so | Fixed in 0cd52cfaf: `exists_charpoly_eq`, `exists_charpoly_of_stable` and `exists_charpoly_compression` state it |
| V1, G2 | vibe, grok | the splitting T = D + c J, D the compression of w less its doubling-unit part, is a step of a proof and no theorem | Open: no consumer needs the splitting apart from the law; it stays a step of `exists_charpoly_of_stable` |
| V2 | vibe | deg s = dim ker / 4 is unstated | Not added: it follows from the stated equation by `natDegree_expand` |
| V3 | vibe | "coordinate inner product" and "trace form" name one function | Fixed in 0cd52cfaf |

## Checks on 0cd52cfaf

Lean 4.38.0-rc2: `lake build --wfail` of the module and of `GororobaMath`; `#audit_axioms` over 33 declarations
(`propext`, `Classical.choice`, `Quot.sound`); kernel replay of the module; `sh ci/check.sh --quick`. Each passes. The
full Lean gate is not run on this commit.
