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
| last | Advisor | advisor tool | 4f74d1554 | 1 blocking check, 2 further items; see "Advisor" |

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
| structure lead, G2, V2 | opencode, grok, vibe | the proof shows that s has only real roots, at most -w_h^2, and no theorem says so | Fixed in 0cd52cfaf: `exists_charpoly_eq`, `exists_charpoly_of_stable` and `exists_charpoly_compression` state it |
| V1, G2 | vibe, grok | the splitting T = D + c J, D the compression of w less its doubling-unit part, is a step of a proof and no theorem | Not adopted: the statement stays a step of `exists_charpoly_of_stable`. A citation of this module covers the law, the root bound and the coefficient clause, and not the splitting |
| V2 | vibe | deg s = dim ker / 4 is unstated | Not added: it follows from the stated equation by `natDegree_expand` |
| V3 | vibe | "coordinate inner product" and "trace form" name one function | Fixed in 0cd52cfaf |

## Advisor

The Advisor confirmed the statements and the dispositions. Its blocking item: the head that merges `main` had passed the
quick checks alone. The build, the audit and the replay then ran on that head (below). Its other items, the disposition
of V1 and the labels of this record, are applied above.

## Hosted Codex round

One round, on 5058194ec, with one finding: this record had replaced the record of pull request 369 at
`docs/archive/reviews/kernel-compression/`. That file is restored to its bytes on `main`, and this record has its own
directory.

## Checks on 4f74d1554

This commit holds the merge of `main` at 6e7b0a506; later commits of the branch change this record alone. Lean 4.38.0-rc2:
`lake build --wfail GororobaMath`; `#audit_axioms` over the 33 declarations of the module (`propext`,
`Classical.choice`, `Quot.sound`), with the known-bad fixture rejected; kernel replay of the module;
`sh ci/check.sh --quick`. Each passes. The full Lean gate is not run.
