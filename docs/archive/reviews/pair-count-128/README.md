# Review record: the 128D pair count

| Reader | Head | Verdict |
|---|---|---|
| agy, tier T3 | bd5d3c8f1 | accept |
| opencode iceman-contributor-free (`auto-t3`) | 2934cfd7c | revise |
| Advisor | a0ea5eb | accept |
| hosted Codex round | a0ea5eb | no finding |

| Finding | Reader | Disposition |
|---|---|---|
| The comment on `singular_pairs_spec` names fewer levels than the theorem covers | agy | fixed: every level |
| The ledger's proof list leaves out `In_index_pairs`, which ties the counted list to the pairs of the claim | agy, Advisor | fixed: added; `operand_nonzero` follows from `scaled_operand_nonzero` at scale 1 |
| `integer_signed_zero_divisors` evaluates the two lists again | agy | no change: about 9 s of kernel time |
| "Identity conjugation" reads as a hypothesis on the whole tower | iceman | fixed: the comment and the ledger note name the base ring, level 0 |
| Every-level lemmas stand in Rocq without a Lean partner | iceman | no change: `docs/statements-and-proofs.md` places a helper lemma where its result is, and the result is the count at 128D; agy reads the rule the same way |
| `_RocqProject` lists the module before one that it imports | iceman | no change: the list is not ordered by dependency, and the build computes the order |

The hosted `rocq-changed` job compiled and checked the module on a0ea5eb (run 52033001578, by dispatch, since the job skips on a pull request).
