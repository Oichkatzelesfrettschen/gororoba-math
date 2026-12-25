# Review record: the least number of basis indices of a regular Stiefel element

Change: `StiefelEveryDimension.lean` and `StiefelSupport.lean` under `lean/GororobaMath/CayleyDickson/`, two root
imports and three rows of `ci/claims/ledger.tsv`.

## Verdict of the proofs

At `4b558e475`: `lake build --wfail` of both modules, the root and `AxiomAudit` exits 0; `#audit_axioms` reports 82 and
54 declarations with 0 outside the allow list; `ci/replay_modules.lean` passes both modules; `audit/RepeatedNames.lean`
reports the accepted repetition alone. Later commits of the pull request change no Lean file.

## Findings

| Reader | Read | Finding | Disposition |
|---|---|---|---|
| Statement review (Claude Opus) | `10f828324` | No theorem states that five indices suffice | accepted: `exists_stiefel_regular_card_le_five` and `isLeast_card_stiefel_regular` |
| same | same | The zero-divisor theorems admit `p = q = 0` while the text says equal norm | accepted: the module text states both |
| same | same | The annihilators stand on the right alone | accepted: the module text names `Tower.mul_eq_zero_rev` |
| same | same | The text names one annihilator where the proof uses another for `a = 0` or `b = 0` | accepted: the case is named |
| Exact recomputation (Claude Sonnet, own product) | `10f828324` | 2,100 elements on at most four indices, dimensions 16 to 128: all singular modulo two primes; the five-index element has full rank in dimensions 64, 128, 256 | agrees with the theorems |
| same | same | Most random elements on five indices are zero divisors | accepted: the pull request says that the statement is one of existence |
| Advisor | `3605f6a6a` | Confirm that `stiefel_zero_divisor_real` covers every real element of dimension 32 before its row reads `proved` | confirmed: it quantifies over every pure orthogonal pair of equal norm |
| same | same | Keep the statement on index groups of order 16 apart from the proved ones | the ledger row reads `partial` |
| same | same | `exists_perp_orthogonal` holds a `simp` before `omega` | open: repaired with the next change of the module, since it needs a new verdict |

## Not run

The external reader pair, the hosted Codex round, and `sh ci/check.sh` over the whole library. The owner suspended gates
for the window of this change on 2026-12-25 UTC.
