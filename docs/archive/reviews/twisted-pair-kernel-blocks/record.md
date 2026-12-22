# The kernel of a pure pair in two blocks: review record

The branch adds `rocq/quantum/CdSplitKernelBlocks.v` and `lean/GororobaMath/CayleyDickson/TwistedTwoTermNullity.lean` with two claims
rows. The rules of `workspace/review_tier.py` read tier T3. Both readers read commit 59ef21786 from one brief.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | report, 1 finding; it checked the ranks with its own matrices |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | report, the same finding; its shell was denied, so it checked by reading and by hand |

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy (medium), Savant (minor) | the header of `CdSplitKernelBlocks.v` cites `SplitKernelBlocks.lean`, which this tree does not hold | Settled by the merge order: PR 396 merged as 5c1fc3469, this branch holds that merge, and the cited file and `Tower.finrank_ker_mulLeft_mk_eq_add` stand in the tree |
| 2 | Savant (note) | the sentence says "over a field" beside a theorem over any ring of the functor | Kept: it describes the Lean theorem, which is stated over a field |

## Further readers and the Advisor

The owner was offered further readers on 419d98680 and chose none (2026-12-22). The Advisor read that head with the dispositions above
and overturned none. It asked for a fresh build gate after the merge of `main`, since the repeated-name scan of PR 396 then covers
`TwistedTwoTermNullity.lean`.

## Validation

- `rocq compile` and `rocq check` on `CdSplitKernelBlocks.v`: exit 0, closed under the global context.
- `lake env lean` on `TwistedTwoTermNullity.lean`: exit 0; axioms propext, Classical.choice, Quot.sound.
- `sh ci/check.sh --build` on the compute workstation at 48669e9d7: exit 0, 20,145 declarations, 0 outside the axiom allow list;
  `leanchecker` on `TwistedTwoTermNullity`: exit 0. The full Lean gate: not run.
