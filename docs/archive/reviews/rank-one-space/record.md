# Review record: the rank-one lemma for spaces of linear maps

Pull request 411. Tier T3 (path under `lean/`). First head: 4e1feb2d. Resolved head before this record: a57680eb.

## Claims given to the readers

1. `LinearMap.forall_rank_le_one_iff` states the classical lemma, with its converse, for vector spaces of any dimension
   over any field.
2. `Matrix.forall_rank_le_one_iff` states it for matrices, with column `u` and row `v` of `vecMulVec u v`.
3. The docstrings describe the declarations as proved, and the proof covers the field of two elements.
4. The module duplicates no lemma of Mathlib v4.35.0 or of this library beyond the two-row case it names.
5. The quoted build, axiom, replay and quick-check results.

## Readers

| Seat | Reader | Commit read |
|---|---|---|
| Pair, first | agy, gemini-4-neon-low | 4e1feb2d |
| Pair, second | opencode-go/subq-savant-1.4-free, high | 4e1feb2d |

Both readers found claims 1 and 2 to hold by reading, with rows and columns in the stated order and the zero spaces covered.

## Findings and dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | both | The docstrings of `ker_le_ker_of_rank_add_le_one` name a rank bound on `f` that the theorem does not assume. | Fixed in 29e6e00b. |
| 2 | both | `[Finite m]` on `Matrix.forall_rank_le_one_iff` looks removable. | Fixed in 29e6e00b; the module builds without it from 5fb829b1 on, since 29e6e00b had one line over the length limit. |
| 3 | both | The maps form uses closure of `M` under addition alone, so it holds for additive subgroups. | Boundary: the statement keeps `Submodule`, the classical form; the docstring of `common_range_or_common_ker` names the property used (29e6e00b). The generalized form was not built. |
| 4 | agy | The cross-library scan for repeated names did not run. | Fixed: `lean/audit/RepeatedNames.lean` on 2f04e84a reports the one accepted repetition alone. |
| 5 | agy | Absence of a Mathlib duplicate is unverified on the reader's host. | Boundary: a search of the pinned Mathlib sources by declaration name found none; a restatement under another name stays possible. |
| 6 | opencode | The quick gate runs no Lean. | Boundary: true. The build, axiom, replay and repeated-name results come from separate runs on 2f04e84a. |
| 7 | opencode | `Tower.common_column_or_row` is a shortened name. | Fixed in b7a8f505. |
| 8 | both | The lemma fails over a domain that is not a field: over the integers, `φ = 2 id` and `f = id` (agy); the ideal `(2, x)` of `ℤ[x]` (opencode). | Boundary: outside the statement, which takes a field. |
| 9 | both | Over a division ring the maps form needs an additive-subgroup statement and a reordered product. | Boundary: not built. |

## Second pass

The owner chose two further readers for the resolved head. Both read 2f04e84a with the dispositions above, and both confirmed each fixed row.

| Seat | Reader |
|---|---|
| Further | opencode-go/subq-savant-1.4-free, high |
| Further | vibe, zai-glm-5-3-flash-vibe-free, high |

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 10 | both | "Matrices of any finite size" understates the theorem, which takes any index type of rows. | Fixed in a57680eb. |
| 11 | vibe | `f ≠ 0` in the key step is superfluous. | Refuted: at `f = 0` and `g = id` on ℚ the other hypotheses hold and `ker f ≤ ker g` fails; Lean checks this example. |
| 12 | opencode | The comment "so `f u` does" ends without its object. | Boundary: it refers to "lie on the line of `g v`" in the same sentence. |
| 13 | opencode | The common line is zero when every map is zero. | Boundary: the statement gives `∃ w`, and `w = 0` is allowed. |
| 14 | both | The maps form holds for additive subgroups. | Boundary: row 3. |

## Checks on 2f04e84a

- `lake build --wfail GororobaMath AxiomAudit`: exit 0, 9,523 jobs.
- `#audit_axioms`: 8 declarations, 0 outside `propext`, `Classical.choice`, `Quot.sound`.
- `ci/replay_modules.lean`: PASS.
- `sh ci/check.sh --quick`: passed. `sh ci/check.sh` in full: not run.
- a57680eb changes one docstring line; `lake build --wfail` of the module passes there.
