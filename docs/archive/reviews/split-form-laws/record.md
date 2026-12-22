# Laws of split forms: review record

The branch adds `MutationSplitForm.lean`, `LowIndexSpan.lean` and `LeftMulPolarization.lean` and extends the claims row of
A5-684. The rules of `workspace/review_tier.py` read tier T3 (Lean sources). Both readers read the three modules as
committed in fac32c593 with the ledger row beside them; the merge of the branch of PR 396 during their run left the three
modules unchanged.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | report, 2 findings; it recomputed the counterexample over `F_5` |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | report, 3 findings and 1 note; its shell was denied, so it checked by reading and by hand |

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy, Savant | the header of `LowIndexSpan.lean` names the quaternion subalgebra without `k ≥ 2` and the span without the case `j ≥ k` | Fixed in 893029fbc |
| 2 | agy, Savant | the claims row and the header of `MutationSplitForm.lean` omit "without zero divisors" and `2 ≠ 0`; over `ℤ/10` with `I = 3` the mutation at `t = 6` vanishes | Fixed in 893029fbc |
| 3 | Savant | the header of `LeftMulPolarization.lean` gives a scalar where an element stands | Fixed in 893029fbc, with the library theorem named |
| 4 | Savant | `mul_mem_lowSpan` specializes `mul_mem_span_of_basis` of `Artin.lean` and repeats its induction | Fixed in 893029fbc: it applies that lemma |

The owner chose no further readers (2026-12-22), and the Advisor read b09d577f3 with these dispositions and overturned none.
