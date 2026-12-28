# Findings pin at gororoba-quantum 7212ebfb5

`QUANTUM_FINDINGS` of `ci/claims/expected_sources.py` moves from 462401067 to 7212ebfb5, the merge of gororoba-quantum
pull request 1425 and the newest merge that changes `docs/evidence/a5-exceptional-fibers/ledger.tsv`. The source gains
A5-771 to A5-774 and A5-781 to A5-793 (it holds no A5-775 to A5-780), 761 rows in all, and the 744 earlier rows keep
their line numbers.

## Placements of the new rows

The readings are of the declaration statements. A Lean or Rocq build did not run.

| Row | Placement | Status | Declarations | Reason |
|---|---|---|---|---|
| A5-771 | none | no-proof-owed | - | superseded in the findings ledger by A5-773 |
| A5-772 | lean | owed | - | every-level width and rank law; the search for width, bond and cut-rank names found no declaration |
| A5-773 | lean | partial | `exists_charpoly_compression`, `four_dvd_finrank_ker_mulLeft_of_ne_zero`, `KernelCompression.four_dvd_finrank_eigenspace`, `KernelCompression.exists_charpoly_eq`, `doublyPure_of_mk_mul_eq_zero`, `turn_twice`, `anticommute` | compression law proved over the reals; the root formula and the w_h-independence of the discriminant are a written argument |
| A5-774 | rocq | owed | - | squarefreeness at listed points of A_5 |
| A5-781 | rocq | owed | - | exact ranks and limits at one point of A_5 |
| A5-782 | rocq | owed | - | exact second-order ranks and limits at the same point |
| A5-783 | rocq | partial | `sign_row_append`, `commutation_delta` | the recursion is stated in Rocq; the unrolled form and the gate count are not |
| A5-784 | rocq | owed | - | exact Gaussian-rational computation on one slice |
| A5-785 | none | no-proof-owed | - | method row |
| A5-786 | lean | partial | `finrank_ker_mulLeft_low_low`, `finrank_ker_mulLeft_low_high`, `finrank_ker_mulLeft_low_unit`, `eight_dvd_finrank_ker_mulLeft_low_e`, `finrank_ker_mulLeft_low_unit_mod_eight` | three values and divisibility by 8 proved; at unit norm of p the nullity is 4 modulo 8 for q = e_h; box zeros, signs and the listed values at unit norm are open |
| A5-787 | rocq | owed | - | two named points of A_6 |
| A5-788 | rocq | owed | - | relative-invariant argument over twelve representatives of A_5 |
| A5-789 | lean | owed | - | criterion at nullity 8 over every level |
| A5-790 | rocq | owed | - | census of the four-term points of A_6 |
| A5-791 | lean | partial | `mul_star_eq_dot`, `mul_star_mul_unit_eq_zero`, `two_mul_finrank_ker_mulLeft_of_dot_self_eq_zero`, `Koebisu.polynomial_identity` | forced kernel vectors, levels up to 3 and det L_x at level 5 proved; generic values and sheaf open |
| A5-792 | lean | partial | `card_leftPow_eq_self`, `card_nonscalar_re_norm`, `mul_mul_self_eq_self_iff`, `card_nonscalar_tripotents`, `card_nontrivial_idempotents_odd` | count proved as a sum for every exponent, and at k = 3 as three times the nontrivial idempotents outside the scalars |
| A5-793 | rocq | owed | - | ranks of six fixed derivations |

## Older rows that change at the pin

| Rows | Change in the source | Ledger |
|---|---|---|
| A5-381, A5-383, A5-385, A5-396 | basis and evidence cite registered sources | unchanged: claim and status cells are the same |
| A5-394 | basis, evidence and falsifier name the Mimura-Nishimoto cell structure and the registered sources | unchanged: claim and status cells are the same |

The five rows were read against their ledger rows; the digests of `ci/claims/expected-sources.tsv` cover whole lines and
change with them.

## Checks

- `ci/claims/expected_sources.py --write`, then the check: at this pin move 1574 listed sources match the commits of gororoba-open and
  gororoba-quantum (1557 before the move).
- `ci/check_claims_ledger.py`: 1574 rows match the library and the Rocq trees at this pin move; later placements add to the count.
- `ci/claims/test_cited_as_proved.py`: every test passes.
- The rows under the clause "the source does not assert the claim" number 213.
