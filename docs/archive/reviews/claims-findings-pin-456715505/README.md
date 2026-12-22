# Review record: findings pin move to gororoba-quantum 456715505

The findings pin moves from gororoba-quantum 6236ed9e8 to 456715505, the newest merge that changes the findings ledger. The
source gains A5-763 to A5-770, and every row of the source at the pin has to be listed, so all eight are placed. Fourteen
older rows change; four of them change what their ledger row says.

## Placements of the new rows

| Row | Placement | Status | Reason |
|---|---|---|---|
| A5-763 | lean | partial | the counts hold at the parameter vector (-1, ..., -1) by the two theorems of OddFieldCounts.lean; the other vectors, the isotropic lines and n = 1 are open |
| A5-764 | lean | partial | the kernel dimension, its independence of ring and sign, and the counts at D = 16 and 32 are proved; the Gram spectrum and the rank over F_2 are open |
| A5-765 | lean | partial | the identity, and the nilpotent statement for iterated squares, are proved for one sign table, that of the tower; the arbitrary table is open |
| A5-766 | lean | proved | the three theorems of SplitNullCone.lean state both halves of the exact rule and the bound at every level |
| A5-767 | lean | partial | the split into two blocks and the rank of a skew matrix with a border off its kernel complement are proved; the matrix of a block and a border inside the image are open |
| A5-768 | rocq | owed | a finite list of integer matrix identities at A_4 and A_5 |
| A5-769 | lean | owed | a law at every level; its base value at A_4 is the certificate that A5-664 owes |
| A5-770 | lean | partial | the case H = (Z/2)^n is proved in both provers; the law at every subgroup of rank k >= 2 is open, and the nine classes at A_5 are the certificate of A5-178 |

## Older rows that change at the pin

| Rows | Change in the source | Ledger |
|---|---|---|
| A5-617 | survives to refuted | lean, owed becomes none, no-proof-owed |
| A5-399 | survives to proved, for every nonzero z | rocq, owed becomes partial: the bordered-kernel theorems prove the decomposition, and the ranks at the samples stay open |
| A5-225, A5-227 | survives to proved | placement and status kept; the note states the new source status |
| A5-177, A5-262 | primes any to odd, basis; the falsifier of A5-262 names pairs above D = 512 | unchanged: the Lean theorems already assume that 2 is a non-zero-divisor |
| A5-614, A5-615, A5-623, A5-624, A5-625 | basis gains values at dimension 16 | unchanged: the claim cells are the same |
| A5-629, A5-630, A5-631 | basis cites the Lean complement law | unchanged: A5-629 already lists both theorems |

## Checks

- `ci/claims/expected_sources.py --write`, then the check: 1552 listed sources match the commits of gororoba-open and
  gororoba-quantum, C-1805 of the merged main included.
- `ci/check_claims_ledger.py`: 1552 rows match the library and the Rocq trees.
- The rows under the clause "the source does not assert the claim" number 210.
- Neither script compares the status of a findings row with its ledger row; the second table is a reading of the diff by row
  identifier.
- No Lean or Rocq source changes, so no proof gate ran.

## Readers

Both readers read 14232654e on one brief ([brief.md](brief.md)).

| Reader | Findings |
|---|---|
| agy, gemini-4-neon-low | 0; confirmed all seven claims, the source rows and the counts included |
| opencode, subq-savant-1.4-free (Go), high | 3; static reading, source repository unreadable |

1. A5-770 read owed, while `sign_row_even` of `SchreierSignCode.v` proves the case H = (Z/2)^n (Savant). Fixed: partial, with that
   lemma and its Lean form `sum_negSign_even`.
2. The note of A5-764 listed the correspondence of ordered pairs with signed elements as open, while the two rank theorems and
   `alignedPairCount_comm` give it (Savant). Fixed: the row lists the symmetry, and the note words the correspondence as A5-262
   does.
3. The statement cell of A5-766 holds 25 words (Savant). Refuted: a count of its whitespace-separated words gives 30.

The owner chose no further reader (2026-12-22 UTC). The Advisor read the merged branch last, upheld the three dispositions and
found two more notes of the class of finding 1, each naming as open what a library theorem proves in part:

4. A5-765: `iterate_mul_self_eq_zero_iff` proves the nilpotent statement for iterated squares on the tower. Fixed: listed, and
   the open item is narrowed to the powers.
5. A5-767: `Matrix.finrank_ker_bordered_add_one` proves the case of a border that some kernel vector does not annihilate. Fixed:
   listed, and the open items name what is left.
