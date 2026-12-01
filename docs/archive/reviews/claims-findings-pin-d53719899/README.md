# Review record: findings pin move to gororoba-quantum d53719899 (PROOF-167)

The findings pin moves from gororoba-quantum 01edfcf7a to d53719899. The ledger gains the six findings rows A5-728 and
A5-734 to A5-738. A5-728 enters at line 703, so the source lines of A5-729 to A5-733 move by one. A5-713 and A5-732
changed text after their first 30 words, and their statements are unchanged.

## Placements of the new rows

| Row | Placement | Status | Reason |
|---|---|---|---|
| A5-728 | none | no-proof-owed | findings status stalled: a computer-algebra run that did not finish, so the source does not assert it |
| A5-734 | rocq | owed | the 32 grading characters as automorphisms of A_5 and their images of retained basepoints, decided by evaluation |
| A5-735 | lean | owed | Phi invertible at every level k >= 2; its fixed-level ranks, and the rank 496 of A5-729, instance it |
| A5-736 | lean | owed | J(e_1, e_2) zero exactly at B_t (t != 0) among the definite twists at every level k >= 2 |
| A5-737 | rocq | owed | sign tables and column-0 orthogonality of fixed blocks decided by evaluation, as A5-726's tables |
| A5-738 | rocq | owed | a Pfaffian identity over Q(i)(w) for one fixed pivot block, decided by exact evaluation |

The README counts read 22 lean owed, 25 lean partial, 3 lean proved, 7 both owed, 2 both partial, 205 none
no-proof-owed, 436 rocq owed, 10 rocq partial and 2 rocq proved, 712 findings rows; a recount of the ledger equals them.

## Findings and dispositions

The owner chose grok and opencode as reviewers for the pin moves; the Advisor reviews last.
