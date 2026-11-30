# Review record: findings pin move to gororoba-quantum 221bb8c4f (PROOF-165, PROOF-166)

The findings pin moves from gororoba-quantum 9f13e44c4 to 221bb8c4f. The ledger gains the seven findings rows A5-721
to A5-727, and the ten rows whose text changed between the two commits are re-read.

## Placements of the new rows

| Row | Placement | Status | Reason |
|---|---|---|---|
| A5-721 | rocq | owed | cokernel dimensions and Smith forms decided by evaluation, as A5-715 and A5-719 |
| A5-722 | rocq | owed | special-fiber ideals by elimination in fixed cells, as the K2 rows A5-009 and A5-022 |
| A5-723 | lean | owed | a law for every real t of the scalar mutations whose fixed-t values instance it, as A5-684 to A5-693 |
| A5-724 | rocq | owed | a Pfaffian substitution and an ideal equality checked at primes, a certificate |
| A5-725 | none | no-proof-owed | a method record: the laws of a measurement design |
| A5-726 | both | owed | the signed-monomial form and sign gauge for every real t beside the finite sign tables, as A5-720 |
| A5-727 | rocq | owed | as A5-724, on the Iso cells |

## Rows that changed text

- A5-180, A5-182, A5-184, A5-192, A5-372 and A5-669 gained scope clauses, review wording and evidence paths (gororoba-quantum PRs 1092 and 1099). Each stays a hardware record, so each stays none and no-proof-owed.
- A5-206, A5-211 and A5-212 now scope "no measured operand" to the real operands of the enumerated programs. Their orbit statements stay Rocq certificates (owed), and the measured-operand part stays data.
- A5-713 changed only its basis (status stalled), so it keeps its placement.
- The statements of A5-180, A5-192, A5-211 and A5-212 follow the new source text: the first 30 words of the claim.
- The source lines of every earlier row are unchanged at the new pin.

## Rows left for a later pin move

- A5-728, in an open pull request of gororoba-quantum.
- A5-729 and A5-730, in gororoba-quantum PR 1109 (pool row PROOF-167).
