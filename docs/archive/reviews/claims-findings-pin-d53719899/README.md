# Review record: findings pin move to gororoba-quantum d53719899 (PROOF-167)

The findings pin moves from gororoba-quantum 01edfcf7a to d53719899. The ledger gains the six findings rows A5-728 and
A5-734 to A5-738. A5-728 enters at line 703, so the source lines of A5-729 to A5-733 move by one. A5-713 and A5-732
changed only their basis and date cells, so their claim cells and statements are unchanged.

## Placements of the new rows

| Row | Placement | Status | Reason |
|---|---|---|---|
| A5-728 | none | no-proof-owed | findings status stalled: a computer-algebra run that did not finish, so the source does not assert it |
| A5-734 | rocq | owed | the 32 grading characters as automorphisms of A_5, their images of the retained basepoint, the conjugation by chi_8 and chi_12 and the chi_8 sign diagonal of A5-732, decided by evaluation |
| A5-735 | lean | owed | Phi invertible at every level k >= 2; its fixed-level ranks, and the rank 496 of A5-729, instance it |
| A5-736 | lean | owed | J(e_1, e_2) zero exactly at B_t (t != 0) among the definite twists at every level k >= 2, with the indefinite control at k >= 3 and the scalar commutant at k = 2 |
| A5-737 | rocq | owed | sign tables and column-0 orthogonality of fixed blocks decided by evaluation, as A5-726's tables |
| A5-738 | rocq | owed | a Pfaffian identity over Q(i)(w) for one fixed pivot block, decided by exact evaluation |

A5-729 moves from both to lean, owed (Advisor, below). The README counts read 23 lean owed, 25 lean partial, 3 lean
proved, 6 both owed, 2 both partial, 205 none
no-proof-owed, 436 rocq owed, 10 rocq partial and 2 rocq proved, 712 findings rows; a recount of the ledger equals them.

## Findings and dispositions

The owner chose grok and opencode as reviewers for the pin move of PROOF-167 (gororoba-math PR 167), and the same
choice serves this second move; the Advisor reviews last.

grok read the change at 8908f4bcc; opencode (opencode-go/glm-5.3) read the worktree after grok's note fixes were
applied uncommitted, so its C3 cites the fixed notes of A5-734 to A5-736; a first launch carried a stale scope line and
was relaunched with the corrected brief. Both found C1 (placements), C2 (statements), C4 (counts: 207 rows under the
clause "the source does not assert the claim") and C5 (only A5-713 and A5-732 changed, in their basis and date cells; every relocated
line names its row) to hold.

1. The notes of A5-734, A5-735 and A5-736 dropped clauses of their claims: the chi_8 and chi_12 conjugation and the
   chi_8 sign diagonal (A5-734), the determinant and rank 0 at k = 1 (A5-735), and the indefinite control and the
   k = 2 commutant (A5-736) (grok). Upheld.
2. The note of A5-738 omitted the consequence for the Schur coordinates (opencode). Upheld.
3. A5-728 used quantifier fixed-dimension 32 where the stalled operational rows, its parent A5-713 included, use other
   (grok). Upheld.
4. The comment of `expected_sources.py` named a contiguous row span although identifiers go unused (opencode).
   Upheld.
5. The record held no validation section (opencode). Upheld: below.

## Advisor

The Advisor reviewed last.

1. A5-729 read both, with its ranks as Rocq certificates, while the note of A5-735 calls the rank 496 an instance of
   the every-level law. Upheld, by the A5-723 disposition of the 221bb8c4f record (fixed-level values that instance an
   owed Lean law carry no separate certificate): A5-729 reads lean, owed, under "Fixed algebra instancing a Lean
   theorem". The counts read 23 lean owed and 6 both owed, and the README's both sentence drops A5-729.
2. The comment of `expected_sources.py` exceeded the line length. Upheld: shortened.
3. A5-738 states its claim at every w, inside a rocq row. Kept rocq: w is the variable of the fixed coefficient field
   Q(i)(w), and the claim is one identity of rational functions, decided by evaluation in that field. The every-w
   statement is that identity read at its non-poles; it is not a family law beside a separate certificate, as the t of
   A5-695 and A5-726 is.
4. The record misdescribed which cells of A5-713 and A5-732 changed, and which head opencode read. Upheld: corrected.


- `ci/claims/expected_sources.py --write` on the compute workstation at e649e8c2, then the check at 58bc7a28 and at
  the final head: 1450 sources match the pinned commits.
- `ci/check_claims_ledger.py` at the final head: 1450 rows.
- `sh ci/check.sh --quick`: the hosted `quick` workflow on the pull request.
