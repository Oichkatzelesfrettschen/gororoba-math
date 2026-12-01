# Review record: findings pin move to gororoba-quantum 01edfcf7a (PROOF-167)

The findings pin moves from gororoba-quantum 221bb8c4f to 01edfcf7a. The ledger gains the five findings rows A5-729
to A5-733. No earlier row changed text or line between the two commits, so every earlier row keeps its placement.

## Placements of the new rows

| Row | Placement | Status | Reason |
|---|---|---|---|
| A5-729 | both | owed | the Gram formula, the isotropy law over every symmetric definite twist Q and the pair separation are a law over a real family, the rank 496 of Phi and the ranks at dimensions 4, 8 and 16 finite certificates, as A5-720 and A5-726 |
| A5-730 | both | owed | the vanishing of the mixed second moments at every B_t and every diagonal twist and the moments as polynomials in every real t beside the finite pair counts and Sturm-sequence separations, as A5-695 |
| A5-731 | rocq | owed | exported lift identities over Q(i) checked by an independent program, a certificate, as A5-727 |
| A5-732 | rocq | owed | a sign law on the support of four retained lifts, decided by exact evaluation |
| A5-733 | rocq | owed | exact ranks of torus-weight pieces over Q(i), a certificate |

The README counts read 20 lean owed, 25 lean partial, 3 lean proved, 7 both owed, 2 both partial, 204 none
no-proof-owed, 433 rocq owed, 10 rocq partial and 2 rocq proved, 706 findings rows; a recount of the ledger equals them.

## Rows left for a later pin move

- A5-728, in gororoba-quantum draft PR 1107.

## Findings and dispositions

The owner chose grok and opencode (opencode-go/glm-5.3) as reviewers, on one brief at e2f1d71e; the Advisor reviews last.
Both confirmed C1 (placements), C2 (statements), C4 (counts) and C5 (no earlier row changed).

1. The notes of A5-729 and A5-730 dropped clauses of their claims: the pair separation and the indefinite-involution
   boundary (A5-729), and the vanishing at every diagonal twist (A5-730) (grok; opencode for A5-730). Upheld: both
   notes name them in the Lean part.
2. The comment of `expected_sources.py` read "rows A5-001 to A5-733" although A5-728 is absent (opencode). Upheld: it
   reads "A5-001 to A5-727 and A5-729 to A5-733".
3. The note of A5-733 omitted its corollary, the uniqueness of Lm (opencode, optional). Upheld.
4. The record held no validation section (opencode). Upheld: below.

## Validation

- `ci/claims/expected_sources.py --write` and the check on the compute workstation at fc6e931d: 1444 sources match
  the pinned commits; the later commits change notes and comments only, which the source list does not read.
- `ci/check_claims_ledger.py` at the final head: 1444 rows match the library and the Rocq trees.
- `sh ci/check.sh --quick`: the hosted `quick` workflow on the pull request.
