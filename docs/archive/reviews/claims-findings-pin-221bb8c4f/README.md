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
- A5-729 and A5-730, in gororoba-quantum PR 1109 (a pool row of the formal-proofs workgroup).

## Findings and dispositions

The owner chose grok, codex (gpt-daybreak-blue-latest) and opencode (opencode-go/glm-5.3) as reviewers and agy
gemini-4-neon-high as the red team, on one brief shared with gororoba-quantum PRs 1108 and 1109. All ran read-only at
ff65d07a; the Advisor reviewed last.

1. A5-723 was placed on both axes, but its fixed-t values instance its law for every real t and carry no separate
   certificate (agy). Upheld: A5-723 reads lean, owed, under "Fixed algebra instancing a Lean theorem", as A5-684 to
   A5-693. The README counts read 20 lean owed and 5 both owed.
2. The notes of A5-724 and A5-727 omitted the source's scope: the ideal equality is checked by reduction at three
   primes and its deduction over Q(i) is prose (agy). Upheld: both notes say so.
3. A5-725 asserts exact identities in t, so it would owe a proof (codex). Refuted by rule: "a method or run record reads
   no-proof-owed as software or data" (`ci/claims/README.md`, the findings placement paragraph, owner 2026-11-17). Its
   findings kind is method, which grok, opencode and agy confirmed. Its share law t^2 / (1 + t^2) is the law of A5-723,
   which owes it in Lean, and the note of A5-725 now says so. A change of the rule is the owner's.
4. C2 recounts: grok, opencode and agy recounted 701 rows. After finding 1 the counts are 20 lean owed and 5 both owed,
   and a recount of the ledger equals the README.

## Validation at the final head

On the compute workstation, at f09cb5f7:
- `expected_sources.py --write` and the check: 1439 sources match.
- `check_claims_ledger.py`: 1439 rows.
- `sh ci/check.sh --quick`: not run locally (actionlint is not installed there); the hosted `quick` workflow runs it.
