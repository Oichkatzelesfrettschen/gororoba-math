# Schur and determinant identities at the E8-bar Rees matrices: review record

The branch adds two Rocq modules, their registration, a comparison with Mathlib and the status of claims row
A5-593. The rules of `workspace/review_tier.py` read tier T3 (paths under `rocq/` and `ci/`). The first two
readers read 719ad0135 from one brief that hands them the pull request's text as the claims and the ways to refute it.
The further reader read 56e7eb18f from the same brief with the findings and their dispositions.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | 1 finding |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | 4 findings; static read, its shell was denied |
| opencode `opencode-go/iceman-contributor-free` (the route has no `high` variant) | same script | 1 finding; rows 1 to 5 checked against the source |

The further reader follows the owner's standing choice of 2026-12-23: the OpenCode Go free row first, then the
other free rows.

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy, Savant | the header said no statement uses `xv 1 * xv 1 = -1`; the two factor theorems take it as a hypothesis | Fixed in 6a4cbb8f6 |
| 2 | Savant | the comparison's text named two general matrices; the cases are general, upper triangular and alternating | Fixed in 5708cfbfe |
| 3 | Savant | the row reads `proved` while the value theorems assume `xv 1 * xv 1 = -1` and no declaration builds Q(i)[s1, ..., s9] | Boundary: the claim's ring contains i with i^2 = -1, so the hypothesis is the definition of that ring's i |
| 4 | Savant | the pull-request text named runs on an earlier head | Fixed in the pull-request text |
| 5 | author | the bridge theorems stated the factor on the block matrix, while the claim reads the principal 10-Pfaffian of T | Fixed in 6a4cbb8f6: `blocks_of_alternating`, `minus_principal_pfaffian_factor`, `plus_principal_pfaffian_factor` |
| 6 | Iceman | the pull-request text counted six bridge theorems where the module holds eight | Fixed in the pull-request text |

The last reviewer, the Advisor, read the findings against the source at 56e7eb18f and upheld row 3. It asked whether the
fourth clause of the claim is covered; the section below holds the answer. No other `proved` row of the ledger
rests on the `*_leading_pfaffian` theorems.

## The status of A5-593

The claim holds over Q(i)[s1, ..., s9]. Each clause has a declaration at both signs: det B = Pf(B)^2
(`*_det_eq_pfaffian_sq`), the value of Pf(B) (`*_leading_pfaffian`), and each principal 4-Pfaffian of W as
Pf(B)^3 times the principal 10-Pfaffian of T (`*_principal_pfaffian_factor`, every four complement indices, the
126 increasing quadruples among them). The last clause, that every generator of the kernel-coordinate ideal carries
the factor, follows: the README of the run (`e8-pfaffian-schur-identity` in gororoba-quantum) takes those 126
4-Pfaffians of W as the generators, and Pf(B)^3 is a constant times (s2^2 - 1)^3 (s2 -+ i)^3.

## Validation

- Rocq 9.3: the closure of `E8ReesSchur.v` compiles, and its eight theorems are closed under the global context.
- `rocq check -silent -o -Q . "" -norec E8ReesSchur -norec Determinant` at 56e7eb18f: exit 0, dependencies taken as
  given; no type-in-type, unsafe fixpoint or assumed positivity.
- `sh ci/compare_determinant.sh` at 719ad0135 on Lean 4.38.0-rc2: 294 values agree, 244 of them nonzero; both
  mutants rejected.
- Hosted `quick` workflow: the pull request holds the run of its last head.
- Not run: the full gate `sh ci/check_rocq.sh`; it runs on the push to `main`.
