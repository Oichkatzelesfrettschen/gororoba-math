# Review record: reduced coefficients and characteristic-two counts (gororoba-math PR 156)

Pool rows PROOF-77, PROOF-78 and PROOF-79 of the A-tower program, the reviewer conjectures recorded in
`docs/archive/reviews/iterated-squares-associator-indices/record.md`. Review chain chosen by the owner: local codex
(gpt-daybreak-blue, high effort) and agy Neon (gemini-4-neon-medium) as red team on head `3b5d7a96d`, then hosted
Codex, then the Advisor last. Brief: [brief.md](brief.md); reports: [codex-report.md](codex-report.md),
[agy-report.md](agy-report.md), with local paths and host names removed.

## Results

| Row | Result | Class | Where |
|---|---|---|---|
| PROOF-78 | Over every reduced commutative ring, `(x x)(x x) = 0` only when `x x = 0`, and the `m`-fold iterated square for `m >= 1` vanishes exactly when `x x = 0`; no hypothesis on 2 | proved | `SquareZero.lean`: `mul_self_eq_zero_of_mul_self_mul_mul_self_eq_zero`, `iterate_mul_self_eq_zero_iff` |
| PROOF-78 | No `x` with `x^4 = 0 != x^2` in A_1 and A_2 over F_3 x F_3, Z/6 and F_2 x F_2; such `x` exist over Z/4 and Z/8 | computed | `signature_reduced_char_two_counts.py` |
| PROOF-79 (1) | Over every reduced commutative ring of characteristic two, `Nat.card {x // x * x = 0} = Nat.card F ^ (2^k - 1)` | proved | `CharTwoSquareZero.lean`: `card_mul_self_eq_zero_of_charTwo` |
| PROOF-79 (2) | Independent ordered triples number `(2^k - 1)(2^k - 2)(2^k - 4)`; at `D = 2^(k+3)` twice the phase-false ones, and with `2 != 0` twice the zero-associator ones, number `(D - 2)(D - 4)(D - 8)` | proved | `AssociatorPhaseNonzero.lean`: `card_independent_triples`, `card_independent_assocPhase_false`, `card_independent_associator_e_e_e_eq_zero` |
| PROOF-77 | Over odd F_q and n >= 2, every signature gives q^(2^n - 2) square-zero elements and q^(2^n - 2) + q^(2^(n-1) - 1) nontrivial idempotents: A_3 over F_3 (8 signatures), A_2 over F_5 (16) and F_7 (36); at n = 1 the idempotent count is 1 + eta(g). A_2 over F_9 (64 signatures) by agy's own script, which this record does not retain | computed; the F_9 line reviewer-run and unretained | `signature_reduced_char_two_counts.py`; agy-report.md claim 4 |
| PROOF-77 | Reason: the norm is the Pfister form of the signature, the imaginary part has odd dimension 2^n - 1 and, for n >= 2, square determinant, and odd-q quadratic forms are classified by dimension and determinant | written deduction from the classification of quadratic forms over finite fields, given by both reviewers; not formalized | codex-report.md claim 4; agy-report.md claim 4 |

## Reconciliation

| Finding | Source | Reply |
|---|---|---|
| `CharTwoSquareZero` assumes a field where a reduced commutative ring suffices | agy 1 | Fixed in `9127218ca`: the module takes `[CommRing F] [IsReduced F] [CharP F 2]`, with agy's kernel equivalence to the functions on the nonzero indices in place of the rank-nullity argument |
| Helper lemmas of `CharTwoSquareZero` lack docstrings | agy 2 | Fixed in `9127218ca`: `coordSum_apply` carries one; `coordSum_one` and `coordSum_surjective` were removed with the field proof |
| Ledger row "N(D) formula" of `cd_associator_defect_census.md` reads owed while `card_associator_e_e_e_ne_zero` proves it | agy 3 | Fixed in `93d3b00a8`: proved, with the proof cells of A5-649; the next row, "associating completions", reads partial through the phase-false total |
| The docstring calls every norm check exhaustive; the F_5 check samples 20,000 pairs | codex 1 | Fixed in `b9af69e27` |
| `SquareZero` is titled "over a domain" | codex 2 | Fixed in `9127218ca` |
| `card_filter_ne_of_four` is a public one-use helper | codex 3 | Fixed in `9127218ca`: private |
| `product_ring` docstring describes the index as `a + r.size * b` | codex 4 | Fixed in `b9af69e27` |
| A5-649 and A5-662 should cite the new theorems | question to both | Refuted: A5-649 states the nonzero count, which its row proves, and A5-662 concerns odd q; both reviewers agree |
| Hosted `quick` and `build` reject `probes.py:131` (ruff S311, seeded `random.Random`); the lab-host gate runs had not checked the branch | hosted checks on `310be8e0d` | Fixed in `3e529d755`: both seeded samplers carry the repository's S311 exemption, and the gate run script is fail-closed (Validation) |
| The lab-host gate run script of PR 154 (`iterated-squares-associator-indices`) had the same unguarded `git checkout --detach`, and its log, which named the head, is not retained | this record | Boundary: the local gate of PR 154 cannot be shown to have checked its branch; the hosted `lean` push run 46129459565 on its merge commit `cde241776` ran the full gate and passed |
| codex reports a sandbox refusal of its report write | codex | Boundary: the report file holds the final message, as `codex exec -o` writes it; codex ran no lab command (socket refused), and agy's enumerations stand for the recount |

## Conjectures and probes

Predictions are written in `probes.py` before its run; output (40 s on the lab host, exit 0):

```
probe 1 F_4 A_2 nil2 by signature: {(1, 1): 64, (1, 2): 64, (1, 3): 64, (2, 1): 64, (2, 2): 64, (2, 3): 64, (3, 1): 64, (3, 2): 64, (3, 3): 64} (predicted 64 for all 9)
probe 2 F_2[e]/(e^2) k=1 nil2 = 8; conjecture |R| * #(a^2=0) = 8
probe 3 control D=16: 1848 phase-true triples, card_assocPhase_true gives 1848
probe 3 D=16: 15 three-spaces, 7 with both phases, 0 phase-false (predicted 0 mixed, 4 phase-false)
probe 3 control D=32: 15960 phase-true triples, card_assocPhase_true gives 15960
probe 3 D=32: 155 three-spaces, 105 with both phases, 0 phase-false (predicted 0 mixed, 60 phase-false)
probe 4 A_4 over F_3 g=(2, 2, 2, 2): rank(L_x) histogram on 2000 isotropic x: {8: 14, 10: 91, 12: 1895}
probe 4 A_4 over F_3 g=(1, 1, 1, 1): rank(L_x) histogram on 2000 isotropic x: {8: 3, 10: 89, 12: 1908}
probe 4 A_4 over F_3 g=(1, 2, 1, 2): rank(L_x) histogram on 2000 isotropic x: {8: 5, 10: 84, 12: 1911}
```

- **Characteristic-two signatures (agy).** Holds at F_4 for all 9 signatures. Reason: over a perfect field every product of signature entries is a square, so N(x) is the square of a nonzero linear form. Over an imperfect field such as F_2(t), `x_0^2 + t x_1^2 = 0` has only the trivial solution. Status: written deduction; a Lean statement waits on the tower with a signature (gororoba-math issue 136).
- **Finite characteristic-two rings (codex).** Holds once: over F_2[e]/(e^2) at k = 1 the count is 8 = |R| #{a : a^2 = 0}. Status: hypothesis with one data point; open as a pool row.
- **Phase constancy on three-spaces (codex).** Refuted: 7 of the 15 three-dimensional index subspaces at D = 16, and 105 of 155 at D = 32, carry both phases, and none is all phase-false. The same probe reproduces card_assocPhase_true (1,848 and 15,960), so its phase function is that of the census.
- **Signature sensitivity of A_4 (agy).** Exploratory: on 2,000 seeded isotropic elements each, rank(L_x) is 8, 10 or 12 for the three signatures, with rank-8 frequencies 14, 3 and 5. A difference in the rank-8 count is suggestive at this sample size, not decided; open as a pool row with an exhaustive count or an explicit isomorphism as the test.
- **Isometry of the imaginary norm forms (codex).** A consequence of the classification theorem cited above, not a new conjecture.

## Route for PROOF-75 (A5-662 over every odd F_q in Lean)

Both reviewers found no diagonal-quadric point count in Mathlib v4.35.0 (grep, "not found") and named these declarations: `quadraticChar_card_sqrts`, `quadraticChar_sum_zero`, `quadraticChar_isQuadratic`, `quadraticChar_ne_one` (`Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean`), `MulChar.IsQuadratic.inv` (`Mathlib/NumberTheory/MulChar/Basic.lean`), `jacobiSum_nontrivial_inv` (`Mathlib/NumberTheory/JacobiSum/Basic.lean`), `FiniteField.odd_card_of_char_ne_two` (`Mathlib/FieldTheory/Finite/Basic.lean`). The steps, one per later session:

1. Two squares: `#{(x, y) | x^2 + y^2 = c}` is `q + chi(-1)(q - 1)` at `c = 0` and `q - chi(-1)` otherwise.
2. Odd sums of squares by the recurrence `S_(m+2)(c) = (q - chi(-1)) q^m + chi(-1) q S_m(c)` from `S_1(c) = 1 + chi(c)`.
3. Coordinate bridge: `{x : Tower F k // re x = r}` to functions on the nonzero indices, through `re_eq_repr_zero`, `dot_eq_sum_repr` and `Module.Basis.equivFun`, the same bridge `CharTwoSquareZero` uses.
4. The counts q^(2^n - 2) and q^(2^n - 2) + q^(2^(n-1) - 1) through `mul_self_eq_zero_iff` and `mul_self_eq_self_iff`, and the A5-662 ledger row.

## Validation

- Lean 4.35.0, Mathlib v4.35.0, aarch64 lab host: `lake build --wfail` of the three modules, exit 0 at `c5da2b86f` and again after the fixes at `b9af69e27`; `#print axioms` of each public new or changed theorem lists propext, Classical.choice and Quot.sound; `lake env leanchecker` replays each module, one per call, exit 0; an `example` over `ℤ` and one over a field of characteristic two resolve `IsReduced`.
- `sh ci/check.sh` on the lab host: the two runs reported for `3b5d7a96d` (926 s) and `310be8e0d` (610 s) checked `main` (`1da881d80`), not the branch. The run script's `git checkout --detach` aborted on an untracked copy of `CharTwoSquareZero.lean` left by the module builds, and the script ran without `set -e`, so the gate ran on the base tree with the copied files reverted. The hosted `quick` check exposed the gap by rejecting `probes.py` (ruff S311), which those runs never read. The run script now runs under `set -eu`, moves untracked files to the trash, and refuses to start unless `HEAD` equals the named commit on a clean tree. The gate on the corrected head is in the hosted round section below.
- `signature_reduced_char_two_counts.py`: 111 lines, 0 failures; `probes.py`: exit 0; `ruff check` and `ruff format --check` pass on both.
- `sh ci/check_rocq.sh`: not run, since no Rocq path changes.

## Hosted round

- `sh ci/check.sh` at `17ce65658` on the lab host, under the fail-closed run script (HEAD verified, clean tree): exit 0 in 608 s; 102 tracked modules built, audited and replayed, the fixture rejected.
- Pull-request checks at `17ce65658`: `quick`, `build` (3 min 46 s), `main-gate` and `rocq-changed` pass.
- Hosted Codex on `ce5ed3146` (requested 2026-11-28T18:25:09Z): "Didn't find any major issues"; pull-request checks at `ce5ed3146` pass, and the newest `lean` and `rocq` runs on `main` (`1da881d80`) read success.

## Advisor

The Advisor, last, found no blocking defect in the Lean or the gate at `17ce65658`, and asked before the merge for: the checks on `ce5ed3146` and the runs of `main` (read, above); a pull-request body that describes the reduced-ring module, the two census ledger rows and `probes.py` (rewritten); the Hosted Codex and Advisor sections (this one); the F_9 signature line relabeled as reviewer-run and unretained (Results); a reading of the `proved` rule of `ci/claims/README.md` for the "N(D) formula" row, which meets it as A5-649 does, the claim being stated for D = 2^n with n >= 1; and a Boundary line for the gate of PR 154 (Reconciliation).
