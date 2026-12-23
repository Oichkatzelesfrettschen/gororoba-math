# Review record: claims-ledger rows at the registry merge that supersedes C-168 and C-1342 (pull request 421)

Brief: [brief.md](brief.md). Tier T3 from the review-tier script (a path under `ci/`). The pair read commit
685213858 on that brief, and the fixes landed as 1a398b906. The owner chose no further readers at the T3 offer and
a counsel panel as the last local read; the panel read 1a398b906, and its two fixes are in the commit that files
this record. Raw reports stay in ignored files.

| Reader | Model, effort | Commit read | Outcome |
|---|---|---|---|
| agy | gemini-4-neon-low | 685213858 | report, 3 findings, one conjecture; tree unchanged |
| opencode | opencode-go/subq-savant-1.4-free#high | 685213858 | report, 7 findings, one conjecture; no shell and no gororoba-open checkout, so it read files alone; tree unchanged |
| counsel (Claude subagent, Sonnet) | sonnet | 1a398b906 | rulings on 12 findings, 3 new points |
| counsel (grok, sandboxed) | grok | 1a398b906 | rulings on 12 findings, 2 new points |

The counsel packet has sha256 0f3b47404579362cf005ba265d21ce9b485de7927a70887209af29e7ea91a764; it carried the
findings of this pull request as F1 to F9 and those of a second pull request in another repository as F10 to F12.
A counsel is a different reviewer from the Advisor, and the Sonnet seat is a weaker model than the acting session.

## Findings and dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy 1 | `ci/claims/README.md` counted 508 of the 1607 claims of the first pin plus C-1796; C-1800 and C-1805 are also later claims | Fixed in 1a398b906: a recount gives 506 of those 1607, and the README names the four later claims |
| 2 | agy 2, opencode (claim 1) | neither reader could run `ci/claims/expected_sources.py` or read gororoba-open | Boundary: the readers' environment. The session ran the script with both checkouts (exit 0, 1554 listed sources) and read `registry/claims.toml` at 924cf1da9 |
| 3 | agy 3, opencode 3 | the C-1796 note omits the hypothesis `hsq : ∀ x, 0 ≤ x * x` of the theorem | Fixed in 1a398b906: the note names nonnegative squares |
| 4 | opencode 2 | the registry says every D = 2^n, and the theorem covers level k + 1 | Fixed in 1a398b906: the note says D >= 2, and that D = 1 holds no zero divisor |
| 5 | opencode 1 | C-1795, the successor of C-168, has no row while C-1789 and C-1792 to C-1794 do | Fixed in 1a398b906: the row reads `owed` as a Rocq certificate at fixed dimension 128. agy read the README as permitting the omission; the row enters because the note of C-168 points at it |
| 6 | opencode 4 | no calibration marks a Superseded claim `proved` | Fixed in 1a398b906: the run marks one on a copy and requires rejection; a direct call of `check` with C-1342 marked `proved` reports the status |
| 7 | opencode 5 | the calibration compares failure counts, not failure sets | Boundary: the script's earlier design; a nonempty baseline ends the run with exit 1 |
| 8 | opencode 6 | the comment on `SUPERSESSION_COMMIT` said the merge registers both claims | Fixed in 1a398b906 |
| 9 | opencode 7 | the note of row C-1721 names no successor | Boundary: an earlier row, outside this change |

Survived both readers: `partial` for C-1796 (the basis convention makes the real parts of the halves the
coordinates at e_0 and e_(D/2); no declaration states the count of 253 pairs), the clause of the two superseded
rows, the routing of `registry_pin`, and the reason the first known-bad copy fails (the commit comparison alone).

## Counsel

Both seats confirmed dispositions 1, 2 and 4 to 9. On 3 the Sonnet seat confirmed against the source; the grok
seat ruled undecided because its packet clipped the theorem's signature, and
`lean/GororobaMath/CayleyDickson/ScaledPairAnnihilator.lean` shows `hsq` on
`re_halves_eq_zero_of_mk_mul_eq_zero`, which settles it as confirmed.

| # | Seat | Finding | Disposition |
|---|---|---|---|
| C1 | grok | the C-1796 note names a partial order and omits that addition preserves it (`IsOrderedAddMonoid`) | Fixed in the commit that files this record |
| C2 | Sonnet | the pull-request body describes the first head: 1553 rows, 509, no C-1795 row, one calibration copy | Fixed: the body is rewritten on the final head |

Both seats found no defect in the status of C-1796, the row of C-1795, the two calibration cases or the count 212.

## Conjecture

Both readers asked which other registry claims changed status after the first pin. A comparison of the 510
registry rows with gororoba-open `main` finds, apart from the claims this change and the two earlier revisions pin,
only C-543, whose statement changed while its status stays Refuted and its row reads `no-proof-owed`.

## Hosted round

One Codex round on b41cce942: no finding and no thread. The `quick` workflow passed on that head.
