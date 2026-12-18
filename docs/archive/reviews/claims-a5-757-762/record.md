# Review record: claims-ledger rows A5-757 to A5-762 at the moved findings pin

Pull request 365, branch `claims/findings-a5-757-762`. Tier T3 (structured data and a gate script), read by `workspace/review_tier.py` of gororoba-infrastructure.

Readers, per the owner's ruling of 2026-12-18 (codex is out of usage until 2026-12-21, so no codex reader and no hosted `@Codex review` round): `agy` on gemini-4-neon-low and the free `opencode-go/subq-savant-1.4-free` reader on one brief (`brief.md` beside this file), then the Advisor. Both readers read 6708286b9. Neither could run `gh`, so neither read the pull-request body; Savant could not read gororoba-quantum either.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. Placement, clause, status, note and 30-word statement of A5-757 to A5-762 | confirmed against the source rows at 8c127f046 | confirmed on the ledger side; the source side unverified (no access) | holds on agy's source reading |
| 2. A5-762 proved by the three LeftEnvelope declarations at its generality | confirmed | confirmed | holds |
| 3. The five changed source rows need no ledger change | confirmed from the diff c720db57c..8c127f046 | unverified (no access); the ledger rows are self-consistent | holds on agy's diff reading |
| 4. Pin comment, README count and row range | confirmed | confirmed | holds |

Neither reader reported another defect.

Measured on the compute workstation, with partial clones of gororoba-open and gororoba-quantum: `expected_sources.py --write` wrote 1507 sources; `expected_sources.py` (check and calibration) exits 0; `sh ci/check.sh --quick` exits 0.
