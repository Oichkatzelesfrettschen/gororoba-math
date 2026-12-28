# Review record: source pins at the current gororoba-open commit ids (pull request 424)

Brief: [brief.md](brief.md). Tier T3 from the review-tier script (a path under `ci/`). Both readers read commit
c3587b246 on that brief; the one fix landed as 969ee7151. The Advisor read the reports and the fix last among
the local readers, and the hosted Codex round read 969ee7151. Raw reports stay in ignored files.

| Reader | Model, effort | Commit read | Outcome |
|---|---|---|---|
| agy | gemini-4-neon-high | c3587b246 | accept; 4 claims confirmed, 1 note; tree unchanged |
| opencode | opencode-go/deepseek-v4.1-flash#high | c3587b246 | accept; 4 claims confirmed, the same note |
| Advisor | advisor tool | 969ee7151 | no further defect; asked for the checks on the new head and an updated pull-request body |
| Codex (hosted) | Codex review | 969ee7151 | no major issues, no thread |

## Findings and dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy 4, opencode 4 | `ci/claims/README.md` cited the registry reading by the short id `3c04c2eb`, which no longer resolves in gororoba-open | Fixed in 969ee7151: the line cites `fab09ab0`, the id of the same tree |
| 2 | agy 2 | the brief said the pinned digest is that of the file; `expected_sources.py` hashes the statement text or the named line | Boundary: the brief's wording. Both readers checked the digests the way the script defines them, and all sampled rows matched |
| 3 | Advisor | the pull-request body said the merge gate was not run, and `build` was pending on the new head | Fixed: `ci/main_gate.sh` exits 0 on 969ee7151, all five hosted checks pass, and the body states both |

## Checks on 969ee7151

- `python3 -I ci/check_claims_ledger.py`: exit 0, 1554 ledger rows match.
- `python3 -I ci/claims/expected_sources.py` with both source checkouts (reader runs on c3587b246, whose two
  `ci/claims/` data files are unchanged since): exit 0, 1554 listed sources match.
- `REPOSITORY=... HEAD_SHA=969ee7151... sh ci/main_gate.sh`: exit 0.
- Hosted: `build`, `main-gate`, `quick`, `rocq-changed` and `spelling` pass.
