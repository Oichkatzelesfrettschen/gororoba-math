# Review record: certificate fetch, drift verdict and weekly pure run of the K2 gate (pull request 157)

Branch rocq-k2-gate-hosted-times-and-drift. Heads: f4c8c42d8 under the three local reviewers, 5c7417073 after their fixes and the owner's second answer, 8bdad4990 under the Advisor, c107eaf67 under the first hosted Codex round, 5155158fd under the second.

## Owner decisions (2026-11-28)
- The K2 modules keep the nightly tier taken by default on 2026-11-27.
- The certificate export is published as an asset of the release k2-certificate-v1 of this repository.
- AGENTS.md takes the Layout item, the inventory clause and the row of later checks proposed in the work ledger, and the correction that the two outside-source lists live in ci/rocq_inventory.sh. The owner did not select the proposed wording for the weekly tier, so AGENTS.md names the nightly tier only and the README of rocq/k2-instances carries the weekly one; the work ledger holds the open wording.
- Local reviewers: codex on gpt-daybreak-blue-latest at high effort; red team: agy on gemini-4-neon-high and opencode.

## Reviewers
- codex, gpt-daybreak-blue-latest, high effort, read-only, on f4c8c42d8: four findings.
- agy, gemini-4-neon-high, red team, on f4c8c42d8: five groups of findings.
- opencode, red team, on f4c8c42d8: opencode-go/glm-5.3 was refused at 79 percent of the weekly allowance and opencode/deepseek-v4.1-flash-free answered "free usage limit reached"; opencode-go/hy4-flash-free returned the report, six findings.
- The Advisor last.
- Hosted Codex on c107eaf67: one finding (the cron-check row); second round on 5155158fd: no finding.

## Findings and resolutions
| Finding | Reviewer | Class | Resolution |
|---|---|---|---|
| One concurrency group held every run of a ref; a group keeps one running and one pending run, so a third run replaced a pending weekly run, and a replaced run starts no job | codex, agy, opencode | documented (GitHub concurrency) | Fixed in 12f13732b: the group name carries the kernel mode, so the weekly run and a pure dispatch leave the group of the nightly runs. Boundary: within one mode a third run still replaces a pending one, and a replaced run reports nothing |
| The issue-write token sat on the whole job and actions/checkout kept it in the git configuration while the toolchain and repository scripts ran | codex, agy, opencode | read from source, documented | Fixed in 12f13732b: the workflow holds contents: read, the check job sets persist-credentials: false, and a report job that runs no repository code holds issues: write and actions: read |
| The red-gate issue named the run and no cause, and called a cancelled run failed | codex, agy, opencode | read from source | Fixed in 12f13732b: the report job writes the result of the check job, the kernel mode and the first step that failed or was cancelled. The jq expression of the job, run by hand on the red rocq run 46176816236 of main, prints "Install the Rocq toolchain". Not run: the job itself, which runs on main only |
| The README said the two hosted bytecode runs ran at the same commit; they ran at c670e96af and cde241776 | agy | measured (gh api) | Fixed in 12f13732b: the README names both commits, which hold the same K2 tree and gate script |
| The fetch ran after the toolchain install, so a missing release cost a switch build on a cache miss before it failed; no step timeout | agy | read from source | Fixed in 12f13732b: the fetch is the second step and has a 10-minute limit |
| The verdict was matched as a substring | codex, agy | read from source | Fixed in 12f13732b: grep -q -x -F on the whole line of ci/check_k2_instances.sh |
| The weekly cron string stands in the trigger and in two expressions; an edit of the trigger alone turns the weekly run to bytecode and stays green | agy, opencode | read from source | Fixed in 12f13732b and 7995a37d7: a step fails every run when the file lacks the cron line that the expressions name |
| The check step of 12f13732b was a plain YAML scalar with a colon and a space, which removed every trigger of the workflow | found on dispatch (HTTP 422) | measured | Fixed in 7995a37d7: block scalar; actionlint passes on the file |
| AGENTS.md and the header of ci/check_rocq.sh placed the two outside-source lists at the top of ci/check_rocq.sh; they stand in ci/rocq_inventory.sh | agy | read from source | Fixed in 5c7417073 (owner-approved) |
| AGENTS.md names the nightly tier and omits the weekly run with the checker's own reduction, under which a K2 certificate that only the pure kernel rejects stays on main up to 7 days | codex, agy, opencode | read from source | Boundary: the owner approved the nightly wording and did not select the weekly one; the README of the directory and the header of ci/check_k2_instances.sh (12f13732b) state the weekly tier, and the work ledger holds the wording for the owner |
| The release is mutable: a principal with contents: write can delete or replace the asset, and an oversized replacement fills the runner disk before the digest is compared | agy, opencode | measured (isImmutable false) | Boundary: a deleted or replaced asset fails the fetch or the digest step and turns the run red with that step named in the issue; the generator compares the digest again before it parses the file. The size of the download is unchecked |
| The 350-minute limit and 16 GB for the pure-kernel run with the drift step were unmeasured | codex, agy, opencode | hypothesis | Measured: run 46169026346 (checker reduction, no drift step) passed in 1 h 42 min 38 s on a 16 GB runner, and the drift step took 27 s in run 46170906526, so the weekly cron stays. Not run: one hosted run with both the checker reduction and the drift step |
| The cron check matched its own command line, which holds the same string, so it passed on a file without the schedule entry | hosted Codex (P2) | read from source, probe | Fixed in b0ad9ad29: the match is the whole schedule line (grep -x -F); on a copy without that line the old pattern still matches and the new one exits 1 |
| The weekly schedule arm of the ROCQ_CHECK_VM expression has run on no event | codex, agy | documented (github.event.schedule) | Boundary: a schedule fires on the default branch only; the gate step prints ROCQ_CHECK_VM, and the work ledger holds the reading of the first weekly run |

## Claims the reviewers confirmed
- The fetch fails closed and precedes the gate (codex, agy, opencode: read from source; the fetch step passed in hosted run 46170906526).
- With shell: bash the gate step keeps the exit status of the script through the pipe, and the skip line of the script cannot match the verdict (codex, agy, opencode).
- The digest of the release asset equals the value in the workflow, the README and ci/quantum-sources/k2_cofactor_certificate.py (agy, opencode: gh release view).
- The change turns neither quick, main-gate nor rocq red: the edit of ci/check_rocq.sh is a comment, and rocq-changed compiles no tree for it (codex, agy).

## Hosted runs
- 46169026346, dispatch with kernel=pure at the workflow of main (no fetch, no drift): success, 1 h 42 min 38 s.
- 46170906526, bytecode dispatch at f4c8c42d8 (fetch after the toolchain, substring verdict): success, 51 min 17 s; the output holds "the tree equals the rendering of the pinned export; a changed digit is rejected".
- 46172800436, bytecode dispatch at 7995a37d7 (cron check, fetch first, report job, whole-line verdict): success, 1 h 3 min 40 s; the report job was skipped.
- Two push-event runs of 12f13732b ended at once in failure: the workflow file of that commit did not parse (row above).
- quick, build, rocq-changed and main-gate of the pull request: quick passes; main-gate fails while the rocq push run of main at e5f588256 is red (the restore step found no opam switch cache, gh cache list shows none under the key prefix, and the Flocq source server answered 503 during the rebuild; issue 158), a state this change did not cause.

## Advisor
On 8bdad4990, with the three reports and the resolutions above. The reviewer fixes hold. Its items:
- The report job had never run: calibrated by hand on run 46176816236 (row above).
- The pull-request body still called the hosted runs in progress: rewritten with the three results.
- "Evicted" was an inference: the record now states what the restore step and the cache list show.
- One hosted run with both the checker reduction and the drift step is owed. A branch dispatch cannot pass while the switch cache is absent and the Flocq server answers 503, so it follows the next green rocq run of main and stays an open item of the work ledger.
- The merge waits on main: main-gate holds the pull request while the rocq run of main is red.
