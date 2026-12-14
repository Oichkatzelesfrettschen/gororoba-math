# Full Lean job duration

## T3 review

The workflow path sets the tier. The static brief asks which executable
settings change at a11596e77, whether replay or rejection tests can be
lost, and which claims the hosted timeout supports. The acting review,
Neon, Muse, Savant and Flint find one executable change. The full Lean
job limit increases from 150 to 210 minutes. The GLM sandbox lacks a
keyring backend and supplies no verdict.

## Evidence and decisions

- [Run 49213551522, attempt 1](https://github.com/Oichkatzelesfrettschen/gororoba-math/actions/runs/49213551522/attempts/1)
  starts at 04:37 UTC. The build of 307 modules finishes at 05:59 UTC
  without warnings. The axiom audit reports 14,882 declarations within
  the allow list. The source import check finishes at 06:05 UTC.
  The runner cancels the job at 07:07 UTC before a replay verdict.
- [Run 49206804363](https://github.com/Oichkatzelesfrettschen/gororoba-math/actions/runs/49206804363)
  passes at 298 modules with less than four minutes to spare. Replay
  and its controls take about 57 minutes after the import check.
- Savant, Muse and Flint flag the loss of historical timing data and
  overstatement of the cancellation cause. The final workflow retains
  the original comment. The 60 additional minutes apply to the entire
  job. They represent a budget. Runner speed and proof size still vary.
- Neon, Muse, Savant and Flint identify a diagnostic limit. The replay
  sends progress to a temporary file. A deadline can end the job before
  the file reaches the log. The available data identifies neither a slow
  module nor a stalled worker. A future timeout warrants a per-batch
  timing trace before further changes to the limit or scheduling.
- Neon raises possible batch imbalance, shared output and queue delay.
  The table heuristic handles fifth and sixth moment rows. A timing
  trace would test whether later modules dominate. The existing check
  compares sorted accepted names to the complete tracked list and rejects
  a dropped and duplicated name. The job still requires that comparison,
  the replay driver comparison and the bad proof rejection. A longer
  occupied runner can delay another run on the same ref.

The full dispatch [49237671369](https://github.com/Oichkatzelesfrettschen/gororoba-math/actions/runs/49237671369)
tests the increased budget. Its workflow differs from the final version
only in comments. The repository configuration supplies the runner label
for actionlint. The quick gate uses the Ruff version from ci/ruff-version.

## Exact-merge retry

The second attempt of 49213551522 starts at 07:08 UTC and reaches the
same import check at 08:36 UTC. The runner cancels the job at 09:39 UTC.
Both attempts on 5bae175c9 leave the full replay verdict open. Repeating
the same command under the same cap stops here. The subsequent main
[run 49223655386](https://github.com/Oichkatzelesfrettschen/gororoba-math/actions/runs/49223655386)
at 67249ac52 accepts all 317 modules and rejects the fixture. It includes
the byte-identical GramCancellation module. The increased-budget run
tests the same 317-module source with more time for the full command.

The increased-budget job at a11596e77 completes in 124 minutes and
2 seconds. The build reports 317 modules without warnings. The audit
accepts 15,177 declarations. The replay matches all 317 names, rejects
the missing and duplicated name control and rejects the bad proof.
The elapsed time fits inside both limits. The measurement establishes
the gate behavior on that input and leaves the required margin on
5bae175c9 unknown.
