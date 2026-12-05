# Review: hosted times of the first iso-lift-columns run

Pull request 193 adds one paragraph to `rocq/iso-lift-columns/README.md` with the times of workflow_dispatch run
47554434667. Head under local review: 65214c038. Local reviewers: none (owner, 2026-12-05: a timings-only record).

## Check against the hosted run

The run's job and step timestamps (`gh run view 47554434667 --json jobs`) and its gate-step log lines give:

| Quantity in the README | Source interval | Value |
|---|---|---|
| job, 16 min 20 s | job `check` 18:33:39Z to 18:49:59Z | 16 min 20 s |
| gate step, 13 min 29 s | step "Run the Iso lift column gate" 18:36:26Z to 18:49:55Z | 13 min 29 s |
| compile of the 16 modules, 6 min 36 s | log line "rocq/quantum compiled" 18:36:40.03Z to "16 modules compiled" 18:43:15.68Z | 6 min 35.7 s |
| kernel checks, 6 min 10 s | "16 modules compiled" to "kernel check passed" 18:49:26.07Z | 6 min 10.4 s |
| drift step, 29 s | "kernel check passed" to "the tree equals the rendering" 18:49:55.42Z | 29.4 s |

The run is on main at 6e1b6647b, the image is ubuntu-26.04, the gate command sets `ROCQ_JOBS=2`, and the kernel
line reads `-bytecode-compiler yes`. The 14 s before the compile (data module and imports) and the three intervals sum
to the gate step.

## Findings

- Advisor, on 65214c038: every figure matches; the compile interval also holds the rejection of a changed copy and the
  kernel interval the axiom-ledger comparison. Accepted: the README names both, in the commit before this record.

## Hosted review

One `@Codex review` round on the head that carries this record.
