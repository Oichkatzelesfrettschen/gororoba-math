# Review: serialize the Brown and C912 compiles of rocq/open

Pull request 194 adds `rocq/open/Makefile.rocq.local-late`, which the generated `Makefile.rocq` includes after its
own rules, with the order-only prerequisite `verified/C912_RotationComposition.vo verified/C912_RotationComposition.glob:
| theories/Brown1972ChapterVII.vo`. Head under local review: 43d822056. The owner chose the local reviewers on
2026-12-05: codex on `gpt-daybreak-blue-latest` at low effort, and agy on `gemini-4-neon-low` as red team. Both read one
brief and worked read-only. Neither ran a build, since the review host takes no jobs, and `git status` was clean
after both runs. The Advisor read last.

## Findings

| Finding | Reviewer | Disposition |
|---|---|---|
| `ci/check_rocq_changed.sh` forces a full compile on a `_RocqProject` or `Makefile` change but not on `Makefile.rocq.local-late` | agy | fixed in 35cbceb90: the trigger names the file, and a calibration case requires the full compile |
| The comment states that the rule keeps the compiles from overlapping on a 16 GB runner without marking the measurement or the 4-job case | codex, agy | fixed in 17bd06a3b: the comment names the measurement host and calls the rule a guard |
| The 4-job overlap is unmeasured; C912 may compile early at 4 jobs, as it does at 32, which would make the rule inert | codex, agy | tested after the review. Prediction recorded first (sha256 15aa8344...): no overlap. A clean `make all --jobs=4` of main 6cdceb3dc on the compute workstation ran C912 from 37 to 67 s and Brown from 365 to 416 s, with exit 0 in 417 s and cgroup memory.peak 7.81 GB. The prediction held: the rule prevents no overlap that occurs at 4 or 32 jobs on that host |
| `make vok` stays unserialized | agy | boundary: the gate runs `make all`; a `.vok` rule is left until a vok build is measured |
| A body line of 43d822056 exceeds 72 columns | agy | boundary: the commit is published, and the branch is never force-pushed; later commits wrap at 72 |
| The include position and the effective rule need a generated-file inspection | codex | refuted: the `Makefile.rocq` that Rocq 9.3.0 generated in the hook build on the compute workstation has 1017 lines, the grouped `.vo .glob &:` rule template at line 838 and `-include Makefile.rocq.local-late` at line 1013, after every rule; the 32-job hook build ran C912 after Brown |
| The measured claims lack a durable record | codex | accepted: the pull-request body and this record hold the commands, intervals and peaks; the logs stay on the compute workstation |

| The pull-request body still claimed a 4-job overlap and called the 4-job run unrecorded | Advisor | fixed in the body: Validation lists the 4-job control, and Residual risk states that the rule shows no measured benefit at 4 or 32 jobs on the compute workstation and costs 38 s at 32 jobs; the hook-on 4-job gate peaked at 7.84 GB against 7.81 GB for the 4-job build without it (different commands, so an upper bound only) |
| The new calibration case has run nowhere | Advisor | checked on the pushed head by the `rocq-changed` job of `quick.yml` |

## Hosted review

One `@Codex review` round on 76067d2ee. Its one finding: the root `make rocq` sync excluded every `Makefile.rocq.*`
file, so the root build tree never received the rule. Fixed in e4d71374a: `rocq-sync` includes the file ahead of the
exclusions; an rsync dry run lists it, where the old pattern list copied none.
