# main-gate: a newer full Lean gate clears a red nightly build

Tier T3. The owner chose the rule on 2026-12-26 (question tool: "Let a newer full pass clear it"). Case: nightly run
51924443483 failed at 0b86b6455 for memory on the 16 GB hosted runner, pull request 466 repaired it, and the full gate
passed on the later commit 29af81bec (run 51988794423), while `ci/main_gate.sh` still exited 1. With the change it exits 0
on main at 5455d0176.

The self-test covers the clearing by a status and by a run, and refuses the same, an older and an unrelated commit, a red
newer full verdict, a red Rocq run and an unread commit order. Three mutants fail it: any relation accepted, no relation
accepted, and the two commits exchanged.

## Reviews
