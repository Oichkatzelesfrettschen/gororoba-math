# main-gate: a newer full Lean gate clears a red nightly build

Tier T3. The owner chose the rule on 2026-12-26 (question tool: "Let a newer full pass clear it"). Case: nightly run
51924443483 failed at 0b86b6455 for memory on the 16 GB hosted runner, pull request 466 repaired it, and the full gate
passed on the later commit 29af81bec (run 51988794423), while `ci/main_gate.sh` still exited 1. With the change it exits 0
on main at 5455d0176.

The self-test covers the clearing by a status and by a run, and refuses the same, an older and an unrelated commit, a red
newer full verdict, a red Rocq run and an unread commit order. Three mutants fail it: any relation accepted, no relation
accepted, and the two commits exchanged.

## Reviews

| Finding | Reader | Disposition |
|---|---|---|
| `quick.yml` omits the new rule; two texts say "descends" without "proper" | agy (Neon high), 5a03c4755 | Fixed |
| no case repairs a nightly build that a full gate does not clear; `return 1` there survives | agy | Fixed: `nightly-behind-repair` |
| `nightly-full-red` holds without its red verdict | agy | Fixed: the earlier green run stands on the later commit |
| an unread commit order gives no message | agy | Fixed; it holds the gate and leaves the repair by a green head open, as a red nightly build did before |
| the guard on a green full verdict and the `jq` text accept mutants | agy | Boundary: the first changes no exit status, and the stub answers in place of `jq`; the run on main reads the live answer |
