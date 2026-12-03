# Review: gororoba-math PR 169, the six-block Schur-Pfaffian identity over every ring

Reviewers (owner's selection, question tool, 2026-12-03): codex on gpt-daybreak-blue at high, grok, and agy on
gemini-4-hydrogen-high as reviewers; opencode on opencode-go/glm-5.3 (`workspace/opencode-redteam.sh`, attempt verdict
ok) and agy on gemini-4-neon-high as red-teamers; the Advisor last. All five read `brief.md` beside this file at head
3e9ba9259, with MCP servers off, and changed no file (`git status` clean after the runs). `brief.md` is the review
brief with local paths made relative and one private proof-row id replaced by its description; the raw reports stay
outside the tree. codex could not reach the GitHub API from its sandbox, and opencode's read-only harness denied every
path outside the worktree, so neither read the PR body; grok, agy Hydrogen and agy Neon did.

Every reviewer upheld claims 1, 2, 3 and 7: the statement is target 2 at its generality (any `CommRing`, any `κ`, no
hidden instance), the generic step and the specialization are sound, and `PfaffianBlock.lean` keeps sha256
556d29fb3da15975940be1631647f09a479d7732a81e7abdc367b11542d1199d. The counts of claim 6 were recomputed by awk
(codex, Hydrogen, Neon, grok) and by grep (opencode) and match `ci/claims/README.md`.

| # | Reviewers | Finding | Verdict |
|---|---|---|---|
| 1 | Neon | The A5-593 note gave Pf(B) = -32 i (s2 - 1)(s2 + 1)(s2 -+ i) at both signs; the source row and the run README give 32 i (s2 - 1)(s2 + 1)(s2 + i) at N+ | Fixed in dc9adc428: the note gives each sign |
| 2 | codex | The A5-593 note named the Rocq certificate and omitted the instance bridge that a `both` row needs (`AGENTS.md`, "Statements and proofs") | Fixed in dc9adc428: the note names the owed bridge to `Matrix.schur_pfaffian_six_universal` |
| 3 | Hydrogen, Neon, grok | The PR body listed both gates as running | Fixed in the PR body, which gives each gate result with its head |
| 4 | Neon | The public PR body cited a private pool-row id and a private proof-row id, and used self-referential prose | Fixed in the PR body: plain descriptions, no private ids |
| 5 | codex, Hydrogen, Neon | The module docstring said "Here ... is first proved" and "15 + 24 + 6 independent entries" of a ring with 100 variables, and held a double blank line | Fixed in dc9adc428: the docstring names `MvPolynomial (Idx × Idx) ℤ` and the 45 variables it reads. Boundary: the body of commit 3e9ba9259 keeps "Z[45 variables]", since pushed history is not rewritten |
| 6 | opencode, Neon | The control docstring said its `decide` evaluates one Pfaffian and gave the time without a platform | Fixed in dc9adc428: after the rewrite by the theorem both sides are 4-Pfaffians, so it evaluates two; the platform reads x86-64 Linux (`uname -m` on the host of the measurement) |
| 7 | Hydrogen, Neon, opencode; codex and grok for distinct indices | The brief's claim 4 called `hDd` necessary. Since `adjugate B` is alternating for alternating `B`, `W u u = det B * D u u`, and the identity is argued to hold with `hDs` alone through `pfaffianAux A (u :: u :: r) = A u u * pfaffianAux A r` | Upheld and widened, computed: `hdd_probe.py` beside this file (`python3 -I hdd_probe.py`, seed 20261203, 6 s) finds both sides equal on 3072 cases with a 2-torsion diagonal of skew `D` over Z/2, Z/4, Z/8 and Z/6, 209 of them decisive (a repeated index whose diagonal entry and one side are nonzero), and on the grok `ZMod 2` and opencode `ZMod 4` cases as fixed inputs. Its prediction 4, that a diagonal of `D` outside the 2-torsion breaks the identity, was refuted (0 of 1392 lists with a repeat over Z/4 and Z/8), and its prediction 7, written after that result, finds agreement on 3072 cases with all 16 entries of `D` random (no skewness) over Z/4, Z/5, Z/8 and Z/9. Hypothesis: `hDs` and `hDd` are both removable, since `pfaffianAux` on a list reads only the entries above the list diagonal and both sides read `D` only there. Calibration: 24 of 144 with a nonzero diagonal of `B`, 5 of 5 with the Schur sign reversed mod 97, and 600 of 1392 with the diagonal of `D` changed on the `T` side alone (prediction 5) |
| 8 | Neon | The singular Z example and the `ZMod 4` example read `0 = 0` | Upheld as a description, no change: the examples are the owner's acceptance instances and show that the hypotheses hold together outside a domain. They quantify over `X` and `D`, and in the `ZMod 4` case `W` can be nonzero (opencode), so the instance still carries the Schur correction |
| 9 | codex, Hydrogen, grok, opencode | The Iso lift also needs the Pfaffian-adjugate numerator `N_H = Pf(B) D + Xᵀ A X` with `B A = Pf(B) I`, which stays on `Matrix.schur_cleared_of_mul` | Boundary: outside the owner's scope (cofactor-certificate replay). codex's counterexample, computed by hand (B = 0, A = J + J + 0 as a block sum of 2 x 2 standard blocks), refutes the form for an arbitrary `A`; the canonical Pfaffian-adjugate form stays a conjecture |
| 10 | codex | Target 2 says "skew", which differs from "alternating" over a ring with 2-torsion | Deferred to the gororoba-quantum status-note change that cites this theorem, which writes "alternating" |
| 11 | opencode | The `ZMod 4` `decide` lines carry no cost | Refuted: the cost rule of `AGENTS.md` governs `decide +kernel` tables; these decide `2 ≠ 0` and `¬IsUnit 2` in a four-element ring |
| 12 | Neon | The status note's target table asks each Lean target to land with a comparator configuration under `lean/Challenge/` | Fixed in 328b5236d and its successor: `Challenge.SchurPfaffianSix` and its configuration. `lake comparator` printed "Your solution is okay!" (exit 0), and with exponent 2 in place of 3 it printed "Challenge and solution theorem statement do not match" (exit 1). The three Pfaffian definitions are definition holes, since a copy of `pfaffianFuel` in another module refers to a different private auxiliary proof of its index bound ("Const does not match ... 'Matrix.pfaffianFuel._proof_4'", exit 1, also with the solution's own import list). `ci/compare_pfaffian.sh` binds the definition to Rocq `pf` |

The comparator ran on Lean 4.35.0 in a scratch worktree whose `lean/.lake` was a directory, with hard-linked packages
and a copied build tree. Its `bwrap` sandbox stopped on a `lean/.lake` that is a symbolic link ("Can't bind mount ...
on .../lean/.lake: Unable to mount source on destination"), the layout that `AGENTS.md` ("Toolchain and build tree")
gives a session worktree.

Conjectures recorded open (hypothesis): the size-general law Pf_2m(det B * D + X^T adj(B) X) = Pf(B)^(2m-1) Pf(T) for
an alternating leading block of any even size, by the same generic route once det = Pf^2 holds at that size (codex,
Hydrogen, grok, opencode); the canonical Pfaffian-adjugate form Pf_2m(Pf(B) D + X^T pfAdj(B) X) = Pf(B)^(m-1) Pf(T)
(codex, Hydrogen); and the identity without `hDd`, supported by the probe of row 7.

## After the merge

PR 169 merged as 4d20c2bce; the `lean` and `rocq` push runs on main for it read success. The local
`ci/check_rocq.sh` at 3e9ba9259 compiled the three trees and passed the warning-pair checks and was stopped in its
pure-kernel re-check at the merge, since the change touches no path the Rocq tier reads. gororoba-quantum pull request
1145 (merge 19d2d5b87) cites the theorem for formal target 2 of its A5 status note. Two hypotheses of this review stay open in the
gororoba-infrastructure pool: that the theorem holds without `hDs` and `hDd` (row 7), and the canonical
Pfaffian-adjugate form that the Iso lift needs in place of the false arbitrary-`A` statement.

## Follow-up: the retained probe and the comparator limits

Pull request 171 retains `hdd_probe.py` and adds two `lake comparator` measurements to `AGENTS.md` with the
owner's approval of 2026-12-03. It supersedes pull request 170, closed because a commit subject carried a
pull-request number; the owner's answer of no local reviewer, given for 170, carries to 171. The Advisor reviewed both
heads:

| Finding | Resolution |
|---|---|
| The first probe had no known-bad control on lists with a repeated index and cited the reviewer cases from a scratch run | Fixed: prediction 5 changes the diagonal of `D` on the `T` side alone (600 of 1392 mismatched); prediction 6 runs the reviewer cases as fixed inputs; prediction 1 counts 209 decisive cases |
| The record named private pool ids | Fixed: the open hypotheses are described in words |
| The removal of `hDs` rested on an unretained scratch run that changed one entry | Fixed: prediction 7 draws all 16 entries of `D` at random on all 256 lists |
| The docstring called the `T`-side list increasing and numbered its items out of order | Fixed |
| `AGENTS.md` claimed an untested comparison and stated a workaround as a rule | Fixed: the two sentences state what was measured, in the past tense |

`ci/compare_pfaffian.sh` and the comparator against a changed Pfaffian definition were not run.

## Advisor

The Advisor read the five reports and the justifications above and confirmed rows 1, 2, 5 and 11. It sent back rows
3, 4 and 10 until the PR body and the deferral were in place, row 6 for a check of the control's rewrite, and row 7 for
the computed test and the adjugate wording. It also sent back row 12, whose refutation covered only the repository
rule and not the status note's table header. It required the full gate on the final head, and the Rocq result reported
against the head it compiled. Each of these items is resolved above or in the PR body.
