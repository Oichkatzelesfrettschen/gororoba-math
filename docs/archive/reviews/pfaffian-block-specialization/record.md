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
| 7 | Hydrogen, Neon, opencode; codex and grok for distinct indices | The brief's claim 4 called `hDd` necessary. Since `adjugate B` is alternating for alternating `B`, `W u u = det B * D u u`, and the identity is argued to hold with `hDs` alone through `pfaffianAux A (u :: u :: r) = A u u * pfaffianAux A r` | Upheld, computed: `hdd_probe.py` beside this file (`python3 -I hdd_probe.py`, seed 20261203, 2 s) finds both sides equal on 3072 cases, random alternating `B`, random `X`, skew `D` with a random 2-torsion diagonal, every 4-tuple of indices with repeats, over Z/2, Z/4, Z/8 and Z/6; its calibration finds 24 mismatches in 144 cases with a nonzero 2-torsion diagonal of `B` and 5 of 5 with the Schur sign reversed mod 97. A scratch run before the merge also matched grok's `ZMod 2` case `[0,0,1,2]` and opencode's `ZMod 4` case `[0,1,3,0]`. The necessity claim is withdrawn; it stood in the brief and plan only, and the module and PR body assert none. Boundary: the owner's scope fixes alternating blocks, and dropping `hDd` needs the pairing lemma and a repeated-index case analysis, recorded as open |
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
1145 (merge 19d2d5b87) cites the theorem for formal target 2 of its A5 status note. The open hypotheses of this review
are pool rows A5F-230 (`hDd` removable) and A5F-231 (the canonical Pfaffian-adjugate form) in gororoba-infrastructure.

## Advisor

The Advisor read the five reports and the justifications above and confirmed rows 1, 2, 5 and 11. It sent back rows
3, 4 and 10 until the PR body and the deferral were in place, row 6 for a check of the control's rewrite, and row 7 for
the computed test and the adjugate wording. It also sent back row 12, whose refutation covered only the repository
rule and not the status note's table header. It required the full gate on the final head, and the Rocq result reported
against the head it compiled. Each of these items is resolved above or in the PR body.
