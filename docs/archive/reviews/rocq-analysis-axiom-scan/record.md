# The pull-request scan of rocq/analysis

Pull request 387. No workflow compiles `rocq/analysis`, whose sources import rocq-mathcomp-analysis, and the changed
tier of the Rocq gate had no ledger arm for it, so an added `Axiom` or `Admitted` passed every hosted check. A reader of
pull request 385 found the gap. Tier T3 (`ci/`).

## Passes

| Pass | Reader | Commit | Outcome |
|---|---|---|---|
| 1 | `agy` on `gemini-4-neon-low` | d45385a3 | report |
| 1 | `opencode-go/subq-savant-1.4-free` at high | d45385a3 | report |
| 2 | `zai-glm-5-3-flash-vibe-free` through vibe, the owner's choice | cc53054f | report |
| counsel | the Advisor | cc53054f | findings 11 to 14 |
| last | the Advisor | ce922a0a | finding 19; no defect in the word scan or the assumption scan |
| hosted | `@Codex review` | d152237b | finding 20 |
| delta | `agy` on `gemini-4-neon-low` | f450fea2 | finding 21 |

Each brief stated its claims with a falsifier: that the scans reject each form of assumption and admission on every path
past the skip, that moving the path-to-ledger mapping into `ledger_of` changes no other tree's verdict, that each
calibration can fail, that the unaltered tree passes, and that the guides state the scope exactly.

## Findings

| # | Finding | Reader | Disposition |
|---|---|---|---|
| 1 | An axiom that an import brings passes | agy | Boundary: a textual scan cannot see it; `AGENTS.md` names it |
| 2 | `modules.order` is not compared with the sources | agy | Fixed in cc53054f |
| 3 | `Axiom` alone on its line, or after an attribute block that spans lines, passes | agy, Savant | Fixed in cc53054f |
| 4 | A compiler warning passes | agy | Boundary: nothing hosted compiles the tree |
| 5 | A script comment leaves this tree out of the ledger rule | agy | Fixed in cc53054f, reworded in 8d373971 |
| 6 | A proof the kernel rejects passes, and the guide omits it | Savant | Fixed in cc53054f: the guide names it; the check stays on demand |
| 7 | `docs/plans/gram-rocq-measure.md` keeps the tree outside the hosted set | Savant | Boundary: that paragraph is about compilation |
| 8 | A new tree without a ledger has no assumption arm | Savant | Boundary: `ci/rocq_inventory.sh` must name its sources, and its uncompiled list accepts one without a ledger |
| 9 | `--plan` stops before the scans | Savant | Boundary: documented purpose; the job then runs the tier without it |
| 10 | "Every run" in `docs/landing.md` is imprecise on the skip path | Savant | Boundary: the same paragraph states the skip |
| 11 | `Context` outside a section passes | Savant, Advisor | Fixed in 8d373971, after a planted run passed |
| 12 | `Declare Module` of an imported module type passes | Savant, Advisor | Fixed in 8d373971, after a planted run passed |
| 13 | `Admit Obligations` passes | Advisor | Fixed in 8d373971, after a planted run passed |
| 14 | Finding 8 was first labeled refuted | Advisor | Fixed: a boundary, as above |
| 15 | The sources of `rocq/open` outside its project file have no ledger arm, and a comment says each source has one | GLM | Fixed in 8d373971 for the comment; the arm is a Boundary, unchanged by this pull request |
| 16 | An `Unset ... Checking` split over two lines passes | GLM | Fixed in 8d373971 |
| 17 | The calibrations test the functions and not the calls to them | GLM | Boundary: the planted runs below exercise the calls |
| 18 | `docs/layout.md` omits the kernel-check switch-offs | GLM | Fixed in 8d373971 |
| 19 | `grep -o` is outside POSIX and the script header omits it | Advisor | Fixed: the header names it |
| 20 | A comment between `Declare` and `Module`, or inside an `Unset ... Checking`, hides the command from the word scan | hosted Codex | Fixed in f450fea2 by reading the text without comments; finding 21 replaces that fix |
| 21 | A string that holds `*)` or `(*` defeats the removal of comments, and both commands pass again | agy, delta read | Fixed: each pattern is one word (`Declare`, `Checking`), which neither a comment nor a string can split; `Declare Instance`, unseen until then, falls under it |

A declaration by `Variable`, `Hypothesis` or `Context` that follows another sentence on its line stays unseen;
`ci/rocq-declared-axioms.awk` states that limit.

## Measured on the final script

Each result is predicted before its run (Rocq 9.3, `ROCQ_JOBS=2 sh ci/check_rocq.sh --changed --base origin/main`). The
assumption scan prints the same lines as the script of `main` on all 634 tracked Rocq sources.

| Case (throwaway commit on `rocq/analysis/GramAtom.v` unless named) | Exit | What rejects it |
|---|---|---|
| unaltered tree | 0 | passes, no tree compiled |
| `Axiom planted_axiom : False.` | 1 | the word scan |
| the same axiom with its line added to the ledger | 1 | the word scan |
| `Axiom` with its name on the next line | 1 | the word scan |
| an `Axiom` after `Qed.` on one line | 1 | the word scan |
| `Admit Obligations.` | 1 | the word scan |
| `Declare Module M : T.` | 1 | the word scan |
| `Unset Guard` with `Checking.` on the next line | 1 | the word scan |
| `Declare Instance i : T.` | 1 | the word scan |
| `Declare (* "*)" *) Module M : T.` | 1 | the word scan |
| `Unset Guard`, a comment holding `"*)"` over two lines, `Checking.` | 1 | the word scan |
| `Declare Scope planted_scope.` | 0 | the scan accepts it (script cut after the scan) |
| `Variable planted_variable : nat.` after the section | 1 | the ledger scan, as `GororobaAnalysis.GramAtom.planted_variable` |
| `Context (h : False).` after the section | 1 | the ledger scan |
| `Variable` with its name on the next line | 1 | the ledger scan |
| `Admitted.` | 1 | the admission scanner |
| `modules.order` names another module | 1 | the inventory check |
| script: the `rocq/analysis` arm removed | 1 | the ledger calibration |
| script: the arm and its calibration row removed | 1 | the ledger calibration |
| script of `main`, planted `Axiom` or `Admitted`, cut after the scan | 0 | nothing: the gap |
