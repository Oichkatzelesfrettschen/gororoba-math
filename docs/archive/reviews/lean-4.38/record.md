# Review record: the library on Lean 4.38.0-rc2

Pull request 415, branch `toolchain/lean-4.38`, tier T3. Two readers read one
brief of six claims: `agy` on gemini-4-neon-low, and the free
`opencode-go/subq-savant-1.4-free` reader, which reads files and can run
neither git nor Lean. The owner took no further reader.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. Declaration headers keep their statements | holds | no diff read | holds, see Coverage |
| 2. The ports differ from their sources as their notices say | holds | holds | holds |
| 3. The replay function is held to its digest | holds | digest stops early | fixed, see 1 |
| 4. Five linters are off and none hides an unsound proof | two could stay on | holds | boundary, see 2 |
| 5. Documents give the 4.38 replay command | holds | holds | holds |
| 6. No construct that widens the trusted base enters | holds | holds, limits not compared | holds, see Coverage |

## Findings and dispositions

1. Savant, the digest of `replayFromImports` ends at the first blank line, so
   a statement after one, or an attribute above the function, changes the
   compiled code under an unchanged digest: fixed in 31401cc1. The extraction
   runs to the next line that starts in column 0, the driver may hold no
   attribute and no syntax extension, and the gate rejects three changed
   copies: one character, a statement after a blank line, an attribute.
2. agy, `linter.longDeclaration` and `linter.style.numericProjections` could
   stay on if the modules were rewritten: boundary. A build with the five
   options removed gives 595 warnings: 538 in 45 modules, 39 in 6, 14 in 6,
   3 in 2 and 1 in 1. Eight of the 45 and three of the 6 are cited by digest.
   The other modules could be rewritten; that is a style change of its own
   and stays out of a toolchain move. The reasons in `lean/lakefile.toml`
   named the cited modules alone and now give the counts.

## Coverage

Savant read no diff, so claims 1 and 6 rest on agy and on a script that
compared every declaration header of the changed modules with main. It lists
one definition that gains `noncomputable` (`plane` of `ComplexAxis`) and
three headers of `FiberCone/HilbertFunction` that gain a type ascription on
the same term.

## Changes after the readers

The replay function moved from its v4.35.0 text to its last upstream version,
commit 4e48c961a of lean4, which also rejects a module whose constant names
disagree with its constants. Four modules that main gained during the review
were brought to the new Mathlib.
`ci/check_external_kernels.sh` required `nanoda_bin`, which 4.38.0-rc2 no
longer bundles (upstream PR 16903, until nanoda follows the kernel changes of
PR 14977). On this one toolchain the script runs con-leche and con-ron and
says that nanoda did not run; on any other a missing checker is an error.
Neither reader saw this change.

The full gate on c755c25e stopped at the scan for repeated names. Lean 4.38
generates `match_N.congr_eq_N` (180 repetitions) and
`_sparseCasesOn_N.else_eq` (2) in each module that needs them. The scan now
counts these two forms as generated under a parent of that kind and without a
declaration range; five guards fix what it accepts and rejects.

The full gate on f1c44f3d stopped at the known-bad fixture of the axiom
audit: Lean 4.38 refuses `native_decide` unless `trustEvalAsAxioms` is set.
`lean/AuditFixture.lean` sets it for that one theorem, and the audit still
rejects the theorem by its axiom.

## Advisor

The Advisor read the change twice: on its cited files, the head the gate
reads and the external kernels, and again after the fixture change, when it
asked that the comparison of the gate with the new audit output be read
before the next run (it looks for four names and no count), that the fixture
comment name the measured version (2add1f2d), and that the cited files and
the open nanoda run stand in the pull request.

## Gate

On ae3879a2, the head before a comment-only change: `sh ci/check.sh` in full
passed, with 524 modules built without a warning, no declaration outside the
axiom list and 524 modules replayed; `sh ci/check_external_kernels.sh` passed,
with all 117 headline theorems accepted by con-leche and con-ron, and nanoda
not run.

## Hosted Codex round

3. On fc08beb8, `ScalarMutation.lean` and other sources cited by sha256
   change their bytes, against the pinned-bytes rule: the owner decided on
   2026-12-23 that a toolchain move edits cited Lean sources in place, and
   `AGENTS.md` states that exception. A scan of the digests in the three
   repositories finds 19 changed files with 48 citations, not the 13 named
   before: 40 citations name a commit within three lines, four elsewhere in
   the same file, and four stand in review records of the change that made
   the cited version. No declaration header of the 19 changes (Coverage).

## Hosted build

The job `build` was stopped in five runs with "The runner has received a
shutdown signal" or a lost connection, four of them after 17 minutes with
357 to 362 of the modules built. A new toolchain has no saved build tree, so
the job compiles every module on a runner with 16 GB. Peak private memory of
the 32 modules in flight in the four runs, measured one at a time on the
compute workstation: `Clifford.ZeroEight` 13.4 GiB,
`CayleyDickson.GramQuarticLevelFive` 6.2 GiB, each other at most 1.1 GiB.

In `ZeroEight` the theorem `chi_sep` compared 65,536 pairs by kernel
evaluation: 9.0 GiB on Lean 4.35.0 and 13.3 GiB on 4.38.0-rc2. Its proof now
reads the bits of a monomial from its eight signs (`testBit_eq_chi`, 2,048
evaluations). The statement is the same, and the module takes 3.9 GiB and 28 s
in place of 13.4 GiB and 72 s.

With that proof the runner built all 524 modules in 46 minutes (07a4ba1d),
and the job then reached its limit of 95 minutes inside the axiom audit, which
took 30 seconds on 4.35.0. Lean 4.35 stored the axioms of imported
declarations in the compiled files; the `collectAxioms` of 4.38 walks the
whole dependency graph at each call, once for each of 23,201 declarations.
`lean/AxiomAudit.lean` now makes one walk from all of them and lists single
declarations only when that walk leaves the allow list. On the compute
workstation it takes 19 s with the same summary line; the old form was not done after
9 minutes. The fixture (6 of 6 declarations rejected, `sorryAx`, a declared
axiom, `native_decide` and a private `sorry` among them) and the unknown root
still fail.

`lean-action` saved the downloaded packages, 2.2 GB, for each commit of a pull
request, and five such entries displaced the build tree of `main` from the
10 GB cache, which made unrelated pull requests compile every module. Both
workflows turn that saving off.
