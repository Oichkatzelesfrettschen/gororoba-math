# Review record: the replay driver requires every module part, and the emoji pass

Branch `ci/replay-driver-module-parts`, tier T3. The driver `ci/replay_modules.lean` passed a file of the module system
whose `.olean.private` part was missing, although the `.olean` part holds each theorem as an axiom. Readers of the driver
and its gate: agy `gemini-4-neon-high` on `e961e750d` (A), opencode Iceman on `aec6258c4` (I). The paid DeepSeek reader did
not run: its weekly allowance was spent.

| Finding | Reader | Disposition |
|---|---|---|
| Bare `lean` in the new block fails without `lean` on PATH or under another `LEAN_SYSROOT` | A1 | Fixed: the driver runs through `lake env` |
| The missing server part is untested, and the good case reads the exit status alone | A2 | Fixed: both parts are removed in turn, and the good case needs its PASS line |
| `AGENTS.md` names Lean 4.38 before the skill holds it | A3 | Closed: the skill landed first |
| A failed compile, or a fixture without its parts, ends the block without a message of its own | I1 | Fixed |
| Mutant 1 of the digest check changes two lines, one in the new function | I2 | Fixed: the new function uses another variable name |

Checks on Lean 4.38.0-rc2: the new block passes, also with `LEAN_SYSROOT` of 4.35.0 in the environment; it exits 1 with the
earlier driver, with a driver that requires the private part alone, with a fixture that is no module and with one that
does not compile. The block ran by itself in a built `lean/` tree, where each of the 598 built library modules has both
parts and the driver passes a batch of 16. The full gate `sh ci/check.sh` and `ci/replay_gram_certificate.sh`: not run.

`ci/check_us_spelling.py` (sha256 `b027371c...5e59`) carries the bytes of the copy whose emoji pass was reviewed on its own
(T3, two readers, a hosted round, 43 self-test cases). Its successor (sha256 `305cfa2b...0d4d`, 45 cases) reads renamed files
whole, since a rename out of a listed path carried its emoji unseen, and leaves ASCII lines out of the match. Replayed here over 300 first-parent commits of `main`, it flags none.

The Advisor read last: it asked for the batch of library modules, the two fixtures that must fail, the comparison of the
checker's bytes and a search for digests that cite the changed files, which found none.
