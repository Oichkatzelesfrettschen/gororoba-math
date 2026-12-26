# Review record: the square of the octonion associator map

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/OctonionAssociatorSquare.lean` and its
import in `lean/GororobaMath.lean`.

Checks on Lean 4.38.0-rc2 with the packages at the manifest revisions: `lake build --wfail` of the
module (297 s), the scoped `#audit_axioms` (none outside the allow list), `ci/replay_modules.lean`
on the module (PASS, 10 s), a search of the library for the new declaration names (each declared
once) and `sh ci/check.sh --quick`. `#count_heartbeats` measured the coordinate identity at 2180352
heartbeats; the declaration raises the limit to 3000000. The identity was first fitted and checked as
an exact polynomial identity in SymPy, and T^2 had eigenvalues -4G four times and 0 four times at
four real samples. Over F_13, G = 0 on all 200 samples of the row of nullity 6 and on 12 of 200
samples of the generic row, all of nullity 4. The full gate is not run.

Attempts after the module: the generic row closes in the case G != 0 and leaves the goal
`finrank (assocSpace K 3 a' b') ≤ 4` under G = 0; the row of nullity 6, through rank-nullity,
leaves `finrank (range (associatorMap K 3 a b)) ≤ 2`.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| The nullity bullet omits 2 != 0; over F_2, x = (1 + e_1, 1 + e_2) is null with re a = 1 and G = 1 and has nullity 8 | Sonnet reader (free opencode rows at their limit), on b8eb6c2d | survives | the bullet and the prose state 2 != 0 and name the F_2 point |
| The span and dimension bullets do not say that a and b are pure | same | survives | the bullets say so and name assocSpace_sub_re for the general case |
| The main results omit associator_associator_coords | same | survives | listed |

The reader confirmed the closed form at 3000 random triples over the integers and each of F_2, F_3, F_5, F_7 and F_101, and G = N(pure part of a' b') at every sample. The fixes change only the module docstring, so the build, audit and replay verdict of b8eb6c2d stands.
## Memory repair: one declaration per coordinate, in two modules

Tier T3. The nightly lean run on main ended "Terminated" on the 16 GB hosted runner, which matched
the module's measured peak of 20.45 GB with four threads. The change keeps the statement of
`associator_associator_coords` and moves its eight coordinate identities into
`OctonionAssociatorSquareRe` and `OctonionAssociatorSquareIm`, four declarations each, every one
elaborated without `Elab.async` under a scoped `maxHeartbeats 400000` (measured 302469 to 304516).

Checks on a 16 GB, four-core cloud host with Lean 4.38.0-rc2 and the packages at the manifest
revisions:

- `lake build --wfail` through OctonionAssociatorRows: exit 0, no build process above 7.75 GB.
- Scoped `#audit_axioms` on the three modules: 15, 5 and 8 declarations, none outside the allow
  list.
- `ci/replay_modules.lean` on Re, Im, Square and Rows: exit 0.
- `sh ci/check.sh --quick`: exit 0.

Measured on the way:

- One module of eight declarations elaborated in parallel reached 14.45 GB before the out-of-memory
  killer stopped it.
- Run one at a time, the same eight peaked at 11.81 GB.
- The compiled Re module is 84 KB.

The full gate runs as a dispatched lean run on the pull-request head.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| At 11.81 GB a cold full build can schedule the module beside GramQuarticLevelFive (6.2 GiB), a GramSixthRows module or Clifford.ZeroEight on the four-core runner, so the stated headroom is too small | agy, Neon high, on ff27cb1b5 | survives | split into two modules of four; no build process exceeds 7.75 GB |
| "the kernel" in the comment reads as Lean's kernel, not the out-of-memory killer | same | survives | reworded |
| The residual risk names two of the split modules at once, which their import chain rules out, and omits one of them beside the heavy siblings | opencode `auto-t3` (iceman), on d0c09f4f3 | survives | the pull-request body states the cross-module case |
| The comment states the memory mechanism without its evidence | same | survives | the comment states the measured growth |

Both readers confirmed the unchanged statement, the definitional `change` to the two named
sides, the exact cover of the eight coordinates by the `CayleyDickson.ext` tree and the scoping of
every option. The comment edit after the build changes no code, so the verdict of d0c09f4f3 holds
for the head.
