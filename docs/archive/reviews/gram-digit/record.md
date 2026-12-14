# Bounded digits for Gram certificates

## Scope and disposition

The T3 brief at 17cff6324 asks reviewers to challenge the carry
bounds, clipping, missing rows, opposite signs, generator controls
and the route from a subtree to the original acceptance predicate.
The acting review checks the prefix induction. Its count stays below
257, and only a full count exposes the sum of signed values. The
middle digit stays below 512 d + 1. The implication uses the stricter
range check in one direction. Savant reaches its time limit and the
free GLM sandbox lacks its keyring backend. Neither gives a verdict.

Neon medium raises five points.

- Lean 4.35.0 accepts `ite_eq_left` and treats the older `if_pos`
  spelling as deprecated. The warning-fatal build settles the name.
- Commit 9bed5655f tests the lower parent boundary. With d = 5,
  numerator -5 passes and -6 fails despite the same clipped bias.
  A separate zero-scale case isolates positivity. The signed pair
  at key 9 in `sparse` already tests two signs at magnitude 7 with
  d = 5. The `balanced` examples isolate population and absence.
- The absolute value comparison and radix expression cost reductions.
  The paired runs below include both. They support a net timing gain
  on these inputs. They do not identify the cost of each operation.
- The two signs give different charges. Both cases expose the same
  `t.find` expression after the numeric split. The proof `fee_eq`
  identifies that result for each sign. Cache sharing remains an
  implementation detail.
- The domain is explicitly `Fin 256`. A new domain needs a new carry
  proof. The documentation distinguishes the guard in `Digit.check`
  from its use in `Digit.sound`.

## Verification

Lean 4.35.0 builds the checker with warnings fatal. The audit covers
the upper digit boundary, both signs, missing children, zero scale,
clipping and the contraction bound. `Digit.sound`, `Digit.all_sound`
and `Seventh.numbered_accepts` use only propext, Classical.choice and
Quot.sound. The digit and numbered fold modules replay independently
against their imports.

Run `ci/gram_fold.py --orbit I --sample 96` with and without `--fused`.
Name the final sample assertion `tested` for independent replay.
Use the same imports and tree for each pair. Compile each with
`lake env lean -DwarningAsError=true -DmaxHeartbeats=1000000 -R "$out" -o "$out/$name.olean" "$out/$name.lean"`.
Replay each with
`LEAN_PATH="$out" lake env lean --run ../ci/replay_modules.lean "$name"`
from lean/. The two controls require sample mode and exclude each other.

| Orbit | Pair compile (s) | Digit compile (s) | Pair replay (s) | Digit replay (s) |
|---|---:|---:|---:|---:|
| 2 | 16.688 | 13.375 | 14.481 | 10.483 |
| 41 | 19.182 | 15.876 | 13.677 | 10.468 |

Compilation runs pair then digit for index 2 and digit then pair for
index 41. Replay reverses the order. Each cell contains one wall time
including startup. The total falls from 64.028 to 50.202 seconds.
Orbit 41 parts 0 and 120 together with a conditional root join compile
in 26.731 seconds at the default heartbeat limit and replay in 22.880
seconds. The join assumes all subtree checks. It confers no orbit credit.

A finite comparison decodes every Rocq cell and checks all 277,816
state keys, populations and numerators against the generated inputs.
Every numerator fits the scale. An external integer calculation checks
the digit equation, contraction and error bound for all 71,120,896
rows grouped by parent. Removing row zero from each sum changes its
low digit. These checks share the tables. The theorem still requires
all 43 accepted imports and the final assembly.
