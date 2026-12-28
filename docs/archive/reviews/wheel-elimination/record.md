# Wheel elimination over a field: review

Pull request 408, tier T3 (a path under `lean/` and `ci/`). Two readers read 868e43430 on one [brief](brief.md) of six
claims: `agy` on gemini-4-neon-low, and opencode on subq-savant-1.4-free at high effort, which had no shell. The fixes
are in 3df5fe2b0.

| # | Finding | Raised by | Disposition |
|---|---|---|---|
| 1 | The comparison rejects two mutated references and none of them changes the loop | Savant | Fixed: a third reference starts every elimination pass one row late and differs on 9907 of 19076 systems |
| 2 | An elimination pass that starts at the column after the pivot column returns the same output | agy, Savant | Boundary: the entry below the pivot is never read again, so that edit is an equivalent program and no comparison can reject it |
| 3 | A docstring of `WheelZeroPivot.lean` says that a term vanishes where it becomes bottom | Savant | Fixed: the sentence names the pair that results |
| 4 | `compare_wheel_elimination.py` exits 1 both for a difference and for a crash | Savant | Fixed: a difference exits 3, and the shell wrapper accepts that status alone from a mutated reference |
| 5 | The comparison holds no system of size 0 | Savant | Boundary: the theorems hold for every n, and at n = 0 both programs return the empty vector |

Findings: 5. Fixed 3, boundary 2. The first reader confirms all six claims. The second confirms claims 1 to 5 and finds
the one defect of claim 6, finding 3. The Advisor, last among the local readers, found nothing that changes a result.

## Checks on the reviewed files

Under Lean 4.35.0 and Mathlib v4.35.0, both modules build with `--wfail`, their axioms lie inside the allow list, and
`leanchecker` replays each. The comparison agrees on 19076 systems (3057 components at infinity, 36181 at bottom), and
rejects `mutant-inverse` (1936 systems), `mutant-meadow` (13213) and `mutant-loop` (9907).
