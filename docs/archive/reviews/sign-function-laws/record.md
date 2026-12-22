# Laws of the Cayley-Dickson sign function: review

Pull request 414, tier T3 (paths under `lean/` and `ci/`). Two readers read f9a479912 on one [brief](brief.md) of eight
claims: `agy` on gemini-4-neon-low, and opencode on subq-savant-1.4-free at high effort, which had no shell. Both confirm
claims 1 to 5 and the theorem of claim 6, and find the same kind of defect in claims 7 and 8: a sentence wider than its
theorem. A third reader, a Claude model with a shell, read the statements of all six
modules and refuted none; its exact checks ran 3,120 pairs of the rank rule over F_3, F_5 and F_7 at levels 2 to 4 with an
independent product, without an exception. Findings 1 to 8 change a docstring, a ledger note or a document alone; finding 9
adds a theorem.

| # | Finding | Raised by | Disposition |
|---|---|---|---|
| 1 | The note of A5-770 names the failure for a subgroup of two elements and cites no theorem for it | agy, Savant | Fixed: the row cites `odd_card_negSign_two_elements` |
| 2 | "A vanishing power" and "the index 2 of a nilpotent" are wider than the left and right powers of the theorems | agy, Savant | Fixed in the docstring and in `docs/literature-crosswalk.md` |
| 3 | The note of A5-767 calls the 7,056 pairs of the source instances of the rule | Savant | Fixed: the note calls the enumeration a check that no theorem states |
| 4 | `C_z` is called left multiplication, and it is the block at the nonzero indices | Savant | Fixed in the docstring |
| 5 | `negSign`, a Boolean, is identified with `cd_sign`, which is 1 or -1 | Savant | Fixed: the docstring names `Tower.sign` and `PythonSign.cdSign_eq_sign` |
| 6 | The introduction of `SignTableCounts` states the counts without `2 ≠ 0` and `n ≥ 2` | Savant | Fixed |
| 7 | The two kernel evaluations state no cost | agy | Fixed: the module builds in 5 seconds |
| 8 | The brief's claim 6 omits `2 ≠ 0` and `I * I = -1` | Savant | Boundary: the theorem and its docstring carry both hypotheses; the brief was too short |
| 9 | Rows A5-661 and A5-765 also speak of (x x)(x x) = 0, a bracketing outside the left and right powers | cross-reader | Fixed: `SignTable.iterate_mul_self_eq_zero_iff` covers every iterated square |
| 10 | For o + c in H the parity law holds for every sign table, by counting | cross-reader | Boundary: the theorem covers all o and c; for o + c outside H, 2,560 of 4,480 blocks of random tables at n = 3 are odd, so that case is specific to the tower |
| 11 | `2 ≤ n` is stronger than the square-zero count needs | cross-reader | Boundary: at n = 1 the count is 1, and the statement keeps the range of its source |

Findings: 11. Fixed 8, boundary 3. The Advisor, last among the local readers, found no wrong result.

## Checks

Under Lean 4.35.0 and Mathlib v4.35.0 all six modules build with `--wfail`, their axioms lie inside the allow list, and
`leanchecker` replays each. The theorem of finding 9 joined `SignTableCounts` after that run: the hosted `build` check
compiles and audits it, and its replay belongs to the full gate.
