# Laws of the Cayley-Dickson sign function: review

Pull request 414, tier T3 (paths under `lean/` and `ci/`). Two readers read f9a479912 on one [brief](brief.md) of eight
claims: `agy` on gemini-4-neon-low, and opencode on subq-savant-1.4-free at high effort, which had no shell. Both confirm
claims 1 to 5 and the theorem of claim 6, and find the same kind of defect in claims 7 and 8: a sentence wider than its
theorem. Every fix edits a docstring, a ledger note or a document; the declarations keep their text.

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

Findings: 8. Fixed 7, boundary 1.

## Checks

Under Lean 4.35.0 and Mathlib v4.35.0 all six modules build with `--wfail`, their axioms lie inside the allow list, and
`leanchecker` replays each. Those runs precede the docstring edits above.
