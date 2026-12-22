# The tower with doubling parameters: review

Pull request 413, tier T3 (paths under `lean/` and `ci/`). Two readers read 703c54321 on one [brief](brief.md) of eight
claims: `agy` on gemini-4-neon-low, which confirms all eight and finds no defect, and opencode on subq-savant-1.4-free at
high effort, which had no shell and finds no defect in a proved statement. Both check products at levels 2 and 3 by hand. A third reader,
a Claude model with a shell, compared the product with its Rust and Rocq sources and refuted no statement.

| # | Finding | Raised by | Disposition |
|---|---|---|---|
| 1 | "Over every commutative ring" is false for a ring with a nontrivial star: level 2 over the complex numbers with conjugation is not associative | Savant | Boundary: the brief omits the convention; every module docstring and statement carries `TrivialStar`, and each commutative ring has that star |
| 2 | The brief's claim 4 omits `Nontrivial R` | Savant | Boundary: the theorem carries it |
| 3 | No run shows that the seeded comparison holds a zero parameter | Savant | Fixed: the generator stops without one; the present cases hold the count named below |
| 4 | The 18 idempotents at a zero parameter are no theorem | Savant | Boundary: the docstring calls them an enumeration and names its source; Savant recomputes 18 by hand |
| 5 | The statement cell of A5-763 is wider than the theorems | Savant | Boundary: that cell quotes the source row, and the note names the nonzero parameters and the open part |
| 6 | `card_mul_self_eq_zero_of_isSquare` reads 0 = 0 for an infinite ring at k >= 1 | cross-reader | Fixed: the docstrings limit its content to finite rings and name the theorem that holds for infinite ones |

Findings: 6. Fixed 2, boundary 4. The Advisor, last among the local readers, found no wrong result.

## Checks

The seeded cases are 90 products on 29 distinct parameter vectors, 18 of them with a zero entry. Under Lean 4.35.0 and Mathlib v4.35.0
the four modules and the library root build with `--wfail`, their axioms lie inside the allow list, and `leanchecker`
replays each module. The comparison with the Rocq split tower agrees on 1,116 coordinates and rejects reversed parameters.
