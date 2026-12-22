# Review record: the levels at which the Cayley-Dickson tower over the p-adic numbers splits

Pull request 386, branch `lean/padic-splitting`. Tier T3 by the workspace guide (proofs under `lean/`).

Two readers read one brief (`brief.md` beside this file) at 97e6dbc5a: `agy` on gemini-4-neon-low, and the free `opencode-go/subq-savant-1.4-free` reader. Neither ran Lean. Savant's copy changed on disk while it read; it reviewed the committed version.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. `exists_dot_self_eq_zero_padic_iff` lists every isotropic level | holds | holds | holds |
| 2. `exists_mul_eq_zero_padic_iff` lists the levels with zero divisors | holds to level 3 | holds to level 3 | extended to every level |
| 3. The module docstring matches the theorems | false | matches except for the star hypotheses | fixed |
| 4. The helper lemmas are absent from the libraries | absent here; Mathlib not read | absent here; Mathlib not read | open for Mathlib |
| 5. Names state what they prove and do not collide | holds | holds | levels added to three names |

## Findings and dispositions

1. agy 1, the docstring named the zero divisors elementwise while the theorem gave existence only: fixed by `Tower.exists_mul_eq_zero_iff_dot_self_eq_zero`, for one fixed nonzero `x` at levels up to 3.
2. agy 2, the docstring passed through "`-1` is a square", which has no theorem: fixed; the text states the level-1 condition as proved.
3. agy 3 and Savant 2, five general p-adic lemmas public in `CayleyDickson`: fixed; they are private. Three theorem names now carry their level.
4. Savant 1, the star hypotheses are absent from the docstring: fixed. `starRingOfComm` satisfies them.
5. Savant 3, the `decide` over 512 triples has no stated size: fixed.
6. Savant 4, "norm" for `dot k x x`: fixed as "norm form".
7. agy's conjecture, that the list holds at every level: proved. `Tower.exists_mul_eq_zero_padic_iff` has no bound on `k`.
8. Savant's conjecture, that the least split level `k` is the least with `2 ^ k > s(F)` for the level `s(F)` of a field: not stated in Lean. Savant names the padding argument that proves it; it is a candidate for a later change.

## Measured

On the compute workstation, Lean 4.35.0 over the built library of 59b098c8, on the committed file (sha256 7b474c848a3b7ca91649f56cb735aca0e9df5073a45c3788f12202f1b02f7f4b):

- `lean -DwarningAsError=true` with the options of `lean/lakefile.toml`: exit 0.
- `#print axioms` of the two headline theorems, in a file that imports `GororobaMath` and the module: `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` on the module: exit 0.
- `sh ci/check.sh` and `ci/check_external_kernels.sh`: not run.
