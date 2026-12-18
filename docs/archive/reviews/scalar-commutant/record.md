# Review record: scalar commutant of the left tables for a cancellable 2

Pull request 364, branch `tower/scalar-commutant`. Tier T3 (proofs), read by `workspace/review_tier.py` of gororoba-infrastructure. The branch carries three commits that a Codex session left unpushed on `tower/left-commutant` (2026-12-16), cherry-picked onto `main` at 5bfb961d5 (owner, 2026-12-18: integrate and merge with the envelope witness), then 86e4f12de (the merge) and 984e937be (docstrings).

Readers, per the owner's ruling of 2026-12-18 (codex is out of usage until 2026-12-21, so no codex reader and no hosted `@Codex review` round): `agy` on gemini-4-neon-low and the free `opencode-go/subq-savant-1.4-free` reader on one brief (`brief.md` beside this file), then the Advisor. Both readers read 86e4f12de; neither could run `gh`, so neither read the pull-request body.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. `commute_leftTable_iff_of_isLeftRegular` has no hidden hypothesis and strictly extends `commute_leftTable_iff` | confirmed | confirmed | holds: the star instances are local to the proof, and over `ℤ` the hypothesis holds where `IsUnit 2` fails |
| 2. `leftEnvelope_int_ne_top` and the separation over `ℤ` | confirmed | confirmed | holds |
| 3. The merge keeps every result of the three commits that main lacks, removes only duplicates, and keeps the ledger entries | confirmed | ledger part confirmed; the per-commit check unverified (its shell refused `git log`) | holds on agy's per-commit reading |
| 4. Docstrings and PR body | docstrings confirmed; one nit | one overreach, one misdescribed docstring | fixed in 984e937be (below) |

Findings beyond the claims:

- agy: the ScalarCommutant bullet put `charTwo_nonscalar_commutant` under "`ZMod 2`, `k ≥ 3`", though it holds over every nontrivial ring of characteristic two at `k ≥ 1`. Fixed in 984e937be.
- Savant: "a scalar commutant does not give a full envelope without the semisimplicity that a field supplies" explains more than the proofs show. Fixed in 984e937be, which now states only the integer separation.
- Savant: the docstring of `commutes_mulLeft_a5_iff` (BasisExt) described the space, not the theorem. Fixed in 984e937be.
- Savant: `zmodTwo_nonscalar_commutant` states `k ≥ 3` though its proof works from `k ≥ 1`. Boundary: it is the instance at the levels where the commutant theorem otherwise holds, and the docstring now says so.
- Savant: `docs/archive/reviews/left-envelope/record.md` planned that the second branch to land would move the shared witness to `AssociatorWitness.lean` and keep the right-nucleus equivalence in `ScalarCommutant.lean`. Boundary, superseded here: `ScalarCommutant` imports `LeftEnvelope` for the matrix theorem and the integer control, so the witness reaches it with no move. A move would rebuild every importer of `AssociatorWitness` for no change of statement. The right-nucleus equivalence `commutes_mulLeft_e_iff` stays in `BasisExt.lean`, where the Codex commits placed it beside the other basis-extension lemmas.

Second round: `agy` on gemini-4-neon-low read `git diff 86e4f12de 984e937be` (`brief-2.md` beside this file) and confirmed its three claims. The commit changes docstrings only, each states what its theorem proves, and every line fits 100 columns. It noted that the two characteristic-two controls are existential statements whose witness the proof names, which is how the docstrings describe them.

Measured on the compute workstation (Lean 4.35.0): `lake build --wfail` of both modules exits 0 with no warning, and the scoped `#audit_axioms` reports ScalarCommutant 22 declarations and LeftEnvelope 31, with 0 outside the allow list. The full gate result is in the pull-request body and the `lean-full-gate` status.
