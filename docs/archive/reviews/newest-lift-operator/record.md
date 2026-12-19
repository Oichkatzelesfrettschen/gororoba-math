# Review record: Lean operator identity of the newest-unit lift on pure halves

Pull request 370, branch `cayleydickson/newest-lift-operator`. Tier T3 by the workspace guide (a proof under `lean/`); `workspace/review_tier.py` was not run on this diff.

The readers follow the owner's ruling of 2026-12-18: codex is out of usage until 2026-12-21, so this round has no codex reader and no hosted `@Codex review` round. `agy` on gemini-4-neon-low and the free `opencode/subq-savant-1.4-free` reader read one brief (`brief.md` beside this file), and the Advisor reviews last. Both readers started on 8daf10a90. The docstring fix 7220a09f4 landed in the worktree while Savant still read, so Savant's line numbers mix the two heads. Neither reader could run Lean. Savant could not read gororoba-quantum and compared the identity with the brief's quotation of the source README.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. `newest_lift_operator` states the README operator identity under exactly x ⟂ 1 and x ⟂ i | holds; sign, transpose and argument order match | holds; checked by hand and on three quaternion samples with non-pure y | holds |
| 2. Stating it on `mk c e` loses no generality | holds (structure eta) | holds (`OrderThree.exists_mk` by rfl) | holds |
| 3. No associativity or alternativity enters; the field statement elsewhere | refuted in part: `AnnihilatorBound` states the product over a field, not an ordered field | same | fixed in 7220a09f4 |
| 4. Naming, placement and docstrings follow the guides | holds | holds; the `Kaplansky` import is unused | import removed in 7a2245a40 |

## Findings and dispositions

1. agy claim 3 and Savant other defect 1, "ordered field": fixed in 7220a09f4. The docstring names `Tower.iota_mul_mk_of_star_eq_neg`, stated over `[Field K] [StarRing K]` with star hypotheses.
2. Savant other defect 2, the unused public import of `GororobaMath.CayleyDickson.Kaplansky`: fixed in 7a2245a40. A draft carried its own copy of the polarization, which `PureDoublingTransport` already holds under the same name; the draft switched to that lemma before the readers started, and the import outlived it.

## Measured

On the compute workstation, Lean 4.35 with the Mathlib of the shared build tree, under a 2 GB memory scope:

- `lake env lean -DwarningAsError=true GororobaMath/CayleyDickson/NewestLiftOperator.lean` exits 0 on the final source (sha256 19062c348b4a662b…), 6 s with warm imports and 67 s cold.
- `#print axioms` of `newest_lift_operator`, `newest_mul_mk` and `dot_star_right_of_re_eq_zero`, appended to a copy of the final source: `propext`, `Classical.choice`, `Quot.sound`.
- The hosted `build` job runs `ci/check.sh --build`: it compiles the changed modules and those that import them, the root included, and audits the axioms. The kernel replay belongs to the workstation `lean-full-gate`, not run for this change.
- The body of 8daf10a90 counts four declarations: the draft then carried its own polarization lemma, removed before the readers started. The final file holds three.

## Scope

The identity is the first Lean step of finding A5-757. The value identity R((x, ix)) = 4R(x) − 8, which needs the Frobenius norm of the Gram matrix, and the curvature statements stay open, so the claims row stays owed.
