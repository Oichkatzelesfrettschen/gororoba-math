# Review record: Lean operator identity of the newest-unit lift on pure halves

Pull request 370, branch `cayleydickson/newest-lift-operator`. Tier T3 (a proof under `lean/`).

The readers follow the owner's ruling of 2026-12-18: codex is out of usage until 2026-12-21, so this round has no codex reader and no hosted `@Codex review` round. `agy` on gemini-4-neon-low and the free `opencode/subq-savant-1.4-free` reader read one brief (`brief.md` beside this file), and the Advisor reviews last. Both readers started on 8daf10a90. The docstring fix 7220a09f4 landed in the worktree while Savant still read, so Savant's line numbers mix the two heads. Neither reader could run Lean. Savant could not read gororoba-quantum and compared the identity with the brief's quotation of the source README.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. `newest_lift_operator` states the README operator identity under exactly x ⟂ 1 and x ⟂ i | holds; sign, transpose and argument order match | holds; checked by hand and on three quaternion samples with non-pure y | holds |
| 2. Stating it on `mk c e` loses no generality | holds (structure eta) | holds (`OrderThree.exists_mk` by rfl) | holds |
| 3. No associativity or alternativity enters; the field statement elsewhere | refuted in part: `AnnihilatorBound` states the product over a field, not an ordered field | same | fixed in 7220a09f4 |
| 4. Naming, placement and docstrings follow the guides | holds | holds; the `Kaplansky` import is unused | import removed in the commit after 7220a09f4 |

## Findings and dispositions

1. agy claim 3 and Savant other defect 1, "ordered field": fixed in 7220a09f4. The docstring names `Tower.iota_mul_mk_of_star_eq_neg`, stated over `[Field K] [StarRing K]` with star hypotheses.
2. Savant other defect 2, the unused public import of `GororobaMath.CayleyDickson.Kaplansky`: fixed by removing it. A draft carried its own copy of the polarization, which `PureDoublingTransport` already holds under the same name; the draft switched to that lemma before the readers started, and the import outlived it.

## Measured

On the compute workstation, Lean 4.35 with the Mathlib of the shared build tree, under a 2 GB memory scope:

- `lake env lean -DwarningAsError=true GororobaMath/CayleyDickson/NewestLiftOperator.lean` exits 0 on the final source (sha256 19062c348b4a662b…), 6 s with warm imports and 67 s cold.
- `#print axioms` of `newest_lift_operator`, `newest_mul_mk` and `dot_star_right_of_re_eq_zero`: `propext`, `Classical.choice`, `Quot.sound`.
- The full `lake build --wfail` and the scoped `#audit_axioms` run in the hosted `build` job.

## Scope

The identity is the first Lean step of finding A5-757. The value identity R((x, ix)) = 4R(x) − 8, which needs the Frobenius norm of the Gram matrix, and the curvature statements stay open, so the claims row stays owed.
