# Review record: pull request of the E_A and E_B derivation

Head under local review: 8ff354e9f. Brief: `pr-review-brief.md` beside this file (the opencode run added one
paragraph naming a staged copy of the diff and the reference, since its file tools read only inside the worktree).
Readers, each read-only, with the tree unchanged after its run: `codex` on gpt-daybreak-blue-latest at medium effort
(reviewer), `agy` on gemini-4-neon-medium (red-teamer), and, at the owner's choice for this pull request, `grok` on
grok-4.7 at high effort and `opencode` on opencode-go/glm-5.3 (reviewers). A first opencode run started outside the
worktree read nothing and is not counted. The Advisor reviewed last. Raw reports stay in the session's ignored files.
Fixes land in ec9427c81 (complex bound, wording, widened hypothesis), 67b89bd4f (pre-existing simp lists restored)
and a5830cac5 (axis chart, claims row, this record). The Advisor column gives its verdict on each
justification.

| # | Finding | Readers | Disposition | Evidence | Advisor |
|---|---|---|---|---|---|
| 1 | The drop bound ranges over real final vectors; Bob's local unitaries are complex, so the optimum over `U(2)` is unstated | all four | survives: fixed | `re_energy_complex` splits the energy of a real matrix on `z = x + i y` into its energies on `x` and `y`; `bobShift_energy_nonneg_complex` and `bobDrop_upper_complex` bound every complex final vector; the real rotation attains the bound (`bobDrop_attained`) | confirmed; the landed bound is per branch on Bob's local energy, and total drop equals local drop for `bobRot` only |
| 2 | Normalized forms take `k ≠ 0`, narrower than the set `k ≠ 0 ∨ h < 0` where `g ⬝ᵥ g > 0`; on `k = 0, h ≥ 0` `groundVec` is zero | all four | survives: fixed | hypothesis widened to `k ≠ 0 ∨ h < 0` (`groundVec_dotProduct_self_pos`); the axis `k = 0, h ≥ 0` uses `axisVec = \|00⟩`, with `injected_derived_axis` (`E_A = h`), `bobDrop_axis` (`E_B = 0`) and `bobDrop_upper_axis_complex` | confirmed; `k ≠ 0 ∨ h < 0` is exactly where `g ⬝ᵥ g > 0`; on a second reading, `\|00⟩` is a null vector of `hamiltonian h 0` for `h ≥ 0` (`diag(0, 2h, 2h, 4h)`), and the two charts together cover every real `(h, k)` |
| 3 | "At `h = 0` the ground space is two-dimensional" fails at `h = k = 0` | codex, agy, grok | survives: fixed | `hamiltonian 0 0` is zero; the Scope paragraph reads `h = 0, k ≠ 0` | confirmed |
| 4 | "lowers ... by `dropAtAngle`" misleads: at `θ = π` the value is `-2C < 0` | codex, opencode | survives: fixed | Key theorems and the `bobDrop_at_angle` docstring name the signed decrease | confirmed |
| 5 | The bound's factor is `E_B (v ⬝ᵥ v)`, not `E_B` or "times the norm" | grok | survives: fixed | Key theorems bullet and both `bobDrop_upper` docstrings name the squared norm | confirmed |
| 6 | `pin_reference.py` says 1e-12 while the eigenvector-span check uses 1e-9 | codex | survives: fixed | docstring names the exception; checks and the recorded result unchanged | confirmed |
| 7 | The plan's `bobRot_mul_aliceHamiltonian` and the general scalar optimum in `(a, c)` did not land; names differ | agy, grok, opencode | survives as a record: `plan.md` addendum | `energy_aliceHamiltonian_bobRot` states the invariance `totalDrop_at_angle` uses | confirmed as record |
| 8 | Projector and rotation lemmas (`aliceProj_mul_self`, `aliceProj_add`, `aliceProj_mul_neg`, `aliceProj_transpose`, `bobRot_transpose_mul`) feed no later proof | opencode | boundary | they certify that `aliceProj` is a projective measurement and `bobRot` an orthogonal map, the physical reading the energies rest on | confirmed as boundary |
| 9 | Archived briefs hold imperative reader instructions | codex, agy, opencode | boundary | a brief addresses a reader by design | confirmed as boundary |
| 10 | Conjectures: the flipped-report drop `dropAtAngle ((1 - 2q) A) C θ` with optimum `noisyDrop`; the post-protocol energy `(E_A - E_B)(g ⬝ᵥ g)`; the scalar bound `dropAtAngle a c θ ≤ √(a^2 + c^2) - c`; the opposite feedback below `E_B` | all four | open | outside the claims row; `noisyDrop` stays defined, not derived | open, outside the row |

Counts the readers recomputed from source agree with the author's: 859 comparator statements (grok, opencode, by two
decompositions of the generator's loops) and 260 pin checks, with the mutants at 182 and 156 of 260 (agy, grok).
Claims 1, 3, 5 and 8 of the brief hold in every report; claims 2, 4, 6 and 7 hold after findings 1 to 5.

After the Advisor's first reading, 67b89bd4f restores the two pre-existing simp lists that the
`simp only` reflow had rewrapped (`hamiltonian_mulVec_groundVec`, `hamiltonian_posSemidef`), so the diff above the
new section is the module docstring alone, and the claims-row proof column adds `bobDrop_upper` and the axis
theorems.
