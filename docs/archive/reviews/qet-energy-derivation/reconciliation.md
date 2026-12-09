# Reconciliation: red team of the derivation plan

Reader: `agy` on gemini-4-neon-high (owner's choice for this plan), one brief (`brief.md`), sandboxed, run from a
review copy holding the first plan, the module, the reference, the comparator and the claims row; exit 0, no change
to the copy. The Advisor reconciled the findings last. The raw report stays in the session's ignored files.

| # | Finding | Verdict | Evidence or change |
|---|---|---|---|
| 1 | Two double sign flips satisfy every planned lemma and the comparator pins neither operator | refuted as a defect | `R(-phi)` with `+mu θ` is `R(-mu θ)`, and `mu -> -mu` relabels outcomes: both are the same protocol. The maximum over `θ` is sign-invariant, so attainment at `θ* = +arctan(A/C)` with `phi = -mu θ*` (item 12) pins the sign. The comparator is not extended: the reference exposes neither operator |
| 2 | No bridge from the reference's weighted density matrices to vector energies | partly refuted | the weight `p` cancels exactly, so no density-matrix theorem is needed; the bridge is a docstring paragraph. Kept as lemmas: `P g ⬝ᵥ P g = (g ⬝ᵥ g)/2`, `energy H g = 0`, `energy H_B (P g) = 0` (items 4, 5, 7) |
| 3 | The first plan's normalization hypothesis "h ≠ 0 or k ≠ 0" is false at `k = 0, h > 0`, where `g = 0` | survives | identities unnormalized with no hypothesis; normalized corollaries under `k ≠ 0`. The complementary ground vector is left out of the row |
| 4 | The maximum is taken only over the one-parameter rotation family | survives | item 10, `(H_B + bobDrop 1)` positive semidefinite, and item 11 bound the drop over every real final vector |
| 5 | `aliceProj_idem` false for general `mu`; `energy` and Alice's Hamiltonian undefined | survives | `mu ^ 2 = 1` hypothesis; `energy` and `aliceHamiltonian` defined (item 2 and the conventions) |
| 6 | Ground-space degeneracy at `h = 0` | boundary | one docstring sentence; uniqueness is not in the row's statement |
| 7 | Duplicate expansion for `bobHamiltonian`; `noisyDrop` cheap | survives in part | commutation route (item 8); scalar lemma in general `(a, c)`; `noisyDrop` optional, outside the row |
| 8 | Acceptance checks at tactic level; `#print axioms` on one step only | survives | exact signatures, `coupR_pos_iff`, axioms on every new theorem |

Added by the Advisor: keep the expansions division-free (`(h^2 + 2 k^2) / r * r = h^2 + 2 k^2` holds at every `h, k`;
the core of `E_A` is `2 h^2 (r - h)`), and pin the plan against the reference itself before Lean work, since the
session's first floating-point check re-implemented the matrices and so shared the plan's conventions.
