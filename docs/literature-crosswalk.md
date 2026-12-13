# Literature and theorem scope

The module names below resolve under `lean/GororobaMath/`. The theorem
statements determine the coefficient field, level and excluded inputs.

## Annihilators and Gram matrices

Moreno, *The zero divisors of the Cayley-Dickson algebras over the real
numbers* (1997 preprint), page 18, labels the kernel bound and
divisibility together as Corollary 1.17. The label has no part (i).

| CayleyDickson module | Lean declaration | Scope |
|---|---|---|
| MorenoKernel | four_dvd_finrank_ker_mulLeft | A real norm-one input orthogonal to 1 and the adjoined unit has nullity divisible by four. |
| AnnihilatorBound | four_dvd_finrank_ker_mulLeft_of_ne_zero | The same divisibility holds for every nonzero real input from level two. |
| AnnihilatorBound | finrank_ker_mulLeft_add_le | Biss, Dugger and Isaksen, [Proposition 9.10](https://arxiv.org/abs/math/0511691v1), bounds nullity plus 4n by 2ⁿ + 4 for those inputs. |
| MulNormBound | dot_mul_self_le | A doubling estimate bounds the squared norm of a product from level three. |
| MomentSpectrumBound | sum_sq_le_of_spectrum | A finite spectral inequality supplies the second moment bound. |
| GramSpectrumBound | trace_gram_mul_gram_le | A conditional trace bound uses the multiplicity hypothesis. |
| GramEigenspaceQuaternion | four_dvd_finrank_eigenspace_gramEnd | Every real Gram eigenspace has dimension divisible by four from level two. |

For n ≥ 2, the inequality 4n ≥ 8 turns the BDI bound into Moreno's
nullity bound 2ⁿ − 4. Alternatively, left multiplication sends 1 to the nonzero input.
Its nullity is strictly below 2ⁿ. Both dimensions are multiples of
four, so the gap is at least four.
For a unit at level n ≥ 3 and d = 2ⁿ, the library derives
tr(Gram²) ≤ d²/8 − d + 8 in `trace_gram_mul_gram_le_of_unit`.
The trace estimate combines the preceding ingredients. Attribute the
estimate to the library and the cited spectral ingredients to their
respective papers.

## Equation references for pinned sources

[Cataldo, Casimir-like wormholes](https://arxiv.org/abs/2611.20168v1)
uses distinct equation numbers for the shape and its derivative.
The table corrects the references in the retained sources under
`Relativity/`. Downstream records cite those source bytes by digest.

| Module | Quantity | Equation |
|---|---|---|
| CataldoWormholeMass | shapeOmega | 40 |
| CataldoWormholeMass | exponential of twice phiOmega | 41 |
| CataldoWormhole | kappaRhoOmega | 42 |
| CataldoWormhole | kappaPrOmega | 43 and 45 |
| CataldoWormhole | kappaPtOmega | 44 |
| CataldoWormholeMass | shapeDerivOmega | 46 |
| CataldoWormhole | shapeDerivW3 | 46 at ω = 3 |

Dividing the derivative in (46) by r² gives κρ in (42).
Equation (47) evaluates the derivative at r = r₀ for general ω.
Fixing ω = 3 in (46) still leaves r free. The estimates
in `Analysis/CataldoImpedance` depend on their stated analytic inputs.

## Two-qubit convention

[Hotta, section 2](https://arxiv.org/abs/1002.0200v2) supplies the
minimal model in `QuantumEnergy/TwoQubitTeleportation`. Conjugating
both qubits by X sends each Z to −Z and preserves X ⊗ X. This accounts
for the local field sign in the Lean definition `hamiltonian`. The library also
models a reported bit that flips with probability q. That noise
parameter belongs to the extension.

## Arithmetic scope

`CayleyDickson/Hurwitz.hurwitzRadon_lt` establishes ρ(2ᵏ) < 2ᵏ
for k ≥ 4. Classification of real composition algebras, the maximum
size of a Hurwitz–Radon family and the sharp continuous vector field
bound on spheres each require additional arguments.
`Surreal/Dyadic` models dyadic arithmetic.
