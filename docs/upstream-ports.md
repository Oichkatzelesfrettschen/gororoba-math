# Ported upstream proofs

Modules of this library that are ports of a whole upstream development under Apache-2.0. Each file keeps the upstream
copyright header and names its source file and commit in a notice of modification. The ports compile on the toolchain of
`lean/lean-toolchain`. Statements and definitions are those of the source, except where a section below names a change.
The changes common to the ports are the import paths, American spelling and corrected cross-references in comments,
lemma names that Mathlib v4.38.0-rc2 deprecates, and each simp call that leaves its goal open, written as the `simp
only` call that `simp?` prints.

A port of a part of one file states its source in its own module docstring instead
(`LinearAlgebra/LeechMinimum`, `LinearAlgebra/BlockRank`).

Docstrings of the ports cite declarations and files of their source that are not ported: `Plan-v3.md` in
`HasseMinkowski`, and in `AlbertAlgebra/Support/ZornOctonion` the derivation Lie algebra with its rank, its irreducible
action and its equivalence with the split `g₂`.

## HasseMinkowski

Source: https://github.com/LeanPool/lean-pool at commit eb14c088408ccc816028d03f09ef67172fa51b8a (Lean 4.36.0), directory
`LeanPool/HasseMinkowski`, 22 files.

| Module | Declaration | Statement |
|---|---|---|
| HasseMinkowski/Main | `HasseMinkowski.hasseMinkowski` | A quadratic form over ℚ on a finite-dimensional space has a nontrivial zero exactly when it has one over ℝ and over ℚ_p for every prime p. |
| HasseMinkowski/Main | `HasseMinkowski.meyer` | An indefinite form over ℚ in at least five variables has a nontrivial zero. |
| HasseMinkowski/HilbertSymbol/Local, Two | `HasseMinkowski.instHasBilinHilbertSymPadic` | The Hilbert symbol over ℚ_p is bilinear, p = 2 included. |

The attribution that the source ships for this directory, verbatim:

```text
The source repository at commit
47f0e9b5cba6e6354b882bc5856a11962ba61f4a ships the following NOTICE.
Its HasseMinkowski/ paths are vendored under LeanPool/HasseMinkowski/.

The Hasse–Minkowski theorem, formalized in Lean 4
Copyright (c) 2026 jayyswan

This product includes software developed as part of this project.
Licensed under the Apache License, Version 2.0 (see the file LICENSE).

================================================================================
Third-party material
================================================================================

Portions of `HasseMinkowski/` are derived from the "HassePrinciple" project:

    https://github.com/mariainesdff/HassePrinciple
    Copyright (c) 2026 Nirvana Coppola, Maria Ines de Frutos-Fernandez.
    All rights reserved.
    Licensed under the Apache License, Version 2.0.

HassePrinciple is a collaborative formalization from the Women in Numbers 7
workshop, led by Nirvana Coppola and Maria Ines de Frutos-Fernandez, with
project members Mallory Dolorfino, Kate Finnerty, Cathy Hsu and Chi-Yun Hsu.

The following files of this project are derived works.  Each one carries the
upstream authors in its own file header, and each has been modified: the
statements and proofs were rewritten against Lean 4.33 / Mathlib without the
upstream module system, and the material was extended beyond what upstream
proves.

    HasseMinkowski/HilbertSymbol/Existence.lean
        derived from HassePrinciple/HilbertSymbol/ExistenceTheorem.lean
        (the S / T / A / M construction and the lemmas named after it)

    HasseMinkowski/Padics/Squares.lean
        derived from HassePrinciple/Padics/Squares.lean and
        HassePrinciple/Padics/Lemmas.lean
        (PadicInt.isSquare_of_zmod, PadicInt.isSquare_of_zmodPow, and the
        open-subgroup argument for p-adic unit squares)

    HasseMinkowski/RankCriteria.lean
        derived from HassePrinciple/QuadraticForm/HasseMinkowskiInvariant.lean
        (the rank-two and rank-three local representability criteria)

The remaining files of `HasseMinkowski/` are original to this project.  In
particular, the results that upstream leaves as `sorry` -- the rank-three
local-global step, the rank-four case, the rank >= 5 induction (Meyer), the
2-adic Hilbert symbol formula, Hilbert reciprocity, and the assembled
`hasseMinkowski` and `meyer` theorems -- are proved here independently.

Upstream naming conventions are followed throughout so that the two
developments can be compared declaration by declaration.
```

## AlbertAlgebra

Source: https://github.com/TauCetiProject/TauCeti at commit 98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0 (Lean 4.38.0-rc2). The
project ships no NOTICE file. `AlbertAlgebra/Support/FinThree` holds one section of `TauCeti/Data/Fin/Basic.lean`; every other
module is a whole file.

| Module | Declaration | Statement |
|---|---|---|
| AlbertAlgebra/Basic | `TauCeti.AlbertAlgebra.finrank_eq_twentySeven` | For a semiring `R` with the strong rank condition, which every nontrivial commutative ring has, the split Albert algebra has rank 27 as a module. |
| AlbertAlgebra/Jordan | `TauCeti.AlbertAlgebra.instIsCommJordan` | For a commutative ring `R` in which 2 is invertible, its product satisfies the Jordan identity. |
| AlbertAlgebra/Compact/Jordan | instance for `TauCeti.CompactAlbertAlgebra` | The same, under the same hypothesis, for the compact form, whose off-diagonal entries lie in the double of the Hamilton quaternions. |

## CompositionAlgebra

Source: https://github.com/LeanPool/lean-pool at commit eb14c088408ccc816028d03f09ef67172fa51b8a, directory
`LeanPool/CompositionAlgebrasOverRings` (upstream https://github.com/skipgaribaldi/CompositionAlgebras-lean at commit 87b1eeb4), and
https://github.com/TauCetiProject/TauCeti at commit 98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0 for the quadratic-form and linear-algebra
modules it imports. Each file names its own source. The development follows Garibaldi, Petersson and Racine, *Albert Algebras over
Commutative Rings*; GPR below is that book.

| Module | Declaration | Statement |
|---|---|---|
| CompositionAlgebra/RankOneTwoFourEight | `ConicAlgebra.IsComposition.rankAtStalk_classification` | GPR 19.18: a composition algebra of constant rank over a nontrivial commutative ring has rank 1, 2, 4 or 8, with the structure in each rank. |
| CompositionAlgebra/CayleyDicksonIff | `ConicAlgebra.isComposition_cay_iff` | GPR 19.14: for a conic algebra B whose module is finitely generated projective, Cay(B, μ) is a composition algebra exactly when B is a regular associative composition algebra and μ is a unit. |
| CompositionAlgebra/Tower | `ConicAlgebra.IsComposition.rank_eq_two_or_exists_bijective_cayToAlgebra` | One step of GPR 19.17: over a nontrivial LG ring, a composition algebra of constant rank r > 1 has rank 2 or is, by a bijective isometry that keeps the unit and the product, the double Cay(B, -n(v)) of a subalgebra B of rank r/2 with regular norm, for a v of unit norm n(v). The tower down to rank 2 repeats the step and is not a separate theorem. |
| CompositionAlgebra/Sedenion | `ConicAlgebra.not_isComposition_conicAlgebra_realSedenion` | No conic structure on the real sedenions is a composition algebra. |
| CompositionAlgebra/Sedenion | `ConicAlgebra.hasTwoSidedInverses_realSedenion`, `ConicAlgebra.exists_mul_eq_zero_realSedenion` | Every nonzero real sedenion has a two-sided inverse, and the algebra has zero divisors; `ConicAlgebra.not_isDivision_realSedenion` follows. |

Not ported: the classification of composition algebras by their norms, about 108 further files of which most support orthogonal groups,
and the modules that rest on it. Docstrings cite some of those modules, such as `Composition/ComplexQuaternion.lean`.

One lemma has another name here: `map_add_of_mem_ker_polarBilin` of `QuadraticForm/Regularity` is
`map_add_of_left_mem_ker_polarBilin`, since `Support/QuadraticFormBasic` holds the first name for the other argument.

Of the 73 files, 60 have the code of their source apart from the import paths and blank lines. The other 13 differ in proof steps, that one name,
two universe declarations, one variable binder and one named argument; each notice says which. In 27 files the warning signs of the docstrings are
written as words, and in 10 files their British spellings are American, as the text rules of this repository ask.

The namespace `ConicAlgebra` defines its own doubling `Cay(B, μ)` with a scalar μ.
`CompositionAlgebra/TowerBridge.lean` (`ConicAlgebra.CayParamBridge` and `ConicAlgebra.realSedenionRingEquivTower`)
bridges `ConicAlgebra.Cay` towers to `CayleyDickson.ParamTower` and identifies `ConicAlgebra.RealSedenion` with
level 4 of `CayleyDickson.Tower` over `ℝ`, preserving scalar multiplication, conjugation and the norm.

## LatticesAndCodes

Source: https://github.com/Fedor-Popov/Lean_VOA at commit b38cd3d8adb991088a070cd1621d0fb2a6f0eee3 (Lean 4.35.0-rc3), directory
`VOA/LatticesAndCodes`, all 26 files, under Apache-2.0. The source ships no NOTICE file.
Its files carry "Copyright (c) 2026 Leonardo Rastelli and Fedor Popov", and `Codes/Hamming` "Copyright (c) 2026 Fedor K. Popov". The development follows Ebeling, *Lattices and Codes*.

| Module | Declaration | Statement |
|---|---|---|
| LatticesAndCodes/Leech/Defs | `Leech.lattice_isUnimodular`, `Leech.lattice_isEven`, `Leech.lattice_no_roots` | The Leech lattice, built from the Golay code of the source on 24 coordinates, is unimodular, even and without vectors of squared length 2. |
| LatticesAndCodes/Leech/RepCount, RepCountHigher | `Leech.repCount_four`, `Leech.repCount_six`, `Leech.repCount_eight` | It has 196560 vectors of squared length 4, 16773120 of squared length 6 and 398034000 of squared length 8 (`normSq`, whose value the docstrings call the norm). |
| LatticesAndCodes/Theta/ModularForm | `IntegralLattice.theta_isModularForm`, `IntegralLattice.eight_dvd_rank` | The theta series of an even unimodular positive definite lattice is a modular form of level one and weight half the rank, and 8 divides the rank. |
| LatticesAndCodes/Lattice/Euclidean | `IntegralLattice.covolume_toEuclidean` | The covolume of a positive definite integral lattice is the square root of its determinant. |
| LatticesAndCodes/Codes/MacWilliams, GolayEnumerator | `Code.macWilliams`, `Code.golay_hammingEnumerator` | The MacWilliams identity for a linear code over ℤ/q with q nonzero, and the weight enumerator of the extended binary Golay code. |

Statements are those of the source with two changes: `MvPolynomial.aeval` stands for `bind₁`, which this Mathlib deprecates, in
`Code.macWilliams`, its binary case and one lemma; and lemmas of `ForMathlib` omit the instance arguments they do not use. Each
notice lists the changes of its file. The notations `⊞` and
`≃ₗᵢ` are scoped to `IntegralLattice`, since Mathlib has a global `⊞` for biproducts.

`Leech.lattice` uses the bilinear form of the source on a submodule of ℤ²⁴, and `Leech.leech` of `LinearAlgebra/LeechMinimum` is
a set of vectors of Euclidean space from another copy of the Golay code. `LatticesAndCodes/Leech/MinimumBridge.lean`
constructs an explicit `S₂₄` permutation `Leech.golayPerm` mapping `Leech.golay` onto `Code.golay` and an isometric
lattice equivalence `Leech.leechIntLatticeIsometry` between `Leech.leechInt` (with form `(x ⬝ᵥ y) / 8`) and
`Leech.lattice`, transporting unimodularity, evenness and root-freeness onto `LinearAlgebra/LeechMinimum`. Docstrings cite `BLUEPRINT.md`, `HANDOFF.md`, `ModularForms/Eisenstein.lean` and
`ModularForms/ValenceFormula.lean` of the source, which are not part of this directory. An `IntegralLattice` may be degenerate
or indefinite; theorems that need more take `IsPosDef` or `IsUnimodular` as a hypothesis.

The ports keep the namespaces of their sources (`HasseMinkowski`, `TauCeti`, `ConicAlgebra`, `IntegralLattice`, `Code`, `Leech`, and the Mathlib namespaces the source extends), so
a declaration has the same name here and upstream. `TauCeti.CayleyDickson` in `AlbertAlgebra/Support/Double` is the source's
own one-step doubling, and `TauCeti.Octonion` its own Zorn algebra; `AlbertAlgebra/TowerBridge.lean`
(`TauCeti.Octonion.paramTowerToZorn` and `TauCeti.Octonion.paramTowerEquivZorn`) maps the split octonion
`CayleyDickson.ParamTower (splitOctonionGamma R) 3` (parameters `-1, -1, 1`) into `TauCeti.Octonion R` preserving conjugation and norm over every
commutative ring with trivial star, upgrading to a ring equivalence whenever `2` is invertible.
