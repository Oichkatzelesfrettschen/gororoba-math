# Ported upstream proofs

Modules of this library that are ports of a whole upstream development under Apache-2.0. Each file keeps the upstream
copyright header and names its source file and commit in a notice of modification. The ports compile on the toolchain of
`lean/lean-toolchain`; their sources use later ones. Statements and definitions are those of the source. The changes are the
import paths, American spelling and corrected cross-references in comments, the proof steps that name a lemma of a later
Mathlib, and each simp call that leaves its goal open, written as the `simp only` call that `simp?` prints.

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

The ports keep the namespaces of their sources (`HasseMinkowski`, `TauCeti`, and the Mathlib namespaces the source extends), so
a declaration has the same name here and upstream. `TauCeti.CayleyDickson` in `AlbertAlgebra/Support/Double` is the source's
own one-step doubling, and `TauCeti.Octonion` its own Zorn algebra; no theorem here relates either to the `CayleyDickson`
namespace of this library or to its `CayleyDickson.Tower`.
