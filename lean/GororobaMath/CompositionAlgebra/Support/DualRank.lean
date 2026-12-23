/- SPDX-License-Identifier: Apache-2.0 -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Notice of modification (Apache-2.0 section 4(b)): ported from
https://github.com/TauCetiProject/TauCeti at commit 98f1a4b6, file
TauCeti/LinearAlgebra/Dual/Rank.lean.
Changed on 2026-12-22 for Lean 4.38.0-rc2 and Mathlib v4.38.0-rc2: the import paths.
The notices of the source are in docs/upstream-ports.md.
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import GororobaMath.CompositionAlgebra.Support.DualBaseChange

/-!
# Local rank of the dual of a finite projective module

The linear dual of a finite projective module has the same rank at every prime of the base
ring. This is the module-theoretic rank identity underlying preservation of rank by Cartier
duality, including over disconnected and nonreduced bases.

The argument uses the scalar-extension evaluation equivalence from
`TauCeti.LinearAlgebra.Dual.BaseChange` and Mathlib's dimension formula for linear duals.
-/

public section

namespace TauCeti.Module

/-- A finite projective module and its linear dual have the same rank at every prime. -/
@[simp]
theorem rankAtStalk_dual (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Module.rankAtStalk (R := R) (Module.Dual R M) = Module.rankAtStalk M := by
  ext p
  rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq]
  exact (Dual.baseChangeEvaluationEquiv
    (R := R) (A := p.asIdeal.ResidueField) (M := M)).finrank_eq.trans
      Subspace.dual_finrank_eq

end TauCeti.Module
