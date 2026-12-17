# Signed eigenspaces of retained multiplication

The T3 brief tests proof commit 28eb3caeb4aff6b9fec25604770cf367a44b8d6e
against the original retained action. It asks whether both axes share
the same embedding, whether the complex upper output preserves the
zero-low operand term, and how the sign, dimension and multiplicity
claims behave at zero, at ties and for a nonsymmetric operator.

## Acting review

- The nonzero condition applies to low labels. The embedding uses
  index_bijective on the low label and high coordinates together.
  For k = 0 the retained space is empty. For k = 1 only one low
  label survives and the zero-low operand supplies its block.
- A matrix with a single entry one in row one and column two gives
  AAᵀ projecting onto coordinate one and AᵀA onto coordinate two.
  The block multiplication places AAᵀ first. Transposing the order
  changes the upper action.
- The lift (Av/σ,v) is linear on the whole σ² eigenspace for either
  nonzero sign. A vector (u,0) with Aᵀu = 0 defeats the inverse
  at zero when u is nonzero. The separate kernel theorem covers it.
- The proof stops at the real principal compression and individual
  eigenspaces. Aggregating counts and transporting the Gaussian
  estimates to the sphere remain separate steps.

## Independent review

HY4 Flash high reports three low-severity findings and finds no
counterexample. The static reader examines the same source as the
acting review. Kernel replay supplies a separate check.

1. The review packet omits execution output. The validation record
   below supplies commands and observed results.
2. The reader asks whether Matrix.isSymmetric_toEuclideanLin_iff
   expects IsSymm. Mathlib 4.35.0, Analysis/Matrix/Hermitian.lean,
   gives IsHermitian on the right. The build accepts the original
   argument and the axiom audit covers dilationLin_isSymmetric.
3. The opening comment suggests a stronger claim at zero. Commit
   66e2fc91c names both equations and confines the equivalence to
   nonzero values. The theorem statements stay unchanged.

## Validation

On Linux with Lean and Mathlib 4.35.0 the quick gate passes with
`sh ci/check.sh --quick`. The targeted checks run from lean/ on the
reviewed proof and again after the comment change. The module is
GororobaMath.CayleyDickson.GramDilation. Full local library replay
is not run. Rocq stays unchanged.

The targeted build and replay at 66e2fc91c report

    lake build --wfail GororobaMath.CayleyDickson.GramDilation
    Build completed successfully (9078 jobs).
    lake env leanchecker GororobaMath.CayleyDickson.GramDilation exits 0

The eight axiom checks report only the standard three axioms.

    'GramLimit.High.retainedEmb_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GramLimit.High.dilation_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GramLimit.High.dilation_codimension' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GramLimit.High.dilationLin_isSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GramLimit.High.dilationMatrix_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GramLimit.High.dilationMatrix_mulVec_complex_inl_eq_slice_add_zero_low' depends on axioms: [propext,
     Classical.choice,
     Quot.sound]
    'GramLimit.High.mem_eigenspace_dilationLin_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'GramLimit.High.finrank_eigenspace_dilationLin' depends on axioms: [propext, Classical.choice, Quot.sound]
