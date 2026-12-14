# Seventh Gram row fold

T3 covers the proof and exact computation. The review at 25cb91368
compares the Lean definitions, the generator, the preceding transfer
theorem and its tests. The acting review checks prefix coverage, signed
and unsigned coefficients, the bijection by cardinality and the
distinction between samples and full imports. Neon medium challenges
the root comparison, fork selection, transitive imports and timing
claims. The free GLM sandbox lacks its keyring backend. Savant reaches
the time limit.

## Disposition

- Subtree size alone does not identify a fork. A singleton leaf would
  require a missing child theorem. All 43 current trees have larger
  leaves. Commit a8c6196b0 chooses a fork only above the cutoff with
  two child names.
- Sample mode now checks the absolute root against the actual Lean word
  and requires the lookup to return both the expected amount and
  population. A changed root numerator fails kernel conversion.
- The generated files import the sixth-order fork and the finite case
  tactic explicitly. Lake preserves the additional object directory
  in LEAN_PATH. A separate check of the assembly body with 43 assumed
  inputs exposes a missing GramLimit namespace. Commit d4e928d87 fixes
  the surface type. The parameterized check passes. It supplies no
  proof of those inputs.
- The fold binds parent data once. The 256-bit truncation makes the
  out-of-range test explicit. The stripe theorem checks 2048 bits.
  Its original 7 s timing covers the module including imports.
- The audit covers missing children at either end, signed cancellation
  with positive population, negative numerators and missing roots.

## Evidence

Lean 4.35.0 builds GramSeventhFold with warnings as errors and checks
audit/GramSeventh.lean. Independent replay passes for GramChildFold
and GramSeventhFold. The four queries on fused_valid, mask_eq,
verified_of_fast and numbered_accepts list only propext, Classical.choice
and Quot.sound.

Single runs on orbit 2 load a 3725-entry tree and check 32 evenly
spaced states including both endpoints. With the same two literal
tables, separate sums take 43.667 s and the fold takes 22.299 s.
The stripe version takes 20.259 s including a tree baseline of
9.828 s. These measurements precede the stronger sample root check
and the parent binding. They give neither a lower bound nor a runtime
guarantee for a full proof.

The independent decoding check matches all 277816 generated keys,
numerators and populations to the compact Rocq source. Both inputs
share the same recurrence. This checks the conversion and leaves the
full orbit proofs and assembly to Lean.
