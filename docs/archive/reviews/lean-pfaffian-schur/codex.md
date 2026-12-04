# Review verdict

The three source proofs are internally coherent. PR 175 gives U1 with the stated row order. PR 177 establishes the required minor-summation signs over every commutative ring. PR 178 proves its stated block-diagonal reduction. Exact formal coverage of paper part U remains incomplete because two bridge facts are absent.

## Ranked findings

1. **SERIOUS — PR 178 — hypothesis:** The advertised U2 composition is not closed in Lean. The factorization theorem proves only the matrix identity at `lean/GororobaMath/LinearAlgebra/PfaffianSchurReduction.lean:100`, while the reduction theorem separately requires skewness and zero diagonal for `S` at `lean/GororobaMath/LinearAlgebra/PfaffianSchurReduction.lean:229`. The stack states no theorem deriving those properties for `S = D + Xᵀ * B⁻¹ * X`. The derivation is mathematically available through congruence of an alternating form by the inverse of the unipotent `E`, but it remains an unproved obligation in this stack. Add an alternating-Schur-complement lemma and a wrapper theorem for `P := E * P'`.

2. **SERIOUS — PR 178 — hypothesis:** `pfaffianFourIdeal` uses every ordered quadruple, including repetitions, at `lean/GororobaMath/LinearAlgebra/PfaffianSchurReduction.lean:121`, while the paper’s conventional ideal uses principal four-subsets and the main sum uses increasing subsets at `lean/GororobaMath/LinearAlgebra/PfaffianSchurReduction.lean:235`. These ideals coincide for alternating `S`: repeated-index Pfaffians vanish and reordering changes only the sign. The stack does not formalize that equality. Until it does, the conclusion is membership in a definitionally larger ideal, so exact fidelity to the paper’s `I_S` is not machine-checked.

3. **SLOPPY — PR 177/178 — proved:** Public implementation helpers occupy `Matrix` despite having generic list or order statements. `Matrix.ofFn_update_eq_take_append` at `lean/GororobaMath/LinearAlgebra/PfaffianMinorSum.lean:77` is used only twice in that file. `Matrix.sort_sumLex_eq_append` at `lean/GororobaMath/LinearAlgebra/PfaffianSchurReduction.lean:177` is likewise internal. `MinorSumUniversal.genA`, `genP`, and `isLeftRegular_two` at `lean/GororobaMath/LinearAlgebra/PfaffianMinorSum.lean:175` expose proof machinery. Make single-file helpers private or move genuinely reusable results to their natural namespaces.

4. **LOW — PR 175 — hypothesis:** `hDs` and `hDd` at `lean/GororobaMath/LinearAlgebra/PfaffianUnitSchur.lean:40` appear stronger than the polynomial identity needs. Both Pfaffians read the same list-ordered entries of `D`, including repeated-index entries. The proof uses these hypotheses only by passing them to `schur_pfaffian_six_universal` at line 57. A generic-polynomial proof with unconstrained `D` would decide removability. The present theorem remains correct.

## Claims ledger

1. **PR 175 — proved from source; build not rerun.** The theorem at `lean/GororobaMath/LinearAlgebra/PfaffianUnitSchur.lean:38` uses exactly the list “six leading indices, then `[a,b,c,d]`.” Its cancellation follows from `det B = Pf(B)^2`, inverse-as-adjugate, four-Pfaffian scaling, and unit cancellation at lines 46–61. `IsUnit (Pf B)` is equivalent here to `IsUnit (det B)`. The possible excess lies only in the `D` hypotheses described above.

2. **PR 177 — proved from source; build not rerun.** The exterior-basis expansion fixes increasing row order at `lean/GororobaMath/LinearAlgebra/PfaffianMinorSum.lean:121`. The determinant transpose at line 163 converts coordinate rows into the stated minor convention. Lines 165–171 identify the basis list with `Finset.sort`. The generic evaluation uses skewness below the diagonal and `hAd` on the diagonal at lines 225–254.

   Both alternating hypotheses are essential. Without `hAd`, take `A = 1₂` over `ZMod 2` and columns `(1,1)` and `(0,1)`; `A` is skew, but the transformed Pfaffian is `1` while the subset term is `0`. Without `hAs`, take `A₀₁ = 1`, `A₁₀ = 0` over `ℤ` and let `P` swap the basis; the left Pfaffian is `0` while `det(P) Pf(A) = -1`.

3. **PR 178 — proved from source; build not rerun.** The zero-block product is unrestricted and exact at `lean/GororobaMath/LinearAlgebra/PfaffianSchurReduction.lean:84`. The factorization uses only skewness and invertibility of `B` at lines 100–119. The two ideal-membership inductions cover arbitrary lists at lines 128–169. The main theorem’s `l.length = 10` hypothesis constructs a genuine `Fin 10` enumeration at lines 252–264; it is not vacuous. Lines 288–310 prove the exact row order: all six `Fin 6` rows first, followed by `q` in increasing order.

4. **Fidelity — hypothesis, partially proved.** PR 175 gives U1 exactly. PR 178 gives the block-diagonal form of U2 exactly. Substitution of `P := E * P'` has the correct orientation because
   `(E * P')ᵀ = P'ᵀ * Eᵀ`. The missing alternating-Schur-complement and ideal-identification lemmas prevent the stack itself from closing U2 as written. U3, part L, and the instance remain unformalized.

5. **Trusted base — source scan proved; build and axioms not rerun.** The three files contain no `sorry`, `native_decide`, declared axiom, `implemented_by`, `debug.skipKernelTC`, `set_option`, `bv_decide`, or `decide`. The examples at `lean/GororobaMath/LinearAlgebra/PfaffianUnitSchur.lean:66` and `lean/GororobaMath/LinearAlgebra/PfaffianMinorSum.lean:299` directly invoke the reviewed theorem and do not mask unused results. The reported `lake build --wfail` and axiom lists were not rerun, as required.

6. **Library fit — partly proved; Mathlib uniqueness not rerun.** Module placement and root imports follow neighboring Pfaffian modules at `lean/GororobaMath.lean:70`. The checked-out worktree lacks the pinned Mathlib source, so the “nothing duplicates Mathlib” claim could not be independently searched at revision `56a005…`, recorded at `lean/lake-manifest.json:4`. No duplicate was found in gororoba-math itself.

## Lean statements completing U2 and U3

Use the existing fiber-piece representation at `lean/GororobaMath/FiberCone/HilbertFunction.lean:63`:

``lean
abbrev PfaffianFourPiece (m : Ideal R) (S : Matrix κ κ R) :=
  ↥(Matrix.pfaffianFourIdeal S) ⧸
    (m • (⊤ : Submodule R ↥(Matrix.pfaffianFourIdeal S)))

theorem schur_u2_class_eq
    (/* alternating B, D; IsUnit B.det; S := D + Xᵀ * B⁻¹ * X;
        S entries in m; P'; l.length = 10 */) :
    classIn (PfaffianFourPiece m S)
      (pfaffianAux (P'ᵀ * fromBlocks B X (-Xᵀ) D * P') l) =
    classIn (PfaffianFourPiece m S)
      (pfaffian B * ∑ q : Set.powersetCard κ 4,
        detMinor (E * P') q l * pfaffianAux S q.1.sort) := by
  -- factor T, derive S alternating, apply PR 178 with P := E * P'

theorem schur_u3_class_congr
    (hPQ : ∀ i j, P i j - Q i j ∈ m)
    (/* the same hypotheses */) :
    classIn (PfaffianFourPiece m S)
      (pfaffianAux (Pᵀ * fromBlocks B X (-Xᵀ) D * P) l) =
    classIn (PfaffianFourPiece m S)
      (pfaffianAux (Qᵀ * fromBlocks B X (-Xᵀ) D * Q) l) := by
  -- determinants of E*P and E*Q agree modulo m; multiply their
  -- differences by the four-Pfaffian generators and use U2 twice
``

For the paper’s local-ring wording, specialize `m` to `IsLocalRing.maximalIdeal R`. A practical intermediate theorem states that the difference of the two determinant sums lies in `m * pfaffianFourIdeal S`.

## Structural conjectures

- **PR 175 — hypothesis:** `hDs` and `hDd` are removable. Falsifier: one commutative ring and arbitrary `D` where line 45 fails. Cheapest test: compare the two generic polynomials with unconstrained `D`.

- **PR 178 — hypothesis:** For alternating `S`, `pfaffianFourIdeal S` equals the span over increasing four-subsets. Falsifier: an ordered or repeated four-list whose Pfaffian lies outside that span. Cheapest test: prove adjacent-swap sign and repeated-index vanishing from `pfaffianAux_four`.

- **PR 178 — hypothesis:** The fixed `6 + 4` reduction is an instance of an even-pivot theorem for `2r + 2s`. Falsifier: a sign discrepancy in the `2 + 2` or `4 + 4` instance. Cheapest test: combine block factorization, `pfaffian_transpose_mul_mul`, and the zero-block product.

- **PR 178 — hypothesis:** If every entry of `S` lies in `m`, a Pfaffian on `2r ≥ 4` indices lies in `m^(r-2) * pfaffianFourIdeal S`. Falsifier: a truncated-polynomial example with lower `m`-adic order. Cheapest test: strengthen the induction at lines 153–169.

`git diff --check` passed. The detached worktree remains clean. Lean, Lake, network access, and file writes were not used.
