The theorem core is sound. Four documentation/API-hygiene defects warrant revision before merge.

The sandbox rejected the authorized report write with `writing is blocked by read-only sandbox`. The repository remains clean at `3b5d7a96d`; the report follows inline.

# Review report

## Findings ranked by consequence

1. **SLOPPY — measured:** [signature_reduced_char_two_counts.py:22](docs/archive/reviews/reduced-coefficients-char-two-counts/signature_reduced_char_two_counts.py:22) overstates exhaustive norm coverage. The `F_5`, level-two case samples 20,000 pairs at [line 215](docs/archive/reviews/reduced-coefficients-char-two-counts/signature_reduced_char_two_counts.py:215), from 390,625 possible pairs. Name the two `F_3` tables as exhaustive and `F_5` as sampled.

2. **SLOPPY — proved:** [SquareZero.lean:9](lean/GororobaMath/CayleyDickson/SquareZero.lean:9) still titles the module “over a domain.” Theorems at lines 115 and 137 now range over reduced commutative rings. This falsifies the module-header part of claim 6.

3. **SLOPPY — source:** `card_filter_ne_of_four` at [AssociatorPhaseNonzero.lean:126](lean/GororobaMath/CayleyDickson/AssociatorPhaseNonzero.lean:126) is a one-use helper exported from `CayleyDickson.Tower`. Make it `private`.

4. **COSMETIC — source:** [signature_reduced_char_two_counts.py:74](docs/archive/reviews/reduced-coefficients-char-two-counts/signature_reduced_char_two_counts.py:74) describes the numeric encoding as `a + r.size * b`, but line 75 deliberately reindexes `(0,0)` and `(1,1)`. Describe the reindexed pair list.

## Claim decisions

1. **PROVED — reduced coefficients.** [SquareZero.lean:115](lean/GororobaMath/CayleyDickson/SquareZero.lean:115) derives `N(x)^4=0` at lines 120–123 and `(2 re x)^4=0` at lines 124–127 before applying `IsReduced.eq_zero`. The proof uses neither scalar cancellation nor a hypothesis on two. The induction at lines 137–144 therefore proves every iterated-square case.

2. **PROVED — characteristic-two count.** [CharTwoSquareZero.lean:66](lean/GororobaMath/CayleyDickson/CharTwoSquareZero.lean:66) identifies square-zero elements with the kernel of `coordSum`. Rank-nullity at lines 90–97 gives `Nat.card F^(2^k-1)` without assuming finiteness. For infinite fields both sides are zero when `k≥1`; at `k=0` both are one. The theorem states the full even-`q` field claim.

3. **PROVED — independent triples.** The seven conditions at [AssociatorPhaseNonzero.lean:145](lean/GororobaMath/CayleyDickson/AssociatorPhaseNonzero.lean:145) exclude every nonempty binary linear relation among `p,q,x`. The count is `(D-1)(D-2)(D-4)`. Subtracting `card_assocPhase_true` proves the phase-false formula; lines 238–247 transfer it to zero associators. The results are 0 at `D=8`, 672 at `D=16`, and 10,080 at `D=32`. Fresh enumeration was **not run** because the sandbox denied the lab socket.

4. **PROVED and COMPUTED — signatures.** The script’s lines 143–147 match [SplitDoublingTower.v:89](rocq/quantum/SplitDoublingTower.v:89) term for term. Its norm is the Pfister form `⊗j <1,-g_j>`. For `n≥2`, each `g_j` occurs in the determinant with even exponent `2^(n-1)`, so the imaginary restriction has square determinant. Its dimension `2^n-1` is odd. The finite-field quadratic-form formula then gives the two claimed counts. At `n=1`, the determinant is `-g`, explaining `1+η(g)`. The supplied run computed 111 lines with zero failures; a fresh run was **not run**.

5. **PROVED and MEASURED — controls.** Over `Z/4`, `(1+e₁)²=2e₁≠0` and its square is zero. Over `Z/8`, `2²=4≠0` and `4²=0`. Lines 223–229 fail the script if either mutation passes. The supplied seeded run reports both rejected. The `ad` mutation begins at `n=3` because level-one halves commute; the `bc` mutation already changes `n=2`.

6. **PARTLY FALSIFIED — hygiene.** The changed Lean files have zero lines over 100 columns. Every nonterminal simplification is `simp only`; plain `simp` closes its branch or nested proof. The files set no global option and introduce no unused theorem binder. Finding 2 is the header violation.

## Claims ledger

- **A5-649:** leave the proof and note cells unchanged. The independent-zero count is a new corollary outside the source claim.
- **A5-661:** the proof cell already cites both changed theorem names. The note edit at [ledger.tsv:1216](ci/claims/ledger.tsv:1216) correctly changes the fourth-power and iterated-square scope to reduced rings. Keep `partial`; seven enumerated counts remain open.
- **A5-662:** leave `owed`, proof `-`, and the note unchanged. The new count theorem concerns characteristic two; A5-662 concerns odd fields. The script supplies computation rather than proof.
- **Other rows:** add no citation. The source ledger contains no row for either new count.

## Shortest PROOF-75 route

1. Prove an equivalence from `{x : Tower F n // re n x=0}` to functions on the nonzero basis indices. Use `Tower.re_eq_repr_zero` (`PureDoublingTransport.lean:114`), `Tower.dot_eq_sum_repr` (`TraceForm.lean:336`), `Tower.basis` (`TowerModule.lean:156`), and `Basis.equivFun` / `Basis.equivFun_apply` (`Mathlib/LinearAlgebra/Basis/Defs.lean:222,245`). This converts `N(v)` to a sum of `m=2^n-1` squares.

2. Prove the two-square fiber formula. Mathlib v4.35.0 provides:

   - `quadraticChar_card_sqrts`, `quadraticChar_sum_zero`, `quadraticChar_ne_one`, and `quadraticChar_isQuadratic` in `Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:213,238,206,198`.
   - `MulChar.IsQuadratic.inv` in `Mathlib/NumberTheory/MulChar/Basic.lean:521`.
   - `jacobiSum` and `jacobiSum_nontrivial_inv` in `Mathlib/NumberTheory/JacobiSum/Basic.lean:48,140`.

   These yield `S₂(0)=q+χ(-1)(q-1)` and `S₂(c)=q-χ(-1)` for `c≠0`.

3. Prove
   `S_(m+2)(c)=(q-χ(-1))q^m+χ(-1)qS_m(c)`.
   Induction from `S₁(c)=1+χ(c)` gives the odd-dimensional formula. Use `Fintype.card_congr`, `Fintype.card_subtype`, `Fintype.card_fun`, and `Fintype.sum_prod_type`.

4. Specialize to `m=2^n-1`. `FiniteField.odd_card_of_char_ne_two` (`Mathlib/FieldTheory/Finite/Basic.lean:794`) supplies odd `q`. The fibers at zero and `-1/4` have sizes
   `q^(2^n-2)` and `q^(2^n-2)+q^(2^(n-1)-1)`.

5. Transfer the fibers through `mul_self_eq_zero_iff` and `mul_self_eq_self_iff`, then upgrade A5-662. A direct diagonal-quadric point-count declaration was **not found** by grep in Mathlib v4.35.0.

## New conjectures

1. **HYPOTHESIS — finite characteristic-two rings.** Over any finite commutative characteristic-two ring, the square-zero count equals `|R|^(2^k-1)` times the number of scalars `a` with `a²=0`. Falsifier: `F₂[ε]/(ε²)` at `k=1` differs from 8. Cheapest test: enumerate its 16 tower elements.

2. **HYPOTHESIS — signature isometry.** For odd `F_q` and `n≥2`, all imaginary norm forms for nonzero signatures are linearly isometric, not merely equinumerous. Falsifier: two signatures have different Witt invariants. Cheapest test: construct `M` with `MᵀA_gM=A_1` for every `A₂(F₅)` signature.

3. **HYPOTHESIS — phase constancy on three-spaces.** The phase may be constant across the 168 ordered bases of each three-dimensional binary index subspace. This predicts 4 phase-false subspaces at `D=16` and 60 at `D=32`. Falsifier: one subspace has two bases with different phases. Cheapest test: group the 4,096 level-four triples by span.

## Verification boundary

`git diff --check origin/main...HEAD` and both 100-column scans exit zero with empty output. Mathlib lookup used tag `v4.35.0` at `56a005855e`. SSH reported `socket: Operation not permitted`; it started no remote process and left the full gate untouched.

**Verdict:** revise the two inaccurate descriptions, stale title, and public helper before merge. The theorem statements and proof mechanisms are sound.