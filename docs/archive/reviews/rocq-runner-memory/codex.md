**Verdict**
- No fatal proof-soundness defect appears in either diff.
- PR 190’s structural proof is sound by source inspection.
- PR 191 preserves `sed_mul_basis`, but its new sign bridge is too weak to certify exact integer-table equality.

**Findings**
1. **SERIOUS — computed — PR 191’s sign gate loses integer information.**
   - `rocq/open/verified/C010_ZDGraphComponents.v:201` proves equality only after applying `CDSignBridge.sign_to_R`.
   - `rocq/open/theories/CDSignBridge.v:84` maps `1` to `1`, and **every other integer** to `-1`.
   - Consequently, changing a recurrence result from `-1` to `-2`, `0`, or `2` remains invisible whenever the literal table contains `-1`.
   - The literal table has 120 negative cells. The probe reported `sign_to_R(-1) = sign_to_R(-2)` and `negative_cell_mutation_-1_to_-2_detected: False`.
   - This does not invalidate `sed_mul_basis`: that theorem needs the real scalar only. It does invalidate the stronger description that the recurrence integer is identified with the literal integer table.
   - `rocq/open/verified/C1463_CliffordMatrixBasis.v:257` already proves exact `Z` equality, and `rocq/open/verified/C1463_CliffordMatrixBasis.v:270` separately proves the `sign_to_R`/`IZR` conversion. Factor these lightweight bridges before C010 and reuse them.

2. **SLOPPY — computed — PR 190 adds redundant public helper names.**
   - `rocq/open/theories/SedenionNonAlternative.v:97` adds `oct_mul_zero_left`, which already exists at `rocq/open/theories/CDNegLemmas.v:142` and `rocq/open/theories/C1542_MorHaStabilityArb.v:68`.
   - `rocq/open/theories/SedenionNonAlternative.v:104` and `rocq/open/theories/SedenionNonAlternative.v:111` duplicate the general laws `oct_left_alt_gen` and `oct_right_alt_gen` at `rocq/open/theories/C1542_MorHaStabilityArb.v:146` and `rocq/open/theories/C1542_MorHaStabilityArb.v:160`.
   - No tracked source imports `SedenionNonAlternative`, so the duplicate basename creates no current import ambiguity. Claim 4’s stated collision falsifier therefore does not fire.
   - Keep proof-private helpers `Local`, or move the canonical alternative laws into a low-level shared module.

3. **EVIDENCE GAP — measured claims lack readable retained logs here.**
   - The commit bodies state PR 190’s `10.9 s / 0.78 GB` and PR 191’s `55 s / 0.79 GB`, with their baselines.
   - Repository and review-record searches found no matching timing or peak-memory logs.
   - `gh pr view 190` and `gh pr view 191` both failed with `error connecting to api.github.com`.
   - PR 191’s source contains at least ten computed `forallb` checks, including `adj_idx_symmetric` at `rocq/open/verified/C010_ZDGraphComponents.v:406`, `adjacent_same_boxkite` at `rocq/open/verified/C010_ZDGraphComponents.v:525`, and `boxkite_conn_check_true` at `rocq/open/verified/C010_ZDGraphComponents.v:605`. Source inspection alone cannot establish that exactly two dominate.
   - The mechanisms support the direction of both reductions, but the numerical values and PR 191’s remaining-time attribution remain unverified.

**Claim Results**
- **1 — computed, passes.** Normalized parsing reported `imports_equal: True`, eleven base declarations present, and `changed_base_declarations: []`.
- **2 — proved claim survives source review.** `sed_mul_lo_pair` and `sed_mul_hi_pair` state the required pair decompositions at `rocq/open/theories/SedenionNonAlternative.v:80` and `rocq/open/theories/SedenionNonAlternative.v:88`. The rewrites at lines 134–153 require no unstated hypotheses.
- **3 — measured, not independently verified.** The old single opaque proof accumulated sixteen full coordinate-ring branches. The new proof seals smaller octonion identities separately, which explains the lower peak.
- **4 — computed, passes with the redundancy finding above.** The diff adds exactly twelve declarations. No current importer exposes the duplicate basename.
- **5 — proved statement passes; exact-integer interpretation fails.** Normalized parsing reported `sed_mul_basis_statement_equal: True`. `sed_mul` has one definition at `rocq/open/theories/Sedenion.v:50`, and `CDFusedBilinear.sed_mul_fused_eq` targets it at `rocq/open/theories/CDFusedBilinear.v:67`.
- **6 — measured, not independently verified.** Reusing `sed_mul_fused_basis_xor` removes the former 256 coordinate-ring branches and plausibly explains the large reduction.
- **7 — computed, passes.** Diff and direct-import searches found none of `Admitted`, `admit`, `Axiom`, `Parameter`, `vm_cast_no_check`, `native_compute`, `bypass_check`, `Unset Guard Checking`, `-type-in-type`, or `-impredicative-set`. Both `git diff --check` commands returned cleanly.

**Other Structural Reuses**
- `rocq/open/verified/C910_OctonionAlternative.v:40`, `C910_octonion_right_alt_basis`: replace the eight basis cases and `abstract ring` with `oct_right_alt_gen` from `rocq/open/theories/C1542_MorHaStabilityArb.v:160`.
- `rocq/open/verified/C1463_CliffordMatrixBasis.v:384`, `coord_mul_zero`: rewrite with `sed_mul_zero_right` from `rocq/open/theories/CDNegLemmas.v:252`, then apply local `coord_zero` at `rocq/open/verified/C1463_CliffordMatrixBasis.v:341`.
- `rocq/open/verified/SedenionSignConventionBridge.v:34`, `basis_product_table`: replace the 256-product evaluation with `numeric_tower_basis_multiplication` at `rocq/open/theories/CDTowerSignCorrespondence.v:80`, transferred through `tz_to_R_mul`, `tz_basis_tower`, and injectivity.
- `rocq/open/verified/C582_IndexPlaneIncidence.v:273`, `basis_units_alternate`: reduce products through `sed_sign_is_tz_mul_basis_product` at `rocq/open/verified/SedenionSignConventionBridge.v:38` instead of evaluating the multiplication table again.

**Conjectures**
- **Hypothesis — low-half right alternativity:** for `x = (a,0)`, `(y*x)*x = y*(x*x)` for every octonion `a` and sedenion `y`. Exact probes found no counterexample across all `8 × 16` basis cases and 1,000 deterministic non-basis integer cases. Falsifier: one exact pair `(a,y)` violating the equation.
- **Hypothesis — high-half right alternativity:** the same identity holds for `x = (0,b)`. The same basis and 1,000-case integer probes found no counterexample. Falsifier: one exact pair `(b,y)` violating it.
- Full Moufang extensions should not be posited: basis probes already found counterexamples for all three standard Moufang forms, beginning with low-half `e₁` and operands `(e₁₀,e₄)`, `(e₂,e₁₂)`, and `(e₂,e₄)`, respectively.