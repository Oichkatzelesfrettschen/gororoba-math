# Registry claims that name a Rocq proof file

The ledger places 65 claims of the gororoba-open registry, read at the pin of `ci/claims/expected_sources.py`, whose
registry entry names a Rocq file of `rocq/open`. 61 of them had no row. C-030, C-032, C-034 and C-1126 had a row
reading `no-proof-owed` and are read again: C-1126 moves to `proved`, and the other three keep their status with a
note that says what the cited theorem states. Each status is a reading of the theorem statements. A Lean or Rocq build
did not run; `ci/check_claims_ledger.py` resolves each proof entry to a declaration.

The theorem column of a `no-proof-owed` or `owed` row names the theorems of the file that the registry cites; the
ledger row of such a claim holds no proof entry.

## Placements

| Claim | Status | Theorems | Reason |
|---|---|---|---|
| C-006 | no-proof-owed | `C006_oct_left_distr`, `C006_oct_norm_mul` | data integration claim; the cited theorems state octonion left distributivity and norm multiplicativity |
| C-007 | no-proof-owed | `C007_oct_norm_nonneg`, `C007_oct_norm_zero_iff` | physics and data claim; the cited theorems state that the octonion norm is nonnegative and vanishes only at zero |
| C-013 | owed | `C013_three_lines_per_point`, `C013_seven_automorphemes` | no theorem states the double cover of the 42 assessors; C013_AutomorphemesCoverage.v states that the Fano plane has seven lines, three through each point |
| C-017 | partial | `adjacent_same_boxkite`, `all_boxkites_uniform_xor` | proved for the 42 assessor planes by combining the two theorems; open: the other diagonal 2-blades and one theorem stating the implication |
| C-018 | partial | `add_monoid_laws`, `mul_monoid_laws`, `add_mul_add_zero_mul`, `div_add_add_zero_mul`, `zero_mul_zero`, `add_zero_mul_mul`, `inv_add_zero_mul`, `add_zero_div_zero` | the claim quotes a definition; the fraction wheel of every field satisfies its axioms (1) to (8); open: division by zero without partiality as a statement; the Rocq file the registry cites holds one three-element table, which C018_WheelAxiomsModel.v proves to be no wheel |
| C-024 | no-proof-owed | `C024_dim2`, `C024_dim4`, `C024_dim8` | software agreement claim; the cited theorems state norm multiplicativity at dimensions 2, 4 and 8 |
| C-027 | no-proof-owed | `C027_vacuum_value`, `C027_decreasing` | toy physics model; the cited theorems state the vacuum value and monotonicity of a natural-logarithm variant, not the zero crossing |
| C-030 | no-proof-owed | `C030_sed_assoc_nonzero` | physics modeling rule; the cited theorem states that one sedenion associator is nonzero |
| C-032 | no-proof-owed | `C032_assoc_nonzero`, `C032_assoc_has_norm` | physics claim; the cited theorems state that one octonion associator is nonzero with positive norm |
| C-034 | no-proof-owed | `C034_cd_doubling_identity` | physics claim from the literature; the cited theorem states that sedenion multiplication restricts to octonion multiplication on the low half |
| C-035 | partial | `C035_casimir` | the definition is the literal 6/24; open: the Casimir value of the 26 and the count of positive roots of F4 |
| C-039 | no-proof-owed | `C039_range`, `C039_monotone` | literature and software claim; the cited theorems state the range and monotonicity of the formula 4 - 2/(1+s) |
| C-1102 | no-proof-owed | `cross_block_witness`, `cross_block_nonzero_generic` | physics claim; the cited theorems state values of a dot product of three-component vectors |
| C-1126 | proved | `cross_sub_distributes` | the three-body use of the identity is interpretation |
| C-1127 | partial | `dot_bilinear`, `two_block_decomposition` | both identities proved for three-component real vectors; open: general block dimension |
| C-1131 | partial | `fractal_exponent_range`, `ratio_positive`, `metric_component_positive` | the product is proved for g_base > 0 and a scaling factor assumed positive; open: positivity of the power (r/r0)^(D_f-3) and the Riemannian metric statement |
| C-1132 | partial | `potential_bounded_below`, `rotation_preserves_modulus`, `wick_contractivity` | the bound on GM/r is proved for G, M > 0 and r >= r_min > 0 (GM/r is unbounded on r > 0), and the modulus for dt > 0; open: well-posedness |
| C-1234 | no-proof-owed | `valley_chern_antisymmetry`, `valley_chern_sum_zero`, `chern_valley_split_consistent` | physics claim; the cited theorems rest on axioms, among them trs_swaps_valleys, which assumes the sign flip under time reversal |
| C-1363 | partial | `C1363_alpha_zero_modulation_unity`, `C1363_alpha_zero_exact_recovery_sq` | the model law is supplied by the Rocq definition, so the recovery holds by unfolding it |
| C-1364 | partial | `C1364_zero_coupling_lambda_zero`, `C1364_zero_coupling_isotropic`, `C1364_positive_anisotropy_correction` | the tangential-pressure formula is supplied by the Rocq definition, so zero coupling holds by unfolding and positivity is a sign check |
| C-1507 | proved | `depressed_cubic_q_sign`, `cardano_trigonometric_root`, `eigenvalue_sum_equals_trace`, `vieta_product` | the theorems state the claim |
| C-1548 | partial | `moreno16_nb_lower_bound`, `moreno16_nb_complement_hmd`, `moreno16_nb_is_h_module_dim` | the record assumes dim = 4 * block_count, so the theorems are arithmetic; open: V_lambda itself and its H_a-block decomposition |
| C-1735 | partial | `idct8_butterfly_eq_dense`, `C1628_idct8_butterfly_eq_dense` | the dense form assumes the even-odd symmetry of the coefficient matrix; the registry words every 8x8 matrix, which is false without that symmetry |
| C-1736 | partial | `dp8_abs_bound`, `dp8_int7_within_2pow17`, `dp8_exact_threshold`, `fp24_admit_strict_spec`, `prod_abs_bound`, `dp4_lo_abs_bound`, `dp4_hi_abs_bound`, `fp24_int_exact_inclusive` | the integer bounds, those of each product and four-term half, and the exactness of every integer up to 2^17 at 17 bits of precision are proved; open: the exponent range of FP24, the rounding of each operation and one theorem that joins these parts |
| C-868 | partial | `C868_pg_lapse_is_one`, `C868_pg_spatial_flat` | the lapse is computed from definitions that build in the shift sqrt(2M/r) and gamma_rr = 1; open: the ADM decomposition of the metric and the full spatial metric |
| C-870 | no-proof-owed | `C870_gating_nontrivial`, `C870_shape_active` | numerical warp-sweep claim; the cited theorems state that a logistic gate lies in (0,1) and a shape function equals 1 at the origin |
| C-872 | partial | `worldline_quadrature_energy_bound` | the energy of every admissible finite quadrature is bounded; open: the pillar-in-cavity geometry as an admissible integrand and the convergence of the Monte Carlo estimate |
| C-873 | partial | `worldline_quadrature_energy_bound` | the energy of every admissible finite quadrature is bounded; open: the sphere-in-cylinder geometry as an admissible integrand and the convergence of the numerical estimate |
| C-875 | no-proof-owed | `C875_vacuum_constraint`, `C875_minkowski_constraint`, `C875_constraint_linear_rho`, `C875_vacuum_balance` | physics claim about Schwarzschild data; the cited theorems state the constraint expression at zero density and at zero curvature, not on Schwarzschild data |
| C-877 | partial | `C877_zero_coupling` | the York-time correction is defined as a product with alpha, so it vanishes by unfolding; open: the other correction terms and the ADM recovery |
| C-878 | partial | `C878_attractor_zeroes_correction` | the York-time correction is defined with the factor F - F_vac, so it vanishes at the attractor by unfolding; the stress-energy clause is false in the model: C878_stress_energy_at_attractor_zero_beta gives nu_0 k^2 / 2 |
| C-882 | owed | `C882_dim16`, `C882_dim32`, `C882_k4`, `C882_k8`, `C882_octahedron_edges`, `C882_spectral_gap_k222`, `C882_dim64_upper_bound`, `C882_growth_4_to_8` | no theorem states the zero-divisor adjacency decomposition; C882_ParityCliqueExact.v states the clique edge-count arithmetic |
| C-883 | partial | `C883_range`, `C883_monotone` | containment in (2,4) and monotonicity proved; open: that every value of (2,4) is attained |
| C-884 | proved | `neg_dim_product_degeneracy`, `neg_dim_degeneracy_witness` | the w_eff formula is the premise of the claim |
| C-885 | partial | `s3_invariant_diagonal_equal`, `s3_invariant_offdiag_equal`, `s3_invariant_democratic_iff_diag_eq_offdiag`, `democratic_mixing_normalized` | at most two parameters and the value 1/3 proved; open: that every pair (a,b) gives an invariant form |
| C-886 | proved | `C886_bd_gamma_deviation` | the theorems state the claim |
| C-887 | proved | `C887_bd_gamma_range` | the theorems state the claim |
| C-888 | proved | `C888_bd_gamma_monotone` | the theorems state the claim |
| C-889 | partial | `C889_cassini_threshold` | bound proved for omega > 43477; open: the cross-multiplied threshold omega > 43476.26 |
| C-890 | proved | `C890_nordtvedt_bound` | the theorems state the claim |
| C-891 | proved | `C891_gpb_geodetic` | the theorems state the claim |
| C-892 | proved | `C892_eh_dichroism_ratio` | the coefficients 8/45 and 14/45 are premises |
| C-894 | proved | `C894_complex_associativity` | the theorems state the claim |
| C-895 | proved | `C895_complex_norm_multiplicative` | the theorems state the claim |
| C-896 | proved | `C896_complex_conj_antimorph` | the theorems state the claim |
| C-897 | proved | `C897_quat_associativity` | the theorems state the claim |
| C-898 | proved | `C898_quat_norm_multiplicative` | the theorems state the claim |
| C-899 | proved | `C899_quat_conj_antimorph` | the theorems state the claim |
| C-900 | proved | `C900_quat_re_comm` | the theorems state the claim |
| C-901 | proved | `C901_quat_quadratic_identity` | the theorems state the claim |
| C-902 | proved | `C902_quat_imaginary_square` | the theorems state the claim |
| C-903 | proved | `C903_quat_re_square` | the theorems state the claim |
| C-906 | proved | `C906_quat_inverse_right`, `C906_quat_inverse_left`, `quat_norm_sq_zero_iff` | the theorems state the claim |
| C-907 | proved | `ij_eq_k`, `ji_eq_neg_k`, `C907_quat_noncommutative` | the theorems state the claim |
| C-911 | partial | `C911_rotation_preserves_norm` | proved for the vector part of q v q*; open: that its real part is zero, so that the vector norm is the norm of q v q* |
| C-912 | proved | `C912_rotation_composition` | the theorems state the claim |
| C-913 | proved | `C913_fano_antiresonance` | the theorems state the claim |
| C-914 | partial | `C914_tcmt_unitarity` | proved for gamma_e > 0; open: gamma_e = 0 with delta != 0 |
| C-915 | proved | `C915_entropy_symmetry` | the theorems state the claim |
| C-916 | partial | `C916_entropy_max_value` | the value ln 2 proved; open: that it is the maximum |
| C-917 | proved | `C917_entropy_nonneg` | the theorems state the claim |
| C-918 | proved | `C918_complex_is_commutative` | the theorems state the claim |
| C-919 | proved | `C919_quat_loses_commutativity`, `C918_complex_is_commutative` | the theorems state the claim |
| C-920 | proved | `C920_quat_is_associative` | the theorems state the claim |
| C-931 | partial | `C931a_heat_kernel_at_zero`, `C931b_heat_kernel_positive`, `C931c_spectral_dim_nonneg` | P and d_s are defined as the claimed formulas; open: their derivation from the graph Laplacian, the limits and the positive peak |

## Counts

| Status | Claims |
|---|---|
| proved | 28 |
| partial | 23 |
| owed | 2 |
| no-proof-owed | 12 |

## Registry wording that says more than the theorems prove

Each claim below carries "Kernel-checked" or "Formal proof" wording in the registry statement or status note, and its
row does not read `proved`. `ci/claims/cited_as_proved.py` reports them. The wording is the registry's, in
gororoba-open.

C-006, C-007, C-013, C-017, C-018, C-024, C-027, C-030, C-032, C-034, C-035, C-039, C-1102, C-1127, C-1131, C-1132, C-1234, C-1363, C-1364, C-1548, C-1735, C-1736, C-868, C-870, C-872, C-873, C-875, C-877, C-878, C-882, C-883, C-885, C-889, C-911, C-914, C-916, C-931.

## Registry text that is false or does not match its file

- C-878 states a zero stress-energy source at the attractor. The model gives nu_0 k^2 / 2 there at beta = 0
  (`C878_stress_energy_at_attractor_zero_beta`). The status note names `C878_VacuumAttractor.v`; the file is
  `C878_ImbalanceAttractor.v`.
- C-1132 calls the potential bounded for r > 0. GM/r is unbounded on r > 0, and the theorem assumes r >= r_min > 0.
- C-1735 says every 8x8 real coefficient matrix. The dense form of the theorem assumes the even-odd symmetry of the
  matrix, with 32 free coefficients.

## Review

Two readers read the branch at two heads: gemini-4-neon-high (agy) and deepseek-v4.1-flash#high (opencode). Their
corrections are in the rows above: C-018, C-872, C-873 and C-1736 gained the library theorems that cover a part of the
claim, C-911 and C-914 moved from `proved` to `partial`, and the notes of C-878, C-1131, C-1132, A5-786, A5-791 and
A5-792 name their hypotheses. One finding is kept as it was: C-039 stays without a proof owed, since the theorems of its
file state the range and monotonicity of the ansatz 4 - 2/(1+s), and the claim speaks of a trend in the literature and
of a finite-graph computation. Their findings on
`cited_as_proved.py` (repeated columns, ids and ledger sources, malformed ids, an absent statement) and on counts of the
records are fixed in the script, its test and the texts. The Advisor read the branch last, at 7b28998c0, and ruled to proceed once the diff and
the commit messages held no local path, host name or row id; the search found none.
