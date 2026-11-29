## Verdict

The formal Gram-entry and second-moment chain is sound at `f31f29ddb`. A small revision should precede merge because the prose exceeds the proved domain, the companion advertises the unstated subtraction case, and several new public helpers duplicate library results.

## Findings, ranked by consequence

1. **Moderate — [proved] The module narrative omits essential hypotheses.** [TwoTermGramMoment.lean:13](<lean/GororobaMath/CayleyDickson/TwoTermGramMoment.lean:13>) describes two distinct column entries and states `G c c = 2` without first assuming `i ≠ j`. For `i = j` over characteristic zero, both terms occupy one row and `G c c = 4`. Lines 23–25 also identify `alignedPairCount` with nullity and divide by `4` without stating the final theorem’s `Nontrivial R`, `TrivialStar R`, and left-regularity of `2`, or a field supporting division. Characteristic two supplies a real countercase: the signs collapse while the Boolean aligned-pair count does not. Add `i ≠ j` before the block description; qualify the nullity claim by the hypotheses of `sum_sq_gram_eq_finrank`; place the normalization over `ℚ`, `ℝ`, or a characteristic-zero field.

2. **Moderate — [proved] The advertised `e i - e j` domain lacks a formal moment statement.** The Lean module defines only the plus Gram matrix at [TwoTermGramMoment.lean:70](<lean/GororobaMath/CayleyDickson/TwoTermGramMoment.lean:70>), while the companion advertises `t = ±1` at [pathion_gram_moment.py:3](<worktrees/gororoba-quantum/pathion-gram-moment/gororoba_quantum/pathion_gram_moment.py:3>). Its present operands all use `t = 1` at [pathion_gram_moment.py:44](<worktrees/gororoba-quantum/pathion-gram-moment/gororoba_quantum/pathion_gram_moment.py:44>), and its tests cover only those operands at [test_pathion_gram_moment.py:29](<worktrees/gororoba-quantum/pathion-gram-moment/tests/gororoba_quantum/test_pathion_gram_moment.py:29>). State the subtraction form. A sign-parameterized Gram theorem with `τ² = 1` gives both forms cleanly; a separate `sum_sq_gram_sub` is the smaller patch. The partner entry changes sign, its square stays fixed, and `finrank_ker_mulLeft_e_sub_e` supplies the same nullity.

3. **Low — [proved] The file adds a third cardinality proof and overlapping XOR helpers.** `card_bitVec'` at [TwoTermGramMoment.lean:149](<lean/GororobaMath/CayleyDickson/TwoTermGramMoment.lean:149>) duplicates `Tower.card_bitVec` at [ScalarMutation.lean:188](<lean/GororobaMath/CayleyDickson/ScalarMutation.lean:188>) and [TwoTermRecursion.lean:216](<lean/GororobaMath/CayleyDickson/TwoTermRecursion.lean:216>). `xor_left_inj'` at line 97 overlaps [BasisIsometry.lean:59](<lean/GororobaMath/CayleyDickson/BasisIsometry.lean:59>); the partner equivalences at lines 105–118 are consequences of [TwoTerm.lean:70](<lean/GororobaMath/CayleyDickson/TwoTerm.lean:70>) and XOR cancellation. Direct reuse would create undesirable import edges, so move one canonical cardinality and XOR-injectivity lemma into `TowerModule.lean` or `TwoTerm.lean`, then update all consumers. The apostrophe currently records the collision instead of resolving it.

4. **Low — [proved] Proof helpers and generic names enter the public `Tower` API.** The public section exports `bsign`, `sum_ite_and`, three local XOR lemmas, and `card_bitVec'` at [TwoTermGramMoment.lean:38](<lean/GororobaMath/CayleyDickson/TwoTermGramMoment.lean:38>). `gram` and `gram_eq` are also broad names inside an already large namespace. Keep proof-only helpers private; give retained declarations mechanism names such as `twoTermGram` and `twoTermGram_eq`. `sq_partner_entry` is a claimed result, but `sq_sum_bsign_products` would describe its actual statement more precisely.

## Claim audit

- **[proved] Claims 1–2:** `repr_e_add_e_mul_e`, `gram_eq`, `gram_self`, `gram_partner`, and `gram_eq_zero` state the claimed coordinate and entry formulas. The distinctness caveat belongs in the module prose.
- **[proved] Claim 3:** `sq_partner_entry` matches `pairSign c = pairSign (partner c)` after `partner_partner`; `sum_sq_gram_row` performs that binding correctly.
- **[proved] Claim 4:** `sum_sq_gram` counts each aligned pair twice and contributes `8` per pair. `sum_sq_gram_eq_finrank` invokes the correct nullity theorem.
- **[proved] Normalization:** Symmetry gives `tr(G²) = ∑c,d Gcd²`. At level five, `S = 128 + 8N`; hence `tr((G/4)²)/32 = S/512 = (N + 16)/64`. An aligned block `[[2, ±2], [±2, 2]]` gives `1/2`; a misaligned block `diag(2,2)` gives `1/4`. The arithmetic is correct, but no Lean theorem currently states this normalized corollary.
- **[proved] Placement:** The file sits under its Cayley–Dickson subject, uses the correct namespace, and enters the root library at [GororobaMath.lean:107](<lean/GororobaMath.lean:107>).

## Hypotheses

The chain through `sum_sq_gram` already needs only `StarRing R`; the prose can therefore weaken its identity-star convention for the purely Gram-theoretic results. `TrivialStar R` first becomes essential when `mulLeft` and the nullity theorem enter.

The hypotheses `i ≠ j`, `Nontrivial R`, and left-regularity of `2` remain essential for the stated final result. `gram_eq_zero` already omits `i ≠ j`. Some Boolean and finite-sum helpers admit weaker algebraic classes, but privatizing or consolidating them gives a cleaner result than enlarging their public generality.

## Verification status

- **[measured]** Owner-supplied evidence records a warning-free Lean 4.35.0 build and a passing `sh ci/check.sh` with 105 modules and kernel replay at `f31f29ddb`.
- **[proved]** Read-only inspection confirms the requested head, a clean worktree, the two-file diff, and a clean `git diff --check`.
- **[hypothesis check, not run here]** After adding subtraction coverage, run `cd lean && lake build --wfail GororobaMath && cd .. && sh ci/check.sh`. Confirmation is exit status `0`, zero warnings, 105 admitted modules, and successful kernel replay; any warning, changed module count without an explained addition, or replay rejection refutes readiness.

