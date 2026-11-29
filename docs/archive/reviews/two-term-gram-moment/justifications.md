# Findings and decisions for the last review of gororoba-math PR 162 (head 1e987db6b)

Report: codex gpt-daybreak-blue (local/reviews/two-term-gram-moment/codex.md in the worktree) on head f31f29ddb.

1. Module prose omitted i != j and the nullity hypotheses, and stated the normalization without its field (codex 1). Fixed in e8b88309b and 1e987db6b: the docstring now assumes i != j for the block description, gives the nullity identity under a nontrivial ring with identity star and 2 left regular, and places the normalization over a field of characteristic zero, saying the normalized corollaries carry no Lean statement.
2. The e i - e j case was unstated (codex 2). Fixed: Tower.twoTerm i j s covers both signs; the partner entry carries bsign s, its square is unchanged (sq_bsign_sum_products), and sum_sq_twoTermGram_eq_finrank uses finrank_ker_mulLeft_e_sub_e for s = true.
3. Duplicate helpers (codex 3). card_bitVec' removed in favor of Tower.card_bitVec of TwoTermRecursion (now imported); the XOR lemmas are private (BasisIsometry's xor_left_inj_iff is not on the import path, so a private proof stays).
4. Public proof helpers and generic names (codex 4). bsign_sq, sum_ite_and and the XOR lemmas are private; gram became twoTermGram with twoTermGram_eq, _self, _partner, _eq_zero; sq_partner_entry became sq_bsign_sum_products. bsign stays public because twoTerm's statement uses it.
5. Measured on the compute host: lake build of the module is warning-free at e8b88309b; the full gate at 1e987db6b runs now and its result is added to the PR body.
