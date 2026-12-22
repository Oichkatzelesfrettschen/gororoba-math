# Review brief: the Cayley-Dickson tower with doubling parameters

Read-only review. Change no file. Material: the worktree (the reviewed worktree), `git diff origin/main...HEAD`. The Lean files build without
warnings and their axioms are in the allow list, so spend the read on what the statements say. For each claim give a verdict (confirmed,
falsified, unverified) with file and line, attack it with its falsifier, then list defects by consequence.

1. `ParamTower γ k` has the product (a, b)(c, d) = (a c + γ k conj(d) b, d a + b conj(c)), and with every γ i = -1 it is the
   existing `Tower R k` by a star ring isomorphism. Falsifier: a sign, an order of factors or an index of γ that differs.
2. `e_mul_e`: e_p e_q = sign(p, q) weight(p and q) e_(p xor q), where weight multiplies -γ i over the set bits. Falsifier: compute a
   product at level 2 or 3 by hand and compare, with distinct parameters.
3. Level 2 is associative and level 3 alternative over every commutative ring, at every parameter vector, zero included.
   Falsifier: a hypothesis on γ or on the ring hidden in a `variable` line.
4. `exists_mul_eq_zero`: a parameter γ j = u u with j < k gives nonzero a, b with a b = b a = 0 at level k. Falsifier: a level or a ring
   where the witnesses vanish.
5. The counts: over a finite field with q elements and 2 nonzero, γ i nonzero for i < n and n >= 2, q^(2^n - 2) elements square to zero and
   q^(2^n - 2) + q^(2^(n-1) - 1) idempotents differ from 0 and 1. Falsifier: a wrong exponent (truncated subtraction in ℕ), a missing
   hypothesis, or the case n = 2 over F_3 (9 and 12).
6. In characteristic two the square-zero count is q^(2^n - 1) at every parameter vector, zero included. Falsifier: n = 0 or n = 1 at a zero
   parameter.
7. `ci/compare_parameter_tower.sh` compares the Lean definition with the Rocq definition on cases that include distinct and zero
   parameters, and rejects a reversed parameter vector. Falsifier: a way for the comparison to pass on an empty or truncated case list.
8. Docstrings, docs/statements-and-proofs.md and row A5-763 of ci/claims/ledger.tsv claim no more than the theorems. Falsifier: a wider
   sentence.
