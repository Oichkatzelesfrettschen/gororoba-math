# Review record: first-order lifts and Bose tails of the family-385 manuscripts

Pull request 368, branch `atg/first-order-lift-bose-tail`, the successor of pull request 359. Tier T3 (`lean/`), read by `workspace/review_tier.py` of gororoba-infrastructure.

Readers, per the owner's ruling of 2026-12-18 (codex is out of usage until 2026-12-21, so no codex reader and no hosted `@Codex review` round): `agy` on gemini-4-neon-low and the free `opencode-go/subq-savant-1.4-free` reader on one brief (`brief.md` beside this file), then the Advisor. Both read 968e2b14c, the head of pull request 359, whose content is the first commit here. Neither could run Lean; Savant could not read the manuscripts.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. `FirstOrderLift`: jet product, power rule, squaring display up to `ξ`, separator | confirmed; the separator is narrower than its proof | confirmed; the "up to `ξ`" limit is real (counterexample in `ℚ[ξ]/(ξ²)`) | holds; separator generalized |
| 2. `BoseFermiTail`: tails, log-derivatives, capacity, projection-tail antiderivative | confirmed | confirmed | holds |
| 3. The doc section maps each theorem to its source lines and names what stays unformalized | the count "eleven" is wrong | the count is wrong; the projection-tail limit is prose only | fixed |

## Findings and dispositions

1. Both readers, the theorem count: fixed in the second commit, which counts the fourteen theorems of the two modules.
2. agy 2, `dvd_first_order_iff` fixed `ℤ` though its proof holds in every commutative ring: fixed in the second commit.
3. agy 3, author `Claude` and a subject without a component on 968e2b14c: fixed by the first commit of this branch, which carries the owner as author and an `atg:` subject; pull request 359 closes with a pointer here, since no record cites its commit.
4. Savant, the improper integral the docstring names: fixed in the second commit by `projection_tail_limit`, `∫ v in y..Y, y (1 + v) e^(−v) / v² → e^(−y)` as `Y → ∞`.

## Conjectures (Savant)

- The exact `p`-valuation of the separator coefficient `p^(r−1) (r c + p u)` is `r − 1 + v_p(r c + p u)`; `dvd_first_order_iff` states only the `r = 1` against `r ≥ 2` dichotomy. Falsifier: `p = 2, r = 2, c = 1, u = 0` gives `v_2 = 2`, so "keeps a factor `p`" is not "keeps exactly one".
- The `n`-fold jet product and the Fermi pairing `Σ (−1)^m e^(−(m+1)z) = −(d/dz) log(1 + e^(−z))` follow from stated theorems; neither is stated.

## Measured

On the compute workstation (Lean 4.35.0), on the files of ec583aef9: `lake build --wfail` exits 0 with no warning; the scoped axiom audit reads 11 declarations for `FirstOrderLift` and 21 for `BoseFermiTail`, none outside the allow list; `lake env leanchecker --fresh` exits 0 on each module. The verified files have the sha256 of ec583aef9 (`FirstOrderLift.lean` 65b7df617f476dc7…, `BoseFermiTail.lean` fd38ca660caac5b6…).
