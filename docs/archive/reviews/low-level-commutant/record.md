# Review record: rank of the commutant of the left tables at levels 1 and 2, and from level 3 on

Pull request 366, branch `algebra/low-level-commutant`. Tier T3 (`lean/` and the claims ledger), read by `workspace/review_tier.py` of gororoba-infrastructure.

Readers, per the owner's ruling of 2026-12-18 (codex is out of usage until 2026-12-21, so no codex reader and no hosted `@Codex review` round): `agy` on gemini-4-neon-low and the free `opencode-go/subq-savant-1.4-free` and `opencode/muse-ember-1.1-free` readers on one brief (`brief.md` beside this file), then the Advisor. agy read 7fd3adf01. Savant's read straddled the push of f91c351b8 (the module went from 158 to 187 lines during the read), and Muse read f91c351b8. No reader could run Lean or `gh`; Savant and Muse could not read gororoba-quantum.

| Claim | agy | Savant | Muse | Disposition |
|---|---|---|---|---|
| 1. `mem_leftCommutant_iff_of_le_two` at `k ≤ 2` | confirmed | confirmed | confirmed | holds |
| 2. Rank `2 ^ k` at `k ≤ 2` over every nontrivial commutative ring, as endomorphisms and as matrix centralizers | confirmed | confirmed | confirmed | holds |
| 3. A5-633 proved by the listed declarations at its generality | confirmed | the proof column omits the ring-general theorem the note asserts | same; and the source field is unread | the source row at gororoba-quantum 8c127f046 states the dimensions over the rationals, which `finrank_leftTable_centralizer_rat_one` and `_rat_two` state; the ring-general theorems join the proof column in the title commit |
| 4. Module docstring | the rank-1 sentence at line 23 omits `Nontrivial` (over the trivial ring the rank is 0) | the title names levels 1 and 2 only | brevity, no falsehood | the docstring names "over a nontrivial ring" and the theorem states `[Nontrivial K]` (f91c351b8); the title names both ranks (title commit) |

## Findings and dispositions

1. agy 1, the trivial-ring rank: fixed in f91c351b8, which adds `finrank_leftTable_centralizer_of_isLeftRegular` with `[Nontrivial K]` and the docstring clause.
2. Savant 1 and Muse 2, the proof column of A5-633: fixed in the title commit, which lists `finrank_leftTable_centralizer_of_le_two` and `finrank_leftTable_centralizer_of_isLeftRegular`.
3. Muse 1, the field of the source: refuted by the source row, which works over the rationals; the rational theorems state it.
4. Savant 2, the title: fixed in the title commit.
5. Savant 3, the moving head: the record names each reader's head; the final head differs from f91c351b8 in the title line and one ledger cell, and the workstation verification below runs on the final file.
6. Muse 3, docstring brevity: no change needed; the section variables carry `TrivialStar`.

## Conjectures

- Over `ZMod 4` at `k ≥ 3` the right nucleus is `R ⊕ (ann 2)^(2^k − 1)`, so the commutant is not free and `Module.finrank` hides its 2-torsion (agy 4.2, Savant 2). Computed at `k = 3` with the standard Cayley-Dickson doubling `(p,q)(r,s) = (pr − s̄q, sp + qr̄)`, which may differ from `Tower` by sign conventions: the associator coefficients of basis triples are 0 and ±2, and the right nucleus has 512 of the 65536 elements, the predicted `4 · 2^7`. A Lean statement stays open.
- Over a ring of characteristic 2 the associator vanishes, so the rank is `2 ^ k` at every level (hypothesis; falsifier: a nonzero associator coefficient mod 2).
- The instance over `ℤ` at `k ≥ 3` is a one-line corollary of `finrank_leftTable_centralizer_of_isLeftRegular` (agy 4.1, Savant 3).

## Measured

On the compute workstation (Lean 4.35.0), on the file of f91c351b8: `lake build --wfail` exits 0; the scoped axiom audit reads 30 declarations, none outside the allow list; `lake env leanchecker --fresh GororobaMath.CayleyDickson.LowLevelCommutant` exits 0. `python3 ci/check_claims_ledger.py` reads 1507 rows. The same three steps on the final file (sha256 2e5ec6bf54ed92ec…, the head of this branch) exit 0, the audit again reading 30 declarations.
