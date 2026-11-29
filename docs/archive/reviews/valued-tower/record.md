# Review record: residue and valuation laws, surreal coefficient models (PR 161)

Rounds, in the order the workspace guide sets (owner choice of local reviewers, 2026-11-29):

1. Local: agy on gemini-4-neon-medium and codex on gpt-daybreak-blue-latest (high), on one brief, read-only, at head
   11127f6c6.
2. Fixes: c02ac4817 (residue map for every valuation through the quotient by ltIdeal v 1, the HahnSeries instance
   nrm_mul_lt_iff_hahn, res-free norm bounds, Series.valuation_mul in place of a vacuous equivalence, the bounded
   domain stated in TruncatedHahn) and 7400dabfb (coeffZero onto Q with its kernel statement,
   nrm_mul_lt_iff_coeffZero, nrm_mul_eq_of_le_three_hahn, the level-0 leading residue). Each was rebuilt with
   `lake build --wfail`, its axioms printed, and `ci/compare_surreal_coefficients.sh` rerun.
3. The Advisor last, on every finding justified against the source.
4. Hosted Codex at 7400dabfbb: no major issues.

| Finding | Source | Disposition |
|---|---|---|
| hres has no instance | agy, codex | Fixed in c02ac4817 and 7400dabfb |
| TruncatedHahn.lt_valuation_mul_iff is vacuous over a field | agy | Fixed in c02ac4817 (removed; Series.valuation_mul) |
| nrm_mul_le and nrm_associator_le take an unused res | agy | Fixed in c02ac4817 |
| Rust i128 bounds absent from the Lean model text | agy, codex | Fixed in c02ac4817 (docstring) |
| leadResidue depends on a chosen scalar | codex | Boundary: the zero-product and zero-associator predicates are invariant under the choice; the representative is not canonical |
| comparison omits the Cayley-Dickson functions of the Rust crate | agy | Boundary: the tower law is ValuatedTower; a Lean model of hahn_cd_multiply and valuation_jump is open work |
| comparison compares only a stripped copy | brief falsifier | Refuted: it runs the compiled library first (codex, agy) |
