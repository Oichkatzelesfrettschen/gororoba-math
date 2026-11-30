# Review record: findings pin move to gororoba-quantum 9f13e44c4 (PROOF-162, PROOF-142)

The owner chose `codex` on gpt-daybreak-blue-latest at high effort on 2026-11-29. It ran read-only at 604c1814, with MCP servers off except `arxiv` and `zbmath`. Its sandbox blocks sockets, so it ran no computation on the compute workstation, and it read the ledgers and sources only. The Advisor reviewed last.

## Findings and dispositions

1. A5-720 combined Lean-proved identities with fixed-level certificates, which puts it on both axes, not on lean alone (codex). Fixed: the row reads `both`, partial, and its note names every open part.
2. The note of A5-706 said the vanishing for n <= 3 is not formalized, but `Tower.map_mul_ne_zero_of_le_three` proves it (codex). Fixed: the theorem is in the proof column, and the note leaves only the Tarski-Seidenberg transfer open.
3. The comment above `QUANTUM_FINDINGS` described rows up to A5-695 (codex). Fixed.
4. Advisor, last:
   - A5-242, A5-409 and A5-605 changed text at the new pin. A diff shows only an appended evidence path and a new date, so their placements hold.
   - The owed rows were searched for existing proofs. `CdTowerG2DerivationSpan.v` proves the level-4 case of A5-672, which now reads partial through `GaussianG2SpanRegular.derivations_spanned_gaussian`.
   - `Tower.mutMul_eq_zero_iff_mul_scaleRe_inv` carries the kernel rule behind claim 1 of A5-720 and joins its proof column.
   - Pool row PROOF-142, of another session, names A5-700 to A5-703 and A5-706, with the same placements. This change covers it.

## Validation at the final head

On the compute workstation:
- `check_claims_ledger.py`: 1432 rows.
- `expected_sources.py`: 1432 sources.
- A recount of the 694 findings rows equals the README counts.
