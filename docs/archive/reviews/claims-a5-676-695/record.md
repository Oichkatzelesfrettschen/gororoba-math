# Review of the claims rows A5-670 and A5-676 to A5-695 (pull request 163)

The owner chose no local reviewer and agy on gemini-4-neon-medium as red team. Neon read head 9dbf7c2c2 read-only,
computed nothing, and changed no file ([brief](brief-redteam.md)). It confirmed the 30-word statement cuts of all 21
rows and the README counts. Its findings, each checked against the declarations and the README rules, land in
5ae1d2e06.

| Finding | Disposition |
|---|---|
| A5-687 reads `proved`, but no cited declaration states that an isomorphism preserves re and B (they are steps inside `sq_eq_sq_of_mutMul_equiv`) | Fixed in 5ae1d2e06: `partial`, the note naming the two steps |
| The A5-693 note calls `mutMul_scaleRe_of_re_eq_zero` the congruence, which it states only in its denominator-free form | Fixed in 5ae1d2e06: the note quotes the identity and names the congruence, the Moore-Penrose identity and the A5-681 scaling as open |
| A5-685 quantifies over a class of fields | Fixed in 5ae1d2e06: quantifier `ring-class`, clause "Statement over every level or ring class", with the t = 0 failure and the moving complex kernel in the note |
| A5-695 joins a statement over every t with a rank certificate | Fixed in 5ae1d2e06: placement `both`, owed |
| The A5-686 and A5-688 notes omit open parts; A5-688 also rests on `dot_mutMul_e_self` | Fixed in 5ae1d2e06: notes complete, `dot_mutMul_e_self` cited |
| README line 109 says one row uses `both`; the PINS comment says A5-668 | Fixed in 5ae1d2e06: four `both` rows named, the comment reads A5-695 |
| A5-680 asserts a consequence for every nullity-4 arc beside finite span checks | Fixed in 5ae1d2e06: placement `both`, owed |

## Advisor

The Advisor reviewed last and confirmed the Neon dispositions against the declarations: `dot_mutMul_e_self` states
the norm of each basis product of a mutated pure left multiplication, and A5-623, the precedent for A5-685, reads
`ring-class`. It raised three items, settled in the commit that records this section.

- The pin move re-digests every findings row, so the rows whose text changed since the earlier pins (6d2cdac90, and
  8c2ff235 for A5-671) are re-read. Four changed: A5-657 now proves a precise Pfaffian identity on the 30 doubly pure
  units at VB and N+- (survives to proved), so it moves from `none` to a Rocq certificate, owed, with its new statement
  cell; A5-660 moves from open to survives over every nullity-4 arc, so it moves from `none` to a Lean statement,
  owed; A5-667 and A5-671 changed only in their evidence columns and keep their placements.
- A5-690 asserts finite facts at two named Q beside the statement over every definite Q, so it takes `both`, owed.
- The scrubbed brief names repository-relative paths in place of placeholders.

The README counts read 18 Lean owed, 24 Lean partial, 3 Lean proved, 4 both owed, 1 both partial, 193 none, 414
Rocq owed, 9 Rocq partial and 2 Rocq proved, 668 rows in all, and the clause "the source does not assert the claim"
covers 200 rows. `sh ci/check.sh` passed at 9dbf7c2c2; the final head's checks follow in the pull request.
