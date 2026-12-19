# Review record: rational upper enclosure of the limiting Gram mass beyond four

Pull request 371, branch `cayleydickson/gram-upper-bound`. Tier T3 by the workspace guide (a proof under `lean/` and a claims row); `workspace/review_tier.py` was not run on this diff.

The readers follow the owner's ruling of 2026-12-18: codex is out of usage until 2026-12-21, so this round has no codex reader and no hosted `@Codex review` round. `agy` on gemini-4-neon-low and the free `opencode/subq-savant-1.4-free` reader read one brief (`brief.md`) on 5a25a8833, which held `GramLimit.gramUpper` alone. Savant proposed applying it to `limitingLaw` inside the library; that corollary (9adde3c08), the merge of main (1a992f261) and the claims row (8743ec556) then took one delta pass by both readers (`brief-delta.md`). The Advisor reviews last. Neither reader could run Lean; both checked the arithmetic exactly.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. Q(4)² · 1_(4,∞) ≤ Q² pointwise | holds; Q(4 + y) − Q(4) = 8589885241455y³ + 77433294342600y² + 221143006545330y | holds; same coefficients, cross-checked at y = 1 | holds |
| 2. Coefficients of Q² and the final quotient | holds; moment sum 1101511310947587949092241564, gcd 1 | holds by hand | holds |
| 3. The hypotheses admit a measure | holds; Hankel and shifted Hankel minors positive, a four-point measure on [0, ∞) | holds; `represents` gives one | holds |
| 4. Scope text | docstring holds; PR body unreadable in the sandbox | same | holds; the body names the corollary |
| Delta 1. `limiting_upper_exact` follows by name resolution and moment values | holds | holds; `target` resolves to `Tower.target` | holds |
| Delta 2. No certificate-tree or seventh-order import | holds | holds; the only seventh-order routes (`GramCanonical`, `GramFactorial`) lie outside the closure | holds |
| Delta 3. "Upper enclosure" may move to proved | holds | holds; no axiom report recorded for the corollary | moved in 8743ec556; the hosted audit covers it (below) |

## Findings and dispositions

1. agy, commit 5a25a8833 has no evidence sentence in its body. Boundary: the commit is pushed and history is not rewritten; 9adde3c08 and this record carry the build and audit.
2. Savant, the bound is not applied to the limiting law. Fixed in 9adde3c08: `AllOrders.limiting_upper_exact` in `GramUpperExact.lean`, a module above `GramAllOrders` (an application inside `GramTail` would close an import cycle through `GramSupport`). It sharpens `limiting_upper` from 2886/100000 to 5637793722697/195379853383612 with no moment above order six, so the work row's certificate-tree route is not needed.
3. Savant nit, the docstring phrase "the square of the cubic Q over Q 4 ^ 2": kept; the formula is unambiguous in context.
5. Savant delta, no axiom report for `limiting_upper_exact`: the hosted `build` log of head 8c360d6bf reads "axiom audit: GororobaMath: 19397 declarations, 0 outside the allow list", and the root imports `GramUpperExact`.
6. Savant delta, the direct imports of `GramSecond` through `GramSixthMean` are partly redundant: kept; they name the modules whose limits the proof cites.
4. Savant nit, `gramTail` concludes in `ENNReal` and `gramUpper` in `Measure.real`: kept; `limiting_upper`, the statement this one sharpens, uses `Measure.real`.

## Measured

- `lake env lean -DwarningAsError=true GororobaMath/CayleyDickson/GramTail.lean` on the compute workstation under a 2 GB memory scope: exit 0, 22 s; `#print axioms GramLimit.gramUpper`: `propext`, `Classical.choice`, `Quot.sound`.
- Exact rational replay on the compute workstation (sympy): the seven coefficients, Q(4) = 195379853383612, the positive shift coefficients, the bound 5637793722697/195379853383612 ≈ 0.0288556, and four positive leading Hankel minors.
- `GramUpperExact.lean` needs the oleans of `GramAllOrders` and its chain; a build of that chain under the 2 GB scope exited 143 after 6 s with two modules built (cause not read), so the hosted `build` job (`ci/check.sh --build`: changed modules and their importers, then the axiom audit) is its check; on 8c360d6bf it passed in 1 h 3 min with 19397 declarations inside the allow list. The workstation kernel replay (`lean-full-gate`) is not run.
