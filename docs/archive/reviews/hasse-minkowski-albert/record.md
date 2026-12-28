# Review record: ports of the Hasse-Minkowski theorem and the Albert algebra

Pull request 412. Tier T3 (path under `lean/`, over 300 changed lines). First head: 31839978. Resolved head before this record:
the commit before this one.

## Claims given to the readers

1. `HasseMinkowski.hasseMinkowski` states the Hasse-Minkowski theorem over ℚ.
2. `HasseMinkowski.meyer` states Meyer's theorem, and its hypotheses can hold together.
3. The Albert-algebra statements say what `docs/upstream-ports.md` says of them.
4. Each file and `docs/upstream-ports.md` meet the terms of Apache-2.0 section 4.
5. No ported definition suggests an identity with a definition of this library that is not proved.
6. The quoted build, axiom, replay and repeated-name results.

## Readers

| Seat | Reader | Commit read |
|---|---|---|
| Pair, first | agy, gemini-4-neon-low | 31839978 |
| Pair, second | opencode-go/subq-savant-1.4-free, high | 31839978 |

Both found claims 1 and 2 to hold: the real place is in `EverywhereLocallyIsotropic`, degenerate forms and dimension 0 are
covered, and `⟨1, -1, 1, 1, 1⟩` meets the hypotheses of `meyer`.

## Findings and dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | both | The port table omits the strong rank condition of `finrank_eq_twentySeven`, which fails for the zero ring. | Fixed in dae89528. |
| 2 | both | The table omits `CommRing R` and `Invertible (2 : R)` for the two Jordan instances. | Fixed in dae89528. |
| 3 | both | The document compares `TauCeti.CayleyDickson` with `CayleyDickson.Tower` alone, not with the library's `CayleyDickson` structure. | Fixed in dae89528. |
| 4 | opencode | `TauCeti.Octonion` has no stated relation to the octonions of the tower. | Fixed in dae89528: the document says that no theorem relates them. |
| 5 | opencode | Three docstrings point at a repository NOTICE file that does not exist. | Fixed in dae89528: they name `docs/upstream-ports.md`. |
| 6 | opencode | `Reciprocity.lean` calls Hilbert reciprocity unproved and proves it at its end. | Fixed in dae89528. The sentence is upstream's. |
| 7 | agy | The ports declare in the namespaces of their sources, while the guide asks for the subject's namespace. | Boundary: the names stay equal to upstream, so the two can be compared; `docs/upstream-ports.md` states it (dae89528). |
| 8 | opencode | The reader could not compare the attribution and headers with upstream. | Refuted as a doubt: a script compared them with the source checkouts; 38 of 38 headers and every line of the attribution are equal. |
| 9 | both | The quick gate builds nothing, and the full gate did not run. | Boundary: true. The runs below stand for the build, audit, replay and repeated-name steps; the full gate runs on the push to `main`. |

## Second pass

The owner chose two further readers for the resolved head. Both read dae89528 with the dispositions above and confirmed
each fixed row and claims 1 to 3 again.

| Seat | Reader |
|---|---|
| Further | opencode-go/subq-savant-1.4-free, high |
| Further | vibe, zai-glm-5-3-flash-vibe-free, high, on a partial copy of the tree |

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 10 | opencode | Docstrings of `ZornOctonion` name declarations and files of the source that are not ported. | Fixed: `docs/upstream-ports.md` says so and names them. |
| 11 | opencode | `Plan-v3.md`, cited in two docstrings, is not here. | Fixed: the same paragraph names it as a document of the source. |
| 12 | opencode | `HasseInvariant` calls the theory of Hilbert symbols over local fields unavailable. | Boundary: the port holds it over ℝ and ℚ_p, not over a general local field. |
| 13 | opencode | `meyer` holds with real isotropy in place of indefiniteness. | Boundary: true by the proof, which uses `hind.isotropic` alone; the port keeps the source's statement. Not built. |
| 14 | vibe | `CayleyDickson.Tower` is declared nowhere. | Refuted: 106 modules open that namespace; the reader's copy lacked them. |
| 15 | vibe | `TauCeti.AlbertAlgebra.instIsCommJordan` may not be the instance's name. | Refuted: `#check` prints it. |
| 16 | vibe | The strong rank condition of every nontrivial commutative ring is unchecked in Lean. | Fixed: an example with `[CommRing R] [Nontrivial R]` compiles. |

The Advisor found that the notices of modification of eight files named import paths alone where comments had changed too. Fixed:
each notice follows a comparison with the source file, import lines aside.

## Hosted round

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 17 | Codex, on 0212fe3c | Ported proofs hold simp calls that are not the last tactic of their goal, which the guide asks to pin. | Fixed: a script marked each simp call that leaves a goal open, by compiling every call with a trace on that branch, and wrote the 58 marked calls in 8 files as the `simp only` call that `simp?` prints. The 363 calls that close their goal stay as in the source. |

The checks below ran again on the pinned files: root build exit 0 with 9,560 jobs, 0 declarations outside the three
axioms on the 38 modules, 38 replays PASS, and the quick gate.

## Checks on dae89528

- `lake build --wfail GororobaMath AxiomAudit`: exit 0, 9,560 jobs.
- `#audit_axioms` on the 38 modules: 0 declarations outside `propext`, `Classical.choice`, `Quot.sound`.
- `ci/replay_modules.lean`: 38 PASS.
- `lean/audit/RepeatedNames.lean`: the one accepted repetition alone.
- `sh ci/check.sh --quick` and `ci/check_us_spelling.py`: passed. `sh ci/check.sh` in full: not run.
