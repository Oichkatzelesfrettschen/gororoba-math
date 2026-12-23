# Port of the Lean_VOA lattice layer: review record

Change: `lattices: port the Leech lattice and theta series of Lean_VOA`, tier T3. Readers on 301b054b, one brief with eight claims: agy (gemini-4-neon-low) and opencode Savant (subq-savant-1.4-free, high effort).

| Finding | Reader | Disposition |
|---|---|---|
| `docs/literature-crosswalk.md`: modularity stated for every even unimodular lattice; the theorem also assumes positive definite | both | Fixed in 073f599f |
| `docs/upstream-ports.md`: the MacWilliams row omits that the modulus is nonzero (`NeZero q`) | Savant | Fixed in 073f599f |
| `docs/upstream-ports.md`: the scalar field of `parallelepiped` enters a proof, not a statement | agy | Fixed in 073f599f: two statement changes are named |
| The unimodularity "holds" for the first model alone; it is proved for the first alone | Savant | Fixed in 073f599f |
| `ModularForms/LevelOne.lean`: the notice names line breaks, and the code has none | agy | Fixed in 073f599f: the notice names the split docstring table row |
| Two unscoped notations reach every importer | both | Fixed in 073f599f, after the readers' head and checked by the build with warnings as errors and the full gate: Mathlib has a global `⊞` for biproducts, so both notations are scoped to `IntegralLattice` |
| The allow-list entry for `UnitAddTorus.periodisation` also passes the bare word in prose | agy | Boundary: the bare word is the name of a ported declaration, and the checker matches whole words |
| `ci/us_spelling_allow.txt` holds one path entry | Savant | Refuted: the entry predates this change |
| `repCount` is 0 on an infinite set of vectors | both | Boundary: the definition is that of the source; the counts here are for a positive definite lattice, where the set is finite |
| `UnitAddTorus.mFourier_eval_zero` is a simp lemma on a Mathlib constant | Savant | Boundary: the lemma is that of the source, and the full build of the library passes with it |

The Advisor read the resolved head and found no defect in the Lean sources. Its findings:

| Finding | Disposition |
|---|---|
| The ports document names neither the copyright holders nor the license of this source | Fixed in the commit that adds this record |
| The copyright headers were not compared with the source | Checked: the header block of each of the 26 files occurs verbatim in its port |
| The pull-request text lists a statement change that is none and omits the scoped notations | Fixed in the pull-request text |
| `ci/check_external_kernels.sh` is not part of the full gate | Boundary: it checks the rows of `ci/headline-results.tsv`, and this change adds none; not run |
