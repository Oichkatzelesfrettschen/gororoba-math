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

The Advisor read the code differences, the gate output, the readers' reports and the documentation of 5b3a762e, and did not open the
Lean files. Its findings:

| Finding | Disposition |
|---|---|
| The ports document names neither the copyright holders nor the license of this source | Fixed in be42a94e |
| The copyright headers were not compared with the source | Checked: the header block of each of the 26 files occurs verbatim in its port |
| The pull-request text lists a statement change that is none and omits the scoped notations | Fixed in the pull-request text |
| `ci/check_external_kernels.sh` is not part of the full gate | Boundary: it checks the rows of `ci/headline-results.tsv`, and this change adds none; not run |

A third reader, opencode DeepSeek v4.1 flash (high effort, chosen by the owner), compared the definitions with the standard ones
on be42a94e. It found none that means something other than its name. The theorems `lattice_rank`,
`lattice_isPosDef`, `lattice_isEven`, `lattice_isUnimodular` and `lattice_no_roots` of `Leech/Defs` give a positive definite even
unimodular lattice of rank 24 without roots. That it is the standard coordinate model of the Leech lattice, divided by the square
root of 8, is this reader's comparison by hand and no theorem of the port.

| Finding | Disposition |
|---|---|
| The ports document says "binary Golay code"; the enumerator is that of the extended code of length 24 | Fixed in 1bbb4ce5 |
| The ports document says that the source calls `normSq` the norm, which reads as a renamed declaration | Fixed in 1bbb4ce5: the docstrings call its value the norm |
| Docstrings also cite `HANDOFF.md`, which is not ported | Fixed in 1bbb4ce5 |
| A degenerate form is an `IntegralLattice`, and the documentation does not say so | Fixed in 1bbb4ce5 |
| The notices of `ForMathlib/PoissonShift` and `ForMathlib/QuotientCoset` omit their `omit` lines | Refuted: both lines are in the source |
| `Code.rank` is a dimension for prime `q` alone, and `minDist` of the zero code is 0 | Boundary: the definitions are those of the source, and the dimension theorems assume a prime |

The Advisor read last, on 1bbb4ce5, from the same kinds of material:

| Finding | Disposition |
|---|---|
| `AGENTS.md` asks for `simp only` where a `simp` leaves its goal open; the port kept the calls of the source | Fixed in 5d86b04a: a run that elaborates each of the calls found 14 in five files, and each is pinned; the full gate runs again |
| The preamble of the ports document denies the changes that this section names | Fixed in 5d86b04a |
| This record overstated what the Advisor read, and rested the identity of the lattice on a comparison by hand | Fixed in 5d86b04a |

The hosted Codex round read 5d86b04a.

| Finding | Disposition |
|---|---|
| `decide +kernel` in `Leech/Defs`, `Leech/RepCount` and `Leech/RepCountHigher` states neither the size nor the measured cost that `AGENTS.md` asks for | Fixed in the commit that adds this row: the 11 evaluations are gone, eight replaced by `bernoulli_four` and `bernoulli_six` of Mathlib and three by symbolic proofs |
