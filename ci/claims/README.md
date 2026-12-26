# Claims ledger

The ledger, `ledger.tsv` with `ledger_resolved.tsv`, places each stated mathematical claim of gororoba-open (its claim
registry and its theorem index) and gororoba-quantum (its evidence READMEs,
topic notes and findings ledger) by the clauses of `AGENTS.md` ("Statements
and proofs") and records whether gororoba-math holds a proof of it. The ledger
is the tracker of formal status: a claim that waits on a proof is a row with
status `owed`, and no GitHub issue is opened for it (owner, 2026-11-17).
`ci/check_claims_ledger.py`, run by `ci/check.sh` after
`ci/check_headline_results.py`, checks both files; the headline results of
`ci/headline-results.tsv` are a different registry, whose rows are proved in
both provers.

`cited_as_proved.py --claims PATH...` reports each claim of the gororoba-open
registry (`registry/claims.toml`, or `claims.tsv` with `claims_resolved.tsv`) whose text says that a proof assistant checked it (for example
"Kernel-checked" or "verified in Lean") while its ledger row is absent, holds
a status other than `proved` or holds no proof. A match is a lead about the
wording and covers a sentence that cites the check of another claim.
`--fail-on-hit` turns a nonempty report into exit status 1, a missing or
unparsed input gives 2, and no gate runs the script.
`test_cited_as_proved.py` holds its tests, and `test_expected_sources.py` tests
the claims-registry reader of `expected_sources.py`.

## Open and resolved rows

`ledger.tsv` holds the rows with work left (`partial`, `owed`), and
`ledger_resolved.tsv` the others (`proved`, `no-proof-owed`), since resolved
rows of every registry stand in a file of their own (owner, 2026-12-25). A row
moves when its status changes. `"$PYTHON" -I ci/check_claims_ledger.py --sort`
files every row by its status in source order; run it after an edit or a merge
of either file. It refuses a source that stands twice, which a merge leaves when
one branch edits a row that the other moves: keep the copy with the edit. The
gate refuses a row in the wrong file.

## Columns

Each file is tab-separated with the header line
`source statement quantifier placement clause status proof note`, one row per
claim, sorted by `source` in byte order, sources unique across both.

| Column | Value |
|---|---|
| source | `gororoba-open:C-NNN` (a claim of the claims registry there), `gororoba-open:doc:PATH.md:LINE` (line `LINE` of `docs/PATH.md`: a row of the theorem index or a sentence of a commentary), or `gororoba-quantum:docs/PATH:LINE#LABEL` (line `LINE` of that file, with the ledger's label of the claim; for the findings ledger the label is the row's identifier) |
| statement | the claim, at most 30 words; a registry statement is the registry's own text, and one longer than 30 words is cut to 30 with `...` appended |
| quantifier | `every-level`, `fixed-dimension N`, `ring-class`, `concrete-table`, `numeric` or `other` |
| placement | `lean`, `rocq`, `both` or `none` |
| clause | the placement clause that decides it (below), at most 12 words |
| status | `proved`, `partial`, `owed` or `no-proof-owed` |
| proof | semicolon-separated `PATH:NAME` of gororoba-math declarations, or `-` |
| note | what the proof leaves open, or `-`; a `partial` row always says what is open |

## Rules

- `proved` and `partial` rows name at least one proof; `owed` and
  `no-proof-owed` rows hold `-`.
- Placement `none` goes with `no-proof-owed` only, and `no-proof-owed` with
  placement `none` only.
- A proof entry names a theorem, lemma or instance of a tracked module under
  `lean/GororobaMath/`, or a theorem-like command of a Rocq source that a
  `_RocqProject` lists and whose proof ends in `Qed` or `Defined`. The check
  reads both through the lexers of `ci/check_headline_results.py`, so a name in
  a comment, a string or a `Module Type` resolves to nothing.
- `proved` means that the listed declarations together state the whole claim
  at its generality. Each row that reads `proved`, and each row an earlier
  pass had linked to a file without reading its theorems, was re-read against
  the statements of its declarations on 2026-11-17 (131 rows: 28 of the 92
  `proved` rows lost the status, 14 of the 39 file-linked rows gained it, and
  78 rows read `proved` afterwards; the hosted review then added C-001, which
  the every-level Lean theorem proves). A sentence of a claim that reports the
  agreement of code with the stated identity is a measurement and stays
  outside the reading. `partial` means that the proofs
  state an instance, a fixed level or a part of the claim, and the note says
  what is open. `owed` means that the placement
  clauses ask for a proof and gororoba-math holds none that the readings found.
- A new Lean proof entry follows "Proof hygiene" of `AGENTS.md`: pinned
  `simp only`, sized tables bound to their definitions, checked axioms.
- A reference of those readings that did not resolve against `origin/main` is
  repaired to the declaration it meant (nine rows; the first reading named
  `derivation_1..derivation_14` of `CdTowerG2Derivations.v`, whose declarations
  are `G2Derivations.leibniz_basis_N`), or, where it names only a definition
  (`tower_mul` in three rows, a `Definition` that packages a surface in one),
  the row keeps its other proofs and a note, and is `owed` when none remains
  (one row).
- A `no-proof-owed` row that a record of either repository cites as proved
  falsifies its row; no check reads those records, so the falsifier stays open
  for each such row until a record search closes it. Where the earlier
  readings gave a `neither` row a Rocq proof of its own (five rows of
  gororoba-open and two of gororoba-quantum), the row reads `partial` with that
  proof and a note, since a proof is on record.
- The 761 rows of the findings ledger
  `docs/evidence/a5-exceptional-fibers/ledger.tsv` are placed row by row
  (owner, 2026-11-17). A row whose findings status is refuted, superseded,
  stalled, rejected or open is not asserted by its source and reads
  `no-proof-owed`; a method or run record reads `no-proof-owed` as software
  or data; an asserted exact statement about `A_5` or its fiber cones (a
  Hilbert-function value, an ideal equality, a rank, a Cohen-Macaulay or
  reducedness property) is a Rocq certificate and reads `owed`, and a
  statement over every level or a class of fields is owed in Lean. Count placements directly from the findings rows with
  `awk -F '\t' '$1 ~ /ledger[.]tsv:.*#A5-/ {print $4, $6}' ci/claims/ledger.tsv ci/claims/ledger_resolved.tsv | sort | uniq -c`.
  The note of an
  owed row says what a proof certifies and carries the findings status, whose
  `proved` and `certified` name a computation; `survives` marks a statement
  the source has not proved.

## Placement clauses

| Clause | Placement | Source in `AGENTS.md` |
|---|---|---|
| Statement over every level or ring class: Lean on Mathlib | lean | Statement: a class of rings or every level `k` |
| Fixed algebra instancing a Lean theorem: stays beside it | lean | Statement: one fixed algebra that instances a Lean theorem |
| Statement of real or complex analysis: Lean on Mathlib | lean | Statement: a statement of real or complex analysis; the ledger also files here a manifold or bundle statement, whose nearest definitions Mathlib holds |
| Fixed finite structure decided by evaluation: Rocq | rocq | Statement: one fixed algebra or coefficient type, a decision by evaluation |
| Certificate evaluated by vm_compute or extracted code: Rocq | rocq | Evidence: a certificate, a compiled definition, floating-point behavior |
| Finite group or combinatorial structure: its library prover | lean or rocq | Statement: a finite group or combinatorial structure goes to the prover whose library holds it (MathComp in Rocq, Mathlib in Lean) |
| Both axes: general Lean theorem and Rocq certificate | both | Both axes: the Lean theorem and the Rocq instance bridge |
| Result already in a proof tree stays where it is | the proof's prover | "A result already in either tree stays where it is" and pinned bytes |
| Outside the clauses: physics, software, data or measurement | none | no clause applies; a physics, software, data or measurement claim |
| Outside the clauses: analogy or interpretation, no mathematical statement | none | no clause applies; the claim is an analogy or an interpretation |
| Outside the clauses: the source does not assert the claim | none | no clause applies; the source marks the claim refuted, superseded, rejected, stalled or open |

A claim that its source marks refuted, superseded, closed, rejected, stalled
or open takes the clause `Outside the clauses: the source does not assert
the claim` whenever it reads `no-proof-owed`, before the other two
`Outside the clauses` rows are considered (213 rows). The placements of the pin move to gororoba-quantum 9f13e44c4 have a [review record](../../docs/archive/reviews/claims-findings-pin-9f13e44c4/README.md), those of the move to 221bb8c4f [another](../../docs/archive/reviews/claims-findings-pin-221bb8c4f/README.md), those of the move to 01edfcf7a [a third](../../docs/archive/reviews/claims-findings-pin-01edfcf7a/README.md), and those of the move to d53719899 [a fourth](../../docs/archive/reviews/claims-findings-pin-d53719899/README.md). The move to 6236ed9e8 changes no placement; its [record](../../docs/archive/reviews/claims-findings-pin-6236ed9e8/README.md) says why. The move to 456715505 places A5-763 to A5-770 and rereads the older rows it changes ([record](../../docs/archive/reviews/claims-findings-pin-456715505/README.md)). The move to 84155ade4 changes no placement ([record](../../docs/archive/reviews/claims-findings-pin-84155ade4/README.md)). The move to 462401067 changes no placement ([record](../../docs/archive/reviews/claims-findings-pin-462401067/README.md)). The move to 7212ebfb5 places A5-771 to A5-793 ([record](../../docs/archive/reviews/claims-findings-pin-7212ebfb5/README.md)).

`Result already in a proof tree stays where it is` also covers the rows whose
statement class puts them in the other prover: an every-level law that
gororoba-math proves in Rocq keeps the Rocq proof as its home, and the note
says that a Lean statement would be a bridge; a finite-level claim whose
general law Lean already proves keeps the Lean proof the same way (A5-622,
A5-658). Examples of placement `both` include A5-593 of the findings ledger, whose
Schur-Pfaffian identity is a Lean theorem over every commutative ring and whose matrices
and closed-form Pfaffian are a certificate, A5-623,
whose modular nullities are Rocq certificates and whose bound over a class
of fields is a Lean statement, and A5-680, A5-690, A5-692 and A5-695, each a
finite certificate beside a statement over a real family (A5-692 partial
through Lemma 9.5), A5-720, whose conjugation and Gram trace are Lean theorems and whose fixed-level identities are certificates, A5-726, a law for every real t of the scalar mutations beside the sign tables of retained circuits, A5-730, a law over every real t beside pair counts, A5-741, real arc limits beside slice and rank checks, and A5-746 and A5-748, rotation and survival laws over every real t and theta beside certificates at rational t (A5-729 moved to lean when A5-735 made its ranks instances of an every-level law); the clause names the two artifacts a claim owes when its general
theorem and its certificate both apply.

## Proof files that the registry does not link

`unlinked-proof-files.tsv` (columns `source`, `proof_file`) lists the 101
sources of the form `gororoba-open:doc:THEOREMS.md:LINE`. Each is a Rocq proof
file of gororoba-math that the theorem index of gororoba-open lists with no
registry claim: no claim states what the file proves, so the ledger holds no
statement of it. Their ledger rows read `partial` with up to two theorems of the
file (or `owed` where the file holds definitions and no theorem), quantifier
`other` and the clause `Result already in a proof tree stays where it is`; the
placement follows the file.

The link belongs to the repositories that own the claims: gororoba-open adds,
for each listed file, a registry claim that states what the file proves (its
placement is then reassessed here), and gororoba-quantum does the same for any
file its ledgers cite. The check requires each listed source to be a ledger
row and each file to be a project-listed Rocq source, so the list cannot drift
from the ledger.

## Expected claims

`expected-sources.tsv` (columns `source`, `commit`, `sha256`) lists the claims
the ledger must hold: each source, the commit of its repository at which it
was read, and the sha256 of the source text there (the registry statement,
or the named line). `ci/check_claims_ledger.py` requires the sources of the
ledger to equal the listed ones, so a deleted row, a deleted cohort and a row
that the list lacks each fail the admission gate.

`ci/claims/expected_sources.py` compares the list with the two repositories.
It runs on demand, with `GOROROBA_OPEN` and `GOROROBA_QUANTUM` naming their
checkouts, and reads each file with `git show COMMIT:PATH`: every source
resolves at its commit with the listed digest; a line locator names a
nonempty line that is no first-level heading; a findings-ledger label is the
identifier of its line, and every row of the findings ledger at its commit is
listed; a registry statement equals the ledger statement; and a claim the
registry marks Refuted, Superseded or Closed does not read `proved`. It
calibrates on a known-bad copy for each of these first. `--write` writes the
list again from the ledger sources, which is how a new row or a moved commit
enters it.

The registry of gororoba-open holds 1607 claims at the listed commit and the
ledger holds 510 that concern the Cayley-Dickson algebras (506 of those 1607
and C-1795, C-1796, C-1800 and C-1805, which later revisions add), chosen by the
reading of the registry. It also holds 61 claims that name a Rocq proof file, physics and software claims among them,
placed with four of the 510 in a [review record](../../docs/archive/reviews/claims-machine-checked-placements/README.md);
571 registry claims have a row in all. The list fixes that choice and does not derive it.
For the findings ledger of gororoba-quantum the list is the whole file.

## Provenance and limits

- The rows come from a reading of the gororoba-open registry (gororoba-open
  `fab09ab0`) and of the evidence documents of gororoba-quantum
  (`78c780bc6`), classified against `AGENTS.md`; the topic notes
  `cd-star-lattice-tower.md` and `c5-zero-divisor-code-falsification.md` of
  the second pass were read at gororoba-quantum `b7c2b373c`, and the findings
  ledger, whose rows A5-572 to A5-695 the earlier commits lack, at
  gororoba-quantum `36fa79c79` (the merge of pull request 1057).
  `expected-sources.tsv` holds the full commit of each source.
- The check proves that each proof entry names a declaration. It does not prove
  that the declaration states the claim; that is the reading recorded under
  "Rules", and a row moves to `proved` only after such a reading.
- The Gram numerator and fifth moment in `docs/evidence/cd-gram-wick-transfer/README.md`
  use both axes. The limit argument belongs in Lean. The finite recurrence
  checks and their bridge belong in Rocq. The source reports exact calculations.
  The fourth limit, support cap and spectral exclusion have separate Lean rows.
- The gororoba-quantum pass is partial. Read for rows: the findings ledger
  `docs/evidence/a5-exceptional-fibers/ledger.tsv` (every row), the Gram results above, the theorem
  table of `docs/evidence/cd-tower-domain/README.md`, the Jordan paragraph of
  `docs/evidence/cd-derivations-jordan/README.md` (one row, read at `c6ad55197`), and the topic notes
  `cd-star-lattice-tower.md`, `c5-zero-divisor-code-falsification.md` and
  `surreal-number-core-and-valuation-law.md` (statements D1 and D3 to D6, read at `ab6ca6806`; D2 corrects two
  formulas of a source outside the repositories and has no row; [record](../../docs/archive/reviews/claims-valuation-note/record.md)). Not
  read for rows: the `a5-*` evidence directories and topic notes (their
  claims are the findings-ledger rows), `rank_locus_*`,
  `dimension32_skew_schur`, `stiefel-pfaffian-higher`,
  `hypercomplex-operators`, `sedenion-automorphisms` beyond the rows already
  present, `docs/notes/topics/box-kites/`, `finite-field-qlsa-alternatives.md`
  and `cd-annihilator-varieties-prior-art.md` (a literature survey). A row is
  added when one of these sources states a claim; none is added by sampling.

## Registry revisions

The operator and idempotent corrections share one registry revision.
`TOWER_CLAIMS` selects C-203, C-221, C-224, C-337, C-416 and C-1800
at `TOWER_COMMIT`, and `NULL_CONE_CLAIMS` selects C-1805 at
`NULL_CONE_COMMIT`, the merge that registers it. `SUPERSESSION_CLAIMS`
selects C-168, C-1342, C-1795 and C-1796 at `SUPERSESSION_COMMIT`, the merge
of gororoba-open that marks the first two Superseded and registers the other two;
the statements of C-168 and C-1342 keep their digests there, and the
status is what the later commit changes. Other registry entries
and document lines retain `OPEN_COMMIT`. The source check changes the
commit alone on a copy of C-337, moves C-576 in the opposite direction
on a second copy, moves C-1805 to `OPEN_COMMIT` on a third and C-1342 to
`OPEN_COMMIT`, where the registry still asserts it, on a fourth. Each
change requires rejection even with the correct statement digests.

C-337 uses the three commutators that span the real octonion derivations.
C-1800 preserves the original operator and its 21 independent failures
of Leibniz. C-203 and C-224 retain separate numerical survey clauses.
C-221 specializes the ordered theorem to the real survey dimensions.
C-416 quantifies over the standard doubling sign at every level.
The split complex idempotent explains why that sign matters.
C-1342 and C-168 read `no-proof-owed` because their source no longer
asserts them. C-1796 reads `proved`: one Lean theorem states the zero
coordinates at every level, `CayleyDickson.card_indexPairs_128_zero_or_64`
states its count of 253 excluded index pairs at 128D, and
`CayleyDickson.card_indexPairs_128` the total of 8,128. C-1795, the 128D pair count that succeeds
C-168, reads `proved` as a Rocq certificate
(`rocq/quantum/CdTowerPairCount128.v`); its series C-156, which no
superseded row points at, has no row. The source check also marks a
Superseded claim `proved` on a copy of the ledger and requires rejection.
