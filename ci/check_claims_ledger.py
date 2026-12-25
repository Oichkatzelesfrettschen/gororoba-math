"""Claims ledger check: the two ledger files of ci/claims against the library and the Rocq trees.

Usage:

    "$PYTHON" -I ci/check_claims_ledger.py [--sort]

The ledger (ci/claims/README.md) holds one row per stated mathematical claim of
gororoba-open and gororoba-quantum, with its placement and its formal status.
ci/claims/ledger.tsv holds the rows with work left (partial, owed) and
ci/claims/ledger_resolved.tsv the others (proved, no-proof-owed). --sort files
every row by its status and writes both files in source order; it refuses a
missing header, a wrong cell count, an unknown status and a repeated source, and leaves the other
rules to the check. Without it this script checks, from the repository root it sits under:

1. The header line of both files, the eight columns of every row, and that each
   row sits in the file of its status, in ascending source order there. The
   other rules read the rows of both files as one list.
2. The sources: each has one of the three locator forms of the README
   (gororoba-open:C-NNN, gororoba-open:doc:PATH.md:LINE,
   gororoba-quantum:docs/PATH:LINE#LABEL), and the sources are unique and in
   ascending byte order.
3. The enumerations: the quantifier (every-level, fixed-dimension N, ring-class,
   concrete-table, numeric, other), the placement (lean, rocq, both, none), the
   clause (one of CLAUSES, each with the placements it decides) and the status
   (proved, partial, owed, no-proof-owed).
4. The status rules: proved and partial rows name a proof, owed and
   no-proof-owed rows hold "-", and the placement none holds with the status
   no-proof-owed only.
5. The statement (at most 30 words; one that ends in "..." is a cut statement
   and holds exactly 30) and the note ("-" when empty; a partial row says what
   its proof leaves open, so its note is not "-").
6. Each proof entry PATH:NAME names a declaration: a theorem, lemma or instance
   of a tracked module under lean/GororobaMath/, or a proved theorem-like command
   of a source that a _RocqProject lists. The lexers and the resolvers are those
   of ci/check_headline_results.py.
7. ci/claims/unlinked-proof-files.tsv: its sources are ledger rows, in ascending
   order, and each file is a project-listed Rocq source.
8. ci/claims/expected-sources.tsv, the list of the claims the ledger must hold
   (source, the commit of its repository at which it was read, the sha256 of the
   source text there): its sources are unique, in ascending order and of the
   locator forms, its commits and digests are well formed, and its sources are
   exactly the sources of the ledger, so a deleted row, a deleted cohort and an
   unlisted row each fail. ci/claims/expected_sources.py, on demand, compares
   the list with the two repositories.

Calibration. Before the verdict on the repository counts, the script runs the
same checks on known-bad copies of the inputs, one per rule (the mutants
function lists them), and requires each to fail; it runs them on known-good
copies (the controls function) and requires each to add no failure to those of
the repository inputs.

Exit status: 0 every check passed; 1 a check failed (each failure printed);
2 the calibration failed, a tool failed or an input is unreadable.
"""

from __future__ import annotations

import importlib.util
import re
import subprocess
import sys
from dataclasses import dataclass, replace
from functools import cache
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parent.parent
HEADER = ["source", "statement", "quantifier", "placement", "clause", "status", "proof", "note"]
LIST_HEADER = ["source", "proof_file"]
EXPECTED_HEADER = ["source", "commit", "sha256"]
OPEN_LEDGER = "ci/claims/ledger.tsv"
RESOLVED_LEDGER = "ci/claims/ledger_resolved.tsv"
RESOLVED_STATUSES = ("proved", "no-proof-owed")
QUANTIFIERS = ("every-level", "ring-class", "concrete-table", "numeric", "other")
PLACEMENTS = ("lean", "rocq", "both", "none")
STATUSES = ("proved", "partial", "owed", "no-proof-owed")
MAX_STATEMENT_WORDS = 30
MAX_CLAUSE_WORDS = 12
SOURCE = re.compile(
    r"^gororoba-open:C-[0-9]+$"
    r"|^gororoba-open:doc:[A-Za-z0-9_./-]+\.md:[1-9][0-9]*$"
    r"|^gororoba-quantum:docs/[A-Za-z0-9_./-]+\.(?:md|tsv):[1-9][0-9]*#\S(?:.*\S)?$"
)
COMMIT = re.compile(r"^[0-9a-f]{40}$")
DIGEST = re.compile(r"^[0-9a-f]{64}$")
CUT = "..."
FIXED_DIMENSION = re.compile(r"^fixed-dimension [0-9]+$")
ROCQ_SOURCE = re.compile(r"^rocq/(?:open|quantum|delegation)/[A-Za-z0-9_/]+\.v$")
LEAN_PROOF_KINDS = ("theorem", "instance")
OUTSIDE = "Outside the clauses: physics, software, data or measurement"
# Clause text to the placements it decides (AGENTS.md, "Statements and proofs"; ci/claims/README.md).
CLAUSES: dict[str, tuple[str, ...]] = {
    "Statement over every level or ring class: Lean on Mathlib": ("lean",),
    "Fixed algebra instancing a Lean theorem: stays beside it": ("lean",),
    "Statement of real or complex analysis: Lean on Mathlib": ("lean",),
    "Fixed finite structure decided by evaluation: Rocq": ("rocq",),
    "Certificate evaluated by vm_compute or extracted code: Rocq": ("rocq",),
    "Finite group or combinatorial structure: its library prover": ("lean", "rocq"),
    "Both axes: general Lean theorem and Rocq certificate": ("both",),
    "Result already in a proof tree stays where it is": ("lean", "rocq", "both"),
    OUTSIDE: ("none",),
    "Outside the clauses: analogy or interpretation, no mathematical statement": ("none",),
    "Outside the clauses: the source does not assert the claim": ("none",),
}
LEAN_EXTRA = 'def calibrationString : String := "/- \\" -/ -- \\\\"\n-- /- a line comment that opens a block\n'
ROCQ_EXTRA = (
    "(* Module Bogus. Theorem fake : True. Proof. Qed. *)\n"
    'Definition calibration_string := "say ""(*"" and ""*)"" ".\n'
    "Module Type CalibrationT.\n  Parameter calibration_p : nat.\nEnd CalibrationT.\n"
)


@cache
def load_headline() -> ModuleType:
    """The module ci/check_headline_results.py, imported from its path (the -I flag leaves ci/ off sys.path)."""
    path = ROOT / "ci" / "check_headline_results.py"
    spec = importlib.util.spec_from_file_location("check_headline_results", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules["check_headline_results"] = module
    spec.loader.exec_module(module)
    return module


@dataclass
class Inputs:
    tables: dict[str, list[list[str]]]
    rows: list[list[str]]
    unlinked: list[list[str]]
    expected: list[list[str]]
    lean: dict[str, str]
    rocq: dict[str, str]
    projects: dict[str, set[str]]


def split_table(text: str) -> list[list[str]]:
    """The tab-separated lines of a table, empty lines dropped."""
    return [line.split("\t") for line in text.splitlines() if line]


def ledger_file(row: list[str]) -> str:
    """The file that holds a row of this status."""
    return RESOLVED_LEDGER if row[5] in RESOLVED_STATUSES else OPEN_LEDGER


def read_tables() -> dict[str, list[list[str]]]:
    return {name: split_table((ROOT / name).read_text(encoding="utf-8")) for name in (OPEN_LEDGER, RESOLVED_LEDGER)}


def joined(tables: dict[str, list[list[str]]]) -> list[list[str]]:
    """The header and the rows of both files, in source order."""
    return [HEADER, *sorted((row for table in tables.values() for row in table[1:]), key=lambda row: row[0])]


def check_tables(tables: dict[str, list[list[str]]]) -> list[str]:
    failures: list[str] = []
    for name, table in tables.items():
        if not table or table[0] != HEADER:
            failures.append(f"{name}: the header is not " + "\t".join(HEADER))
            continue
        for number, row in enumerate(table[1:], start=2):
            if len(row) != len(HEADER):
                failures.append(f"{name}:{number}: {len(row)} columns, not {len(HEADER)}")
            elif ledger_file(row) != name:
                failures.append(f"{name}:{number}: {row[0]} reads {row[5]} and belongs in {ledger_file(row)} (--sort)")
        for number, (before, after) in enumerate(zip(table[1:], table[2:], strict=False), start=3):
            if before[0] >= after[0]:
                failures.append(f"{name}:{number}: the source {after[0]} does not sort after {before[0]}")
    return failures


def sort_tables() -> int:
    tables = read_tables()
    for name, table in tables.items():
        for number, row in enumerate(table, start=1):
            if len(row) != len(HEADER) or (number == 1) != (row == HEADER) or (number > 1 and row[5] not in STATUSES):
                print(f"{name}:{number}: not a header or a row with a known status; no file written", file=sys.stderr)
                return 1
        if not table:
            print(f"{name}: empty; no file written", file=sys.stderr)
            return 1
    rows = joined(tables)
    for before, after in zip(rows[1:], rows[2:], strict=False):
        if before[0] == after[0]:
            print(f"claims ledger: the source {after[0]} stands twice; no file written", file=sys.stderr)
            return 1
    held = {name: [row for row in rows[1:] if ledger_file(row) == name] for name in tables}
    staged = {name: ROOT / (name + ".staged") for name in tables}
    # Both files are written before either is replaced, since a moved row would otherwise be in neither.
    try:
        for name, path in staged.items():
            path.write_text("".join("\t".join(row) + "\n" for row in [HEADER, *held[name]]), encoding="utf-8")
    except OSError:
        for path in staged.values():
            if path.is_file():
                path.unlink()
        raise
    for name, path in staged.items():
        path.replace(ROOT / name)
        print(f"check_claims_ledger: {name} holds {len(held[name])} rows")
    return 0


def split_proof(entry: str) -> tuple[str, str]:
    """PATH and NAME of a proof entry; a path holds no colon."""
    path, _, name = entry.partition(":")
    return path, name


def proof_entries(row: list[str]) -> list[str]:
    return [] if row[6] == "-" else row[6].split(";")


def check_proof_entry(where: str, entry: str, inputs: Inputs, declared: dict, proved: dict) -> list[str]:
    path, name = split_proof(entry)
    if not name:
        return [f"{where}: proof entry {entry!r} is not PATH:NAME"]
    if path.endswith(".lean"):
        if path not in declared:
            return [f"{where}: {path} is not a tracked module under lean/GororobaMath/"]
        if declared[path].get(name) not in LEAN_PROOF_KINDS:
            return [f"{where}: {path} declares no public theorem or instance {name}"]
        return []
    if not ROCQ_SOURCE.match(path):
        return [f"{where}: proof path {path!r} is no Lean module and no Rocq source of the three trees"]
    tree = "/".join(path.split("/")[:2])
    if path[len(tree) + 1 :] not in inputs.projects.get(tree, set()):
        return [f"{where}: {path} is not listed in {tree}/_RocqProject"]
    if name not in proved.get(path, set()):
        return [f"{where}: {path} holds no theorem {name} that ends in Qed or Defined"]
    return []


def check_row(where: str, row: list[str], inputs: Inputs, declared: dict, proved: dict) -> list[str]:
    if len(row) != len(HEADER):
        return [f"{where}: {len(row)} columns, not {len(HEADER)}"]
    source, statement, quantifier, placement, clause, status, proof, note = row
    failures: list[str] = []
    if not SOURCE.match(source):
        failures.append(f"{where}: source {source!r} has none of the three locator forms")
    words = len(statement.split())
    if words == 0 or words > MAX_STATEMENT_WORDS:
        failures.append(f"{where}: the statement holds {words} words, not 1 to {MAX_STATEMENT_WORDS}")
    elif statement.endswith(CUT) and words != MAX_STATEMENT_WORDS:
        failures.append(f"{where}: a statement cut with {CUT} holds {MAX_STATEMENT_WORDS} words, not {words}")
    if quantifier not in QUANTIFIERS and not FIXED_DIMENSION.match(quantifier):
        failures.append(f"{where}: quantifier {quantifier!r} is not in the enumeration")
    if placement not in PLACEMENTS:
        failures.append(f"{where}: placement {placement!r} is not lean, rocq, both or none")
    if clause not in CLAUSES:
        failures.append(f"{where}: clause {clause!r} is not a placement clause of ci/claims/README.md")
    elif len(clause.split()) > MAX_CLAUSE_WORDS or placement not in CLAUSES[clause]:
        failures.append(f"{where}: clause {clause!r} does not decide the placement {placement}")
    if status not in STATUSES:
        failures.append(f"{where}: status {status!r} is not in the enumeration")
    if not note:
        failures.append(f"{where}: the note is empty (write - for none)")
    if status == "partial" and note == "-":
        failures.append(f"{where}: a partial row says in its note what the proof leaves open")
    holds_proof = proof != "-"
    if status in ("proved", "partial") and not holds_proof:
        failures.append(f"{where}: status {status} needs a proof")
    if status in ("owed", "no-proof-owed") and holds_proof:
        failures.append(f"{where}: status {status} holds - in the proof column")
    if (placement == "none") != (status == "no-proof-owed"):
        failures.append(f"{where}: placement none and status no-proof-owed go together, not {placement}, {status}")
    for entry in proof_entries(row):
        failures.extend(check_proof_entry(where, entry, inputs, declared, proved))
    return failures


def check_unlinked(inputs: Inputs, sources: set[str]) -> list[str]:
    where = "ci/claims/unlinked-proof-files.tsv"
    if not inputs.unlinked or inputs.unlinked[0] != LIST_HEADER:
        return [f"{where}: the header is not " + "\t".join(LIST_HEADER)]
    failures: list[str] = []
    listed = [row[0] for row in inputs.unlinked[1:]]
    for number, row in enumerate(inputs.unlinked[1:], start=2):
        if len(row) != len(LIST_HEADER):
            failures.append(f"{where}:{number}: {len(row)} columns, not {len(LIST_HEADER)}")
            continue
        source, proof_file = row
        if source not in sources:
            failures.append(f"{where}:{number}: {source} is not a row of the ledger")
        tree = "/".join(proof_file.split("/")[:2])
        if not ROCQ_SOURCE.match(proof_file) or proof_file[len(tree) + 1 :] not in inputs.projects.get(tree, set()):
            failures.append(f"{where}:{number}: {proof_file} is not a project-listed Rocq source")
    for number, (before, after) in enumerate(zip(listed, listed[1:], strict=False), start=3):
        if before >= after:
            failures.append(f"{where}:{number}: the source {after} does not sort after {before}")
    return failures


def check_expected(inputs: Inputs, sources: list[str]) -> list[str]:
    where = "ci/claims/expected-sources.tsv"
    if not inputs.expected or inputs.expected[0] != EXPECTED_HEADER:
        return [f"{where}: the header is not " + "\t".join(EXPECTED_HEADER)]
    failures: list[str] = []
    listed: list[str] = []
    for number, row in enumerate(inputs.expected[1:], start=2):
        if len(row) != len(EXPECTED_HEADER):
            failures.append(f"{where}:{number}: {len(row)} columns, not {len(EXPECTED_HEADER)}")
            continue
        source, commit, digest = row
        listed.append(source)
        if not SOURCE.match(source):
            failures.append(f"{where}:{number}: source {source!r} has none of the three locator forms")
        if not COMMIT.match(commit):
            failures.append(f"{where}:{number}: {commit!r} is not a 40-digit commit")
        if not DIGEST.match(digest):
            failures.append(f"{where}:{number}: {digest!r} is not a sha256")
    for number, (before, after) in enumerate(zip(listed, listed[1:], strict=False), start=3):
        if before >= after:
            failures.append(f"{where}:{number}: the source {after} does not sort after {before}")
    held = set(sources)
    wanted = set(listed)
    missing = sorted(wanted - held)
    extra = sorted(held - wanted)
    if missing:
        failures.append(f"claims ledger: {len(missing)} expected claims have no row, the first {missing[0]}")
    if extra:
        failures.append(f"{where}: {len(extra)} ledger rows are not listed, the first {extra[0]}")
    return failures


def check(inputs: Inputs) -> list[str]:
    if not inputs.rows or inputs.rows[0] != HEADER:
        return ["claims ledger: the header is not " + "\t".join(HEADER)]
    declared = {path: load_headline().lean_declarations(text) for path, text in inputs.lean.items()}
    proved = {path: load_headline().rocq_theorems(text) for path, text in inputs.rocq.items()}
    failures = check_tables(inputs.tables)
    for row in inputs.rows[1:]:
        failures.extend(check_row(f"claims ledger, {row[0]}", row, inputs, declared, proved))
    sources = [row[0] for row in inputs.rows[1:]]
    for before, after in zip(sources, sources[1:], strict=False):
        if before == after:
            failures.append(f"claims ledger: the source {after} repeats")
        elif before > after:
            failures.append(f"claims ledger: the source {after} sorts before {before}")
    failures.extend(check_unlinked(inputs, set(sources)))
    failures.extend(check_expected(inputs, sources))
    return failures


def read_inputs() -> Inputs:
    base = load_headline().read_inputs()
    tables = read_tables()
    unlinked = split_table((ROOT / "ci/claims/unlinked-proof-files.tsv").read_text(encoding="utf-8"))
    expected = split_table((ROOT / "ci/claims/expected-sources.tsv").read_text(encoding="utf-8"))
    return Inputs(tables, joined(tables), unlinked, expected, base.lean, base.rocq, base.projects)


def first_proof(good: Inputs, suffix: str) -> tuple[int, str, str]:
    """Row index, path and name of the first ledger proof entry in a file that ends with suffix."""
    for index, row in enumerate(good.rows[1:], start=1):
        for entry in proof_entries(row):
            path, name = split_proof(entry)
            if path.endswith(suffix):
                return index, path, name
    raise LookupError(f"calibration needs a ledger proof entry in a {suffix} file")


def find_source(good: Inputs, prefix: str) -> int:
    for index, row in enumerate(good.rows[1:], start=1):
        if row[0].startswith(prefix):
            return index
    raise LookupError(f"calibration needs a ledger source that starts with {prefix}")


def find_row(good: Inputs, status: str, placement: str | None = None) -> int:
    for index, row in enumerate(good.rows[1:], start=1):
        if row[5] == status and (placement is None or row[3] == placement):
            return index
    raise LookupError(f"calibration needs a {status} row")


def mutants(good: Inputs) -> dict[str, Inputs]:
    """Known-bad copies of the inputs, each with one defect the checks must report."""
    cases: dict[str, Inputs] = {}

    def with_rows(rows: list[list[str]]) -> Inputs:
        return replace(good, rows=rows)

    def edit(index: int, column: int, value: str) -> Inputs:
        rows = [list(row) for row in good.rows]
        rows[index][column] = value
        return with_rows(rows)

    lean_row, lean_path, lean_name = first_proof(good, ".lean")
    rocq_row, rocq_path, rocq_name = first_proof(good, ".v")
    proved = find_row(good, "proved")
    owed = find_row(good, "owed")
    none = find_row(good, "no-proof-owed")
    lean_placed = find_row(good, "partial", "lean")
    proof = good.rows[proved][6]
    opened, resolved = good.tables[OPEN_LEDGER], good.tables[RESOLVED_LEDGER]

    def with_tables(opened: list[list[str]], resolved: list[list[str]]) -> Inputs:
        return replace(good, tables={OPEN_LEDGER: opened, RESOLVED_LEDGER: resolved})

    # The moved row stands in source order, so the status rule alone can refuse it.
    cases["a resolved row in the open file"] = with_tables(joined({"": [HEADER, *opened[1:], resolved[1]]}), resolved)
    cases["an open row in the resolved file"] = with_tables(opened, joined({"": [HEADER, *resolved[1:], opened[1]]}))
    cases["a ledger file out of order"] = with_tables([opened[0], opened[2], opened[1], *opened[3:]], resolved)
    cases["a resolved file without its header"] = with_tables(opened, resolved[1:])
    cases["a wrong header"] = with_rows([[*good.rows[0][:-1], "notes"], *good.rows[1:]])
    cases["a row of seven columns"] = with_rows([*good.rows, good.rows[1][:-1]])
    swapped = [list(row) for row in good.rows]
    swapped[1], swapped[2] = swapped[2], swapped[1]
    cases["sources out of order"] = with_rows(swapped)
    cases["a repeated source"] = with_rows([*good.rows[:2], list(good.rows[1]), *good.rows[2:]])
    cases["a source of no repository"] = edit(1, 0, "gororoba-other:" + good.rows[1][0].split(":", 1)[1])
    claim = find_source(good, "gororoba-open:C-")
    document = find_source(good, "gororoba-open:doc:")
    quantum = find_source(good, "gororoba-quantum:")
    cases["a registry source that is no claim identifier"] = edit(claim, 0, "gororoba-open:claim-one")
    cases["a document source without its line"] = edit(document, 0, good.rows[document][0].rsplit(":", 1)[0])
    cases["a quantum source without its label"] = edit(quantum, 0, good.rows[quantum][0].split("#", 1)[0])
    cases["a quantum source outside docs/"] = edit(
        quantum, 0, good.rows[quantum][0].replace("gororoba-quantum:docs/", "gororoba-quantum:scripts/", 1)
    )
    cases["a deleted ledger row"] = with_rows([*good.rows[:proved], *good.rows[proved + 1 :]])
    cohort = "#A5-"
    cases["a deleted cohort of ledger rows"] = with_rows([row for row in good.rows if cohort not in row[0]])
    if len(cases["a deleted cohort of ledger rows"].rows) == len(good.rows):
        raise LookupError("calibration needs the A5 cohort in the ledger")
    cases["an expected claim removed from the list"] = replace(good, expected=[*good.expected[:2], *good.expected[3:]])
    listed = [list(row) for row in good.expected]
    listed[1][1] = listed[1][1][:-1]
    cases["a listed commit of 39 digits"] = replace(good, expected=listed)
    listed = [list(row) for row in good.expected]
    listed[1][2] = listed[1][2][:-1] + "g"
    cases["a listed digest that is no sha256"] = replace(good, expected=listed)
    cases["listed claims out of order"] = replace(
        good, expected=[good.expected[0], good.expected[2], good.expected[1], *good.expected[3:]]
    )
    cases["a list of expected claims with a wrong header"] = replace(
        good, expected=[["source", "commit", "digest"], *good.expected[1:]]
    )
    cases["a cut statement of 29 words"] = edit(1, 1, " ".join(["word"] * (MAX_STATEMENT_WORDS - 2)) + " cut" + CUT)
    partial = find_row(good, "partial")
    cases["a partial row without a note"] = edit(partial, 7, "-")
    cases["an empty statement"] = edit(1, 1, "")
    cases["a statement of 31 words"] = edit(1, 1, " ".join(["word"] * (MAX_STATEMENT_WORDS + 1)))
    cases["a quantifier outside the enumeration"] = edit(1, 2, "every level")
    cases["a fixed-dimension quantifier without its number"] = edit(1, 2, "fixed-dimension")
    cases["a placement outside the enumeration"] = edit(1, 3, "either")
    cases["a clause outside the list"] = edit(1, 4, "Placed by the author")
    cases["a clause that decides another placement"] = edit(lean_placed, 4, OUTSIDE)
    cases["a status outside the enumeration"] = edit(1, 5, "done")
    cases["a proved row without a proof"] = edit(proved, 6, "-")
    cases["an owed row with a proof"] = edit(owed, 6, proof)
    cases["a no-proof-owed row with a proof"] = edit(none, 6, proof)
    cases["placement none with the status owed"] = edit(none, 5, "owed")
    cases["status no-proof-owed with a Lean placement"] = edit(none, 3, "lean")
    cases["an empty note"] = edit(1, 7, "")
    cases["a proof entry without a name"] = edit(proved, 6, proof.split(";")[0].rsplit(":", 1)[0])
    cases["a proof entry in an untracked module"] = edit(proved, 6, "lean/GororobaMath/Missing.lean:missing")
    cases["a proof entry outside the trees"] = edit(proved, 6, "docs/README.md:missing")
    cases["a Lean proof entry whose declaration is missing"] = edit(lean_row, 6, f"{lean_path}:{lean_name}_missing")
    cases["a Rocq proof entry whose theorem is missing"] = edit(rocq_row, 6, f"{rocq_path}:{rocq_name}_missing")
    short = lean_name.rsplit(".", 1)[-1]
    renamed = good.lean[lean_path].replace(short, short + "_gone")
    cases["a Lean declaration renamed in its source"] = replace(good, lean={**good.lean, lean_path: renamed})
    commented = "/- " + good.lean[lean_path] + " -/"
    cases["a Lean module that a block comment holds"] = replace(good, lean={**good.lean, lean_path: commented})
    quoted = "(* " + good.rocq[rocq_path] + " *)"
    cases["a Rocq source that a block comment holds"] = replace(good, rocq={**good.rocq, rocq_path: quoted})
    projects = {tree: set(files) for tree, files in good.projects.items()}
    tree = "/".join(rocq_path.split("/")[:2])
    projects[tree].discard(rocq_path[len(tree) + 1 :])
    cases["a Rocq proof source the project file omits"] = replace(good, projects=projects)
    head, first, second, rest = good.unlinked[0], good.unlinked[1], good.unlinked[2], good.unlinked[3:]
    missing = [head, [first[0], "rocq/open/theories/Missing.v"]]
    cases["a listed file that no project lists"] = replace(good, unlinked=missing)
    extra = [*good.unlinked, ["gororoba-open:zzz", first[1]]]
    cases["a listed source that the ledger lacks"] = replace(good, unlinked=extra)
    cases["listed sources out of order"] = replace(good, unlinked=[head, second, first, *rest])
    cases["a list header that is wrong"] = replace(good, unlinked=[["source", "file"], first, second, *rest])
    return cases


def controls(good: Inputs) -> dict[str, Inputs]:
    """Known-good copies that stress the lexers; each must add no failure to those of the repository inputs."""
    _, lean_path, _ = first_proof(good, ".lean")
    _, rocq_path, _ = first_proof(good, ".v")
    cases: dict[str, Inputs] = {}
    lean = {**good.lean, lean_path: LEAN_EXTRA + good.lean[lean_path]}
    cases["Lean string and comment text that holds delimiters"] = replace(good, lean=lean)
    rocq = {**good.rocq, rocq_path: ROCQ_EXTRA + good.rocq[rocq_path]}
    cases["Rocq comments, strings and blocks before the proof"] = replace(good, rocq=rocq)
    cases["the ledger rows read back unchanged"] = replace(good, rows=[list(row) for row in good.rows])
    return cases


def run() -> int:
    good = read_inputs()
    if min(map(len, good.tables.values())) < 4 or len(good.unlinked) < 4 or len(good.expected) < 4:
        print("check_claims_ledger: the calibration needs at least three rows in each table", file=sys.stderr)
        return 2
    baseline = check(good)
    for label, bad in mutants(good).items():
        if not check(bad):
            print(f"check_claims_ledger: calibration accepted {label}", file=sys.stderr)
            return 2
    for label, fine in controls(good).items():
        added = [failure for failure in check(fine) if failure not in baseline]
        if added:
            print(f"check_claims_ledger: calibration rejected {label}: {added[0]}", file=sys.stderr)
            return 2
    for failure in baseline:
        print(failure, file=sys.stderr)
    if baseline:
        return 1
    counts = ", ".join(f"{len(table) - 1} in {name}" for name, table in good.tables.items())
    print(f"check_claims_ledger: {len(good.rows) - 1} ledger rows match the library and the Rocq trees ({counts})")
    return 0


def main() -> int:
    if sys.argv[1:] not in ([], ["--sort"]):
        print("usage: check_claims_ledger.py [--sort]", file=sys.stderr)
        return 2
    try:
        return sort_tables() if sys.argv[1:] else run()
    except (OSError, ValueError, LookupError, ImportError, subprocess.SubprocessError) as error:
        print(f"check_claims_ledger: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
