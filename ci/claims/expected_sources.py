"""Expected claims of the ledger, read from the pinned commits of the two source repositories.

Usage:

    GOROROBA_OPEN=PATH GOROROBA_QUANTUM=PATH "$PYTHON" -I ci/claims/expected_sources.py [--write]

ci/claims/expected-sources.tsv lists the claims that the ledger files must
hold: the source locator, the commit of its repository at which the claim was
read, and the sha256 of the source text there. ci/check_claims_ledger.py, in the
admission gate, requires the ledger sources to equal the listed ones. This
script runs on demand, because it reads two other repositories; it reads each
file with `git show COMMIT:PATH`, never the working tree of a checkout.

Source text. `gororoba-open:C-NNN` is the `statement` of that claim in the claims
registry, which is registry/claims.toml or, at a later commit, the pair
registry/claims.tsv and registry/claims_resolved.tsv;
`gororoba-open:doc:PATH.md:LINE` is line LINE of
docs/PATH.md; `gororoba-quantum:docs/PATH:LINE#LABEL` is line LINE of
docs/PATH. The digest is the sha256 of the UTF-8 text without a line end.

Without an option the script checks, for every listed source:

1. it resolves at its commit, and the digest equals the listed one;
2. a line locator names a nonempty line that is no first-level heading, and a
   label of the form A5-NNN is the first cell of its line;
3. the commit matches the pin for its claim or file;
4. every row of a findings ledger (a .tsv source file) at its commit is listed,
   so the list holds the whole file and not a part of it;
5. the ledger statement of a registry claim is the registry statement with
   surrounding `**` removed and whitespace collapsed, cut to 30 words with
   `...` appended when it is longer;
6. a registry claim whose status is Refuted, Superseded or begins `Closed`
   does not read `proved` in the ledger.

`--write` rebuilds the list from the ledger using the pinned commits and
digests of their source texts. TOWER_CLAIMS selects the registry entries
at TOWER_COMMIT, NULL_CONE_CLAIMS those at NULL_CONE_COMMIT and
SUPERSESSION_CLAIMS those at SUPERSESSION_COMMIT. Other registry entries
use OPEN_COMMIT.

Calibration. Before a verdict counts the checks run on known-bad copies (a
changed digest, a stale registry commit, a listed line moved to a heading, a findings-ledger row left
out, a drifted ledger statement, a refuted claim marked proved, a superseded
claim marked proved, a superseded claim at the commit that still asserts it)
and must report each.

Exit status: 0 the list matches the repositories (or was written); 1 a check
failed; 2 a checkout, a commit or a tool is missing, or the calibration failed.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess  # noqa: S404 - git show on the two named checkouts
import sys
from functools import cache
from pathlib import Path

import tomllib

ROOT = Path(__file__).resolve().parent.parent.parent
LEDGERS = tuple(ROOT / "ci" / "claims" / name for name in ("ledger.tsv", "ledger_resolved.tsv"))
EXPECTED = ROOT / "ci" / "claims" / "expected-sources.tsv"
HEADER = ["source", "commit", "sha256"]
OPEN_COMMIT = "fab09ab0a25fadf9ba3b28ec362ce97acaf3e263"
TOWER_COMMIT = "7ada2b77e1403321038b152f6af1057791cf84fe"
TOWER_CLAIMS = {"C-203", "C-221", "C-224", "C-337", "C-416", "C-1800"}
# The nullity rule of the null cone, read at the merge that registers it.
NULL_CONE_COMMIT = "42af21c5f5c3297f90ab4f12fe72d1eac0419f84"
NULL_CONE_CLAIMS = {"C-1805"}
# The merge that marks C-168 and C-1342 Superseded and registers their successors C-1795 and C-1796.
SUPERSESSION_COMMIT = "c3fe47a54b6dc0a2ccbdbf82a68e19e1eaf77560"
SUPERSESSION_CLAIMS = {"C-168", "C-1342", "C-1795", "C-1796"}
QUANTUM_COMMIT = "78c780bc6993dcb1f14e72c3d9dd1e4e23da4ba3"
QUANTUM_LATER = "b7c2b373ca05be1f7096694d50f0c4638231b778"
# Files of gororoba-quantum read at later commits: the two topic notes of the second pass at
# QUANTUM_LATER, the findings ledger (761 rows to A5-793) at QUANTUM_FINDINGS, and the analysis
# of the scratch runs at QUANTUM_SCRATCH, which the earlier commits lack.
QUANTUM_FINDINGS = "7212ebfb5f6077344ecb8e8eb8da756c444b1ca2"
QUANTUM_SCRATCH = "5f6107278075d8c967ec375df5591cd0b9b9a061"
# The Casimir-like wormhole reconciliation note, read at the commit that cites the general-omega
# Lean successor by digest.
QUANTUM_CASIMIR = "ecad8b2bae1d4cd8d01127f588332236e1a4a166"
# The record of the derivations and the Jordan identity of H_3, read at the commit the Lean witness was
# compared with.
QUANTUM_JORDAN = "c6ad55197b449a264dd7aaa6012876f9dd49362a"
# The record of the exact moments of the random-element defects, read at the commit that first holds it,
# whose alternativity row the Lean Gram-defect theorems prove in part.
QUANTUM_DEFECT = "d48a5ab3e531fa94f87cf7119f7ab1e26e67fcc1"
# The record of the quartic moment of left multiplication, read at the merge that holds the four-block proof,
# whose spectral bound the Lean block-spectrum theorem proves from the four BCDI facts; the four-block README at the
# same merge states the sharp maximum that the Rocq pathion Gram certificate proves under the tower sign.
QUANTUM_MOMENT = "d2b6905fb289af581c8fc6f73c5318ce7b13c874"
QUANTUM_WICK = "77f092a828b9465bcb297d4346cfa3840a4c9bd5"
QUANTUM_CATALDO = "22275ca13a75529642fb9de70cd0e4970e83f36f"
# The limiting Gram law and its strict tail, read at the last commit that changes each README.
QUANTUM_GRAM_LIMIT = "93374158dc73749be24b4df0057b90f9d45b2f1e"
QUANTUM_GRAM_TAIL = "4d1251ce5c5e780e1dd97eb6533c72c83dbcb7bb"
# The three-plane INT8 product of the GPU modular GEMM, read at the last commit that changes its README, whose exactness
# claim the Lean digit arithmetic proves for the product and leaves measured for the elimination.
QUANTUM_THREE_PLANE = "7f4667d694424315f0e0094c36f6f3c8e4e56ec6"
# The Stiefel record over every dimension, read at the commit that states the shape of f_n modulo Q.
QUANTUM_STIEFEL = "9c85454a7bf71fe31dde0f78897455fe77601684"
# The note on coordinate valuations of zero divisors, read at the merge that states its sample counts; its statements D4
# to D6 are proved in the Lean modules on level 4 and level 5 except the rows that read owed or partial.
QUANTUM_VALUATIONS = "ab6ca6806dd82ce2d1f0587baaae45e7f0ad07b4"
# gororoba-quantum splits the findings ledger into ledger.tsv, the open rows, and ledger_resolved.tsv, the resolved
# ones. A pin past that split needs an entry for each file, and first a new path or line in the locator of every row
# here that cites a finding, since `--write` keeps the locators it reads.
PINS = {
    "docs/notes/topics/surreal-number-core-and-valuation-law.md": QUANTUM_VALUATIONS,
    "docs/evidence/stiefel-pfaffian-higher/README.md": QUANTUM_STIEFEL,
    "docs/evidence/a5-exceptional-fibers/memory-bounded/gpu-three-plane-product/README.md": QUANTUM_THREE_PLANE,
    "docs/evidence/cataldo-stability-continuation/finite-part-comparison.md": QUANTUM_CATALDO,
    "docs/evidence/cataldo-stability-continuation/impedance.md": QUANTUM_CATALDO,
    "docs/evidence/cd-gram-wick-transfer/README.md": QUANTUM_WICK,
    "docs/evidence/cd-gram-limit/README.md": QUANTUM_GRAM_LIMIT,
    "docs/evidence/cd-gram-tail/README.md": QUANTUM_GRAM_TAIL,
    "docs/evidence/a5-exceptional-fibers/ledger.tsv": QUANTUM_FINDINGS,
    "docs/notes/topics/cd-star-lattice-tower.md": QUANTUM_LATER,
    "docs/notes/topics/c5-zero-divisor-code-falsification.md": QUANTUM_LATER,
    "docs/evidence/a5-exceptional-fibers/scratch-runs/ANALYSIS.md": QUANTUM_SCRATCH,
    "docs/notes/topics/casimir-wormhole-zpe-reconciliation.md": QUANTUM_CASIMIR,
    "docs/evidence/cd-derivations-jordan/README.md": QUANTUM_JORDAN,
    "docs/evidence/cd-random-defect-spectral/README.md": QUANTUM_DEFECT,
    "docs/evidence/cd-alternativity-moment-max/README.md": QUANTUM_MOMENT,
    "docs/evidence/cd-alternativity-four-block/README.md": QUANTUM_MOMENT,
}
CLAIM = re.compile(r"^gororoba-open:(C-[0-9]+)$")
DOCUMENT = re.compile(r"^gororoba-open:doc:([A-Za-z0-9_./-]+\.md):([1-9][0-9]*)$")
QUANTUM = re.compile(r"^gororoba-quantum:(docs/[A-Za-z0-9_./-]+\.(?:md|tsv)):([1-9][0-9]*)#(\S(?:.*\S)?)$")
FINDING = re.compile(r"^A5-[0-9]+$")
NOT_ASSERTED = ("Refuted", "Superseded")
REGISTRY_TOML = "registry/claims.toml"
REGISTRY_PAIR = ("registry/claims.tsv", "registry/claims_resolved.tsv")
ESCAPE = re.compile(r"\\(.?)")
ESCAPED = {"\\": "\\", "t": "\t", "n": "\n", "r": "\r"}
MAX_WORDS = 30


class SourceError(Exception):
    """A condition under which no verdict is given."""


def checkout(variable: str) -> Path:
    named = os.environ.get(variable)
    if not named or not (Path(named) / ".git").exists():
        raise SourceError(f"set {variable} to a checkout of that repository")
    return Path(named)


@cache
def show(repository: Path, commit: str, path: str) -> str:
    done = subprocess.run(  # noqa: S603
        ["git", "-C", str(repository), "show", f"{commit}:{path}"],  # noqa: S607
        capture_output=True,
        check=False,
    )
    if done.returncode != 0:
        raise SourceError(
            f"{repository.name} holds no {path} at {commit}: {done.stderr.decode(errors='replace').strip()}"
        )
    return done.stdout.decode("utf-8")


@cache
def tree_paths(repository: Path, commit: str, *paths: str) -> frozenset[str]:
    """Those of the paths that the commit holds."""
    done = subprocess.run(  # noqa: S603
        ["git", "-C", str(repository), "ls-tree", "--name-only", commit, "--", *paths],  # noqa: S607
        capture_output=True,
        text=True,
        check=False,
    )
    if done.returncode != 0:
        raise SourceError(f"{repository.name} holds no commit {commit}: {done.stderr.strip()}")
    return frozenset(done.stdout.splitlines())


def unescape(cell: str) -> str:
    """The text of a registry cell, in which a backslash escapes a tab, a line end and itself."""
    return ESCAPE.sub(lambda match: ESCAPED[match.group(1)], cell)


def registry_claims(repository: Path, commit: str) -> list[dict[str, str]]:
    """The claims of gororoba-open at a commit, each with its id, status and statement."""
    if REGISTRY_TOML in tree_paths(repository, commit, REGISTRY_TOML, *REGISTRY_PAIR):
        return tomllib.loads(show(repository, commit, REGISTRY_TOML))["claim"]
    claims = []
    for path in REGISTRY_PAIR:
        header, *rows = show(repository, commit, path).removesuffix("\n").split("\n")
        names = header.split("\t")
        for row in rows:
            cells = dict(zip(names, row.split("\t"), strict=True))
            claims.append({name: unescape(cells[name]) for name in ("id", "status", "statement")})
    if len({claim["id"] for claim in claims}) != len(claims):
        raise SourceError(f"a claim id stands twice in {' and '.join(REGISTRY_PAIR)} at {commit}")
    return claims


def registry_pin(claim_id: str) -> str:
    """Keep unrelated claims and document locators at the original revision."""
    if claim_id in NULL_CONE_CLAIMS:
        return NULL_CONE_COMMIT
    if claim_id in SUPERSESSION_CLAIMS:
        return SUPERSESSION_COMMIT
    return TOWER_COMMIT if claim_id in TOWER_CLAIMS else OPEN_COMMIT


class Repositories:
    """The two checkouts, read at the pinned commits."""

    def __init__(self, open_checkout: Path, quantum_checkout: Path) -> None:
        self.open = open_checkout
        self.quantum = quantum_checkout

    @cache  # noqa: B019 - one instance per run
    def claims(self) -> dict[str, dict[str, str]]:
        claims = {}
        for commit in (OPEN_COMMIT, TOWER_COMMIT, NULL_CONE_COMMIT, SUPERSESSION_COMMIT):
            for claim in registry_claims(self.open, commit):
                if registry_pin(claim["id"]) == commit:
                    claims[claim["id"]] = claim
        return claims

    def lines(self, repository: Path, commit: str, path: str) -> list[str]:
        return show(repository, commit, path).split("\n")

    def locate(self, source: str) -> tuple[str, str]:
        """The commit of a source and its text there."""
        if match := CLAIM.match(source):
            claim = self.claims().get(match.group(1))
            if claim is None or "statement" not in claim:
                raise SourceError(f"{source}: the claims registry holds no such claim with a statement")
            return registry_pin(match.group(1)), claim["statement"]
        if match := DOCUMENT.match(source):
            return OPEN_COMMIT, self.line(self.open, OPEN_COMMIT, "docs/" + match.group(1), int(match.group(2)), source)
        if match := QUANTUM.match(source):
            commit = PINS.get(match.group(1), QUANTUM_COMMIT)
            return commit, self.line(self.quantum, commit, match.group(1), int(match.group(2)), source)
        raise SourceError(f"{source}: none of the three locator forms")

    def line(self, repository: Path, commit: str, path: str, number: int, source: str) -> str:
        lines = self.lines(repository, commit, path)
        if number > len(lines):
            raise SourceError(f"{source}: {path} has {len(lines)} lines at {commit}")
        return lines[number - 1]


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def ledger_statement(registry_statement: str) -> str:
    """The ledger form of a registry statement: bold marks removed, at most 30 words, a cut marked."""
    words = registry_statement.strip().removeprefix("**").removesuffix("**").split()
    if len(words) <= MAX_WORDS:
        return " ".join(words)
    return " ".join(words[:MAX_WORDS]) + "..."


def read_table(path: Path) -> list[list[str]]:
    return [line.split("\t") for line in path.read_text(encoding="utf-8").splitlines() if line]


def read_ledger() -> list[list[str]]:
    """The header and the rows of the open and the resolved ledger file, in source order."""
    tables = [read_table(path) for path in LEDGERS]
    if not all(tables) or tables[0][0] != tables[1][0]:
        raise SourceError("a ledger file is empty, or the headers of the two differ")
    return [tables[0][0], *sorted((row for table in tables for row in table[1:]), key=lambda row: row[0])]


def check(repositories: Repositories, expected: list[list[str]], ledger: list[list[str]]) -> list[str]:
    failures: list[str] = []
    if not expected or expected[0] != HEADER:
        return ["expected-sources.tsv: the header is not " + "\t".join(HEADER)]
    rows = {row[0]: row for row in ledger[1:]}
    listed_by_file: dict[tuple[str, str], set[str]] = {}
    for number, row in enumerate(expected[1:], start=2):
        where = f"expected-sources.tsv:{number}"
        if len(row) != len(HEADER):
            failures.append(f"{where}: {len(row)} columns")
            continue
        source, commit, listed = row
        try:
            pinned, text = repositories.locate(source)
        except SourceError as error:
            failures.append(f"{where}: {error}")
            continue
        if commit != pinned:
            failures.append(f"{where}: {source} lists commit {commit}, and the source pin names {pinned}")
        if digest(text) != listed:
            failures.append(f"{where}: the text of {source} at {pinned} has another sha256")
        if match := QUANTUM.match(source):
            path, label = match.group(1), match.group(3)
            if not text.strip() or text.startswith("# "):
                failures.append(f"{where}: {source} names an empty line or a first-level heading")
            if FINDING.match(label) and text.split("\t")[0] != label:
                failures.append(f"{where}: line of {source} does not begin with {label}")
            if path.endswith(".tsv"):
                listed_by_file.setdefault((path, pinned), set()).add(label)
        elif DOCUMENT.match(source):
            if not text.strip() or text.startswith("# "):
                failures.append(f"{where}: {source} names an empty line or a first-level heading")
        elif match := CLAIM.match(source):
            claim = repositories.claims()[match.group(1)]
            held = rows.get(source)
            if held is not None:
                if held[1] != ledger_statement(text):
                    failures.append(f"{where}: the ledger statement of {source} is not the registry statement")
                status = claim.get("status", "")
                if held[5] == "proved" and (status in NOT_ASSERTED or status.startswith("Closed")):
                    failures.append(f"{where}: {source} reads proved, and the registry status is {status}")
    for (path, commit), labels in sorted(listed_by_file.items()):
        lines = repositories.lines(repositories.quantum, commit, path)
        present = {line.split("\t")[0] for line in lines[1:] if line}
        absent = sorted(present - labels)
        if absent:
            failures.append(f"expected-sources.tsv: {len(absent)} rows of {path} are not listed, the first {absent[0]}")
    return failures


def build(repositories: Repositories, ledger: list[list[str]]) -> list[list[str]]:
    table = [HEADER]
    for row in ledger[1:]:
        commit, text = repositories.locate(row[0])
        table.append([row[0], commit, digest(text)])
    return table


def mutants(expected: list[list[str]], ledger: list[list[str]]) -> dict[str, tuple[list[list[str]], list[list[str]]]]:
    """Known-bad copies of the list and the ledger, each with one defect the checks must report."""

    def index_of(table: list[list[str]], pattern: re.Pattern[str]) -> int:
        for index, row in enumerate(table[1:], start=1):
            if pattern.match(row[0]):
                return index
        raise SourceError("the calibration needs a row of each locator form")

    cases = {}
    changed = [list(row) for row in expected]
    changed[1][2] = changed[1][2][:-1] + ("0" if changed[1][2][-1] != "0" else "1")
    cases["a changed digest"] = (changed, ledger)
    stale = [list(row) for row in expected]
    stale[index_of(stale, re.compile(r"^gororoba-open:C-337$"))][1] = OPEN_COMMIT
    cases["the corrected inner operator at the historical commit"] = (stale, ledger)
    advanced = [list(row) for row in expected]
    advanced[index_of(advanced, re.compile(r"^gororoba-open:C-576$"))][1] = TOWER_COMMIT
    cases["an unchanged claim moved to the tower commit"] = (advanced, ledger)
    unpinned = [list(row) for row in expected]
    unpinned[index_of(unpinned, re.compile(r"^gororoba-open:C-1805$"))][1] = OPEN_COMMIT
    cases["the null cone rule at the historical commit"] = (unpinned, ledger)
    asserted = [list(row) for row in expected]
    asserted[index_of(asserted, re.compile(r"^gororoba-open:C-1342$"))][1] = OPEN_COMMIT
    cases["a superseded claim at the commit that still asserts it"] = (asserted, ledger)
    heading = [list(row) for row in expected]
    line = index_of(heading, re.compile(r"^gororoba-quantum:docs/[^#]+\.md:[0-9]+#"))
    heading[line][0] = re.sub(r":[0-9]+#", ":1#", heading[line][0], count=1)
    cases["a listed line moved to a heading"] = (heading, ledger)
    finding = index_of(expected, re.compile(r".*#A5-[0-9]+$"))
    cases["a findings-ledger row left out"] = ([*expected[:finding], *expected[finding + 1 :]], ledger)
    claim = index_of(ledger, CLAIM)
    drifted = [list(row) for row in ledger]
    drifted[claim][1] = drifted[claim][1] + " also"
    cases["a drifted ledger statement"] = (expected, drifted)
    return cases


def run(write: bool) -> int:
    repositories = Repositories(checkout("GOROROBA_OPEN"), checkout("GOROROBA_QUANTUM"))
    ledger = read_ledger()
    if write:
        table = build(repositories, ledger)
        EXPECTED.write_text("".join("\t".join(row) + "\n" for row in table), encoding="utf-8")
        print(f"expected_sources: wrote {len(table) - 1} sources")
        return 0
    expected = read_table(EXPECTED)
    baseline = check(repositories, expected, ledger)
    for label, (bad_expected, bad_ledger) in mutants(expected, ledger).items():
        if len(check(repositories, bad_expected, bad_ledger)) <= len(baseline):
            print(f"expected_sources: calibration accepted {label}", file=sys.stderr)
            return 2
    claims = repositories.claims()
    refuted = next(
        (
            index
            for index, row in enumerate(ledger)
            if (match := CLAIM.match(row[0]))
            and claims[match.group(1)].get("status") == "Refuted"
            and row[5] != "proved"
        ),
        None,
    )
    if refuted is None:
        print("expected_sources: calibration needs a ledger claim that the registry marks Refuted", file=sys.stderr)
        return 2
    marked = [list(row) for row in ledger]
    marked[refuted][5] = "proved"
    if len(check(repositories, expected, marked)) <= len(baseline):
        print("expected_sources: calibration accepted a refuted claim marked proved", file=sys.stderr)
        return 2
    superseded = next(
        (
            index
            for index, row in enumerate(ledger)
            if (match := CLAIM.match(row[0]))
            and claims[match.group(1)].get("status") == "Superseded"
            and row[5] != "proved"
        ),
        None,
    )
    if superseded is None:
        print("expected_sources: calibration needs a ledger claim that the registry marks Superseded", file=sys.stderr)
        return 2
    marked = [list(row) for row in ledger]
    marked[superseded][5] = "proved"
    if len(check(repositories, expected, marked)) <= len(baseline):
        print("expected_sources: calibration accepted a superseded claim marked proved", file=sys.stderr)
        return 2
    for failure in baseline:
        print(failure, file=sys.stderr)
    if baseline:
        return 1
    print(
        f"expected_sources: {len(expected) - 1} listed sources match the commits of gororoba-open and gororoba-quantum"
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--write", action="store_true", help="write the list from the ledger sources")
    args = parser.parse_args()
    try:
        return run(args.write)
    except (SourceError, OSError, KeyError, ValueError) as error:
        print(f"expected_sources: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
