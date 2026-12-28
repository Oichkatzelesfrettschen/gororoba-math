#!/usr/bin/env python3
"""List registry claims that cite a machine check without a proved ledger row.

    "$PYTHON" -I ci/claims/cited_as_proved.py --claims PATH... [--ledger PATH...] [--fail-on-hit]

--claims takes the claim registry of gororoba-open: registry/claims.toml, or
the pair registry/claims.tsv and registry/claims_resolved.tsv, since a check
that reads one file of the pair misses the claims of the other. Each hit is one
tab-separated line: claim, registry status, ledger status, ledger placement,
matched phrase; a claim without a ledger row reads `-` in both ledger fields.
Exit status: 0 after the listing, 1 under --fail-on-hit when it is nonempty,
2 when an input is missing or does not parse.
"""

import argparse
import csv
import re
import sys
from collections.abc import Iterator
from pathlib import Path

import tomllib

LEDGERS = [Path(__file__).with_name(name) for name in ("ledger.tsv", "ledger_resolved.tsv")]
COLUMNS = ["source", "statement", "quantifier", "placement", "clause", "status", "proof", "note"]
PREFIX = "gororoba-open:"
PHRASE = re.compile(
    r"""\b(?:
        (?:kernel|machine)[- ](?:checked|verified)
      | formally[ ](?:verified|proved|proven|checked)
      | (?:rocq|coq|lean(?:[ ]4)?)[- ](?:verified|checked|proved|proven|certified)
      | (?:verified|proved|proven|checked|certified)[ ](?:in|via|by|with)[ ](?:rocq|coq|lean)
    )\b""",
    re.IGNORECASE | re.VERBOSE,
)


class InputError(Exception):
    pass


def read_claims(path: Path) -> list[dict[str, object]]:
    if path.suffix == ".tsv":
        header, *table = [line.split("\t") for line in path.read_text(encoding="utf-8").splitlines()] or [[]]
        if len(set(header)) != len(header) or any(len(cells) != len(header) for cells in table):
            raise InputError(f"{path}: a header name stands twice, or a row and the header differ in columns")
        claims: object = [dict(zip(header, cells, strict=True)) for cells in table]
    else:
        with path.open("rb") as handle:
            claims = tomllib.load(handle).get("claim")
    if not isinstance(claims, list) or not claims:
        raise InputError(f"{path}: no claim")
    for claim in claims:
        if not isinstance(claim, dict):
            raise InputError(f"{path}: a claim is no table")
        cells = [claim.get(key) for key in ("id", "status", "statement")]
        if not all(isinstance(cell, str) and cell.strip() for cell in cells):
            raise InputError(f"{path}: a claim lacks an id, a status or a statement")
        if not re.fullmatch(r"C-[0-9]+", str(cells[0])) or not str(cells[1]).isprintable():
            raise InputError(f"{path}: {cells[0]!r}: a malformed id or status")
    return claims


def read_registry(paths: list[Path]) -> list[dict[str, object]]:
    names = {path.name for path in paths}
    if len(names & {"claims.tsv", "claims_resolved.tsv"}) == 1:
        raise InputError("claims.tsv and claims_resolved.tsv are read together")
    claims = [claim for path in paths for claim in read_claims(path)]
    if len({claim["id"] for claim in claims}) != len(claims):
        raise InputError("a claim id stands twice")
    return claims


def read_ledger(paths: list[Path]) -> dict[str, dict[str, str]]:
    if len({path.name for path in paths} & {path.name for path in LEDGERS}) == 1:
        raise InputError("ledger.tsv and ledger_resolved.tsv are read together")
    rows: dict[str, dict[str, str]] = {}
    for path in paths:
        with path.open(encoding="utf-8", newline="") as handle:
            # Statement cells hold unpaired and leading double quotes as text.
            table = list(csv.reader(handle, delimiter="\t", quoting=csv.QUOTE_NONE))
        if not table or table[0] != COLUMNS:
            raise InputError(f"{path}: the header is not {' '.join(COLUMNS)}")
        for number, cells in enumerate(table[1:], start=2):
            if len(cells) != len(COLUMNS):
                raise InputError(f"{path}:{number}: {len(cells)} columns, not {len(COLUMNS)}")
            if cells[0] in rows:
                raise InputError(f"{path}:{number}: {cells[0]} stands twice")
            rows[cells[0]] = dict(zip(COLUMNS, cells, strict=True))
    return rows


def texts(value: object) -> Iterator[str]:
    """Yield each string of a claim; the TSV pair holds the nested fields of the TOML form as one text cell."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict | list):
        for item in value.values() if isinstance(value, dict) else value:
            yield from texts(item)


def cited_phrase(claim: dict[str, object]) -> str | None:
    for text in texts(claim):
        if match := PHRASE.search(text):
            return " ".join(match.group(0).split())
    return None


def hits(claims: list[dict[str, object]], ledger: dict[str, dict[str, str]]) -> list[str]:
    lines = []
    for claim in claims:
        phrase = cited_phrase(claim)
        if phrase is None:
            continue
        row = ledger.get(f"{PREFIX}{claim['id']}")
        if row is not None and row["status"] == "proved" and row["proof"] not in ("", "-"):
            continue
        status, placement = (row["status"], row["placement"]) if row else ("-", "-")
        lines.append("\t".join((str(claim["id"]), str(claim["status"]), status, placement, phrase)))
    return sorted(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="List claims cited as machine-checked without a proved ledger row.")
    parser.add_argument("--claims", type=Path, nargs="+", required=True, help="claim registry files of gororoba-open")
    parser.add_argument(
        "--ledger", type=Path, nargs="+", default=LEDGERS, help="claims ledger files (default: both beside this script)"
    )
    parser.add_argument("--fail-on-hit", action="store_true", help="exit 1 when a claim is listed")
    args = parser.parse_args()
    try:
        lines = hits(read_registry(args.claims), read_ledger(args.ledger))
    except (InputError, OSError, ValueError, csv.Error) as error:
        print(f"cited_as_proved: {error}", file=sys.stderr)
        return 2
    for line in lines:
        print(line)
    return 1 if args.fail_on_hit and lines else 0


if __name__ == "__main__":
    sys.exit(main())
