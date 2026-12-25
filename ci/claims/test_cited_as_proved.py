#!/usr/bin/env python3
"""Tests of cited_as_proved.py: "$PYTHON" -I -B ci/claims/test_cited_as_proved.py"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name("cited_as_proved.py")
HEADER = "source\tstatement\tquantifier\tplacement\tclause\tstatus\tproof\tnote\n"


def claim(identifier: str, note: str) -> str:
    return f'[[claim]]\nid = "{identifier}"\nstatus = "Verified"\nstatement = "s"\nstatus_note = "{note}"\n'


def row(identifier: str, placement: str, status: str, proof: str) -> str:
    return f'gororoba-open:{identifier}\t"s\tother\t{placement}\tc\t{status}\t{proof}\t-\n'


class CitedAsProved(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.claims = Path(directory.name, "claims.toml")
        self.ledger = Path(directory.name, "rows.tsv")
        self.claims.write_text(
            claim("C-1", "Kernel-checked via Rocq") + claim("C-2", "Kernel-checked via Rocq"), encoding="utf-8"
        )
        self.ledger.write_text(
            HEADER + row("C-1", "none", "no-proof-owed", "-") + row("C-2", "rocq", "proved", "a.v:t"),
            encoding="utf-8",
        )

    def run_report(self, *options: str) -> subprocess.CompletedProcess[str]:
        command = [sys.executable, "-I", "-B", str(SCRIPT), "--claims", str(self.claims), "--ledger", str(self.ledger)]
        return subprocess.run([*command, *options], capture_output=True, text=True, check=False)  # noqa: S603

    def test_lists_the_unproved_claim_alone(self) -> None:
        result = self.run_report()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "C-1\tVerified\tno-proof-owed\tnone\tKernel-checked\n")

    def test_the_ledger_pair_is_read_together(self) -> None:
        opened, resolved = self.ledger.with_name("ledger.tsv"), self.ledger.with_name("ledger_resolved.tsv")
        opened.write_text(HEADER + row("C-1", "rocq", "owed", "-"), encoding="utf-8")
        resolved.write_text(HEADER + row("C-2", "rocq", "proved", "a.v:t"), encoding="utf-8")
        self.ledger = opened
        self.assertEqual(self.run_report().returncode, 2)
        result = self.run_report(str(resolved))
        self.assertEqual(result.stdout, "C-1\tVerified\towed\trocq\tKernel-checked\n", result.stderr)
        resolved.write_text(HEADER + row("C-1", "rocq", "proved", "a.v:t"), encoding="utf-8")
        self.assertEqual(self.run_report(str(resolved)).returncode, 2)

    def test_fail_on_hit(self) -> None:
        self.assertEqual(self.run_report("--fail-on-hit").returncode, 1)
        self.claims.write_text(claim("C-2", "Kernel-checked via Rocq"), encoding="utf-8")
        self.assertEqual(self.run_report("--fail-on-hit").returncode, 0)

    def test_proved_without_a_proof_and_missing_row_are_listed(self) -> None:
        self.ledger.write_text(HEADER + row("C-1", "rocq", "proved", "-"), encoding="utf-8")
        listed = [line.split("\t")[:4] for line in self.run_report().stdout.splitlines()]
        self.assertEqual(listed, [["C-1", "Verified", "proved", "rocq"], ["C-2", "Verified", "-", "-"]])

    def test_the_tsv_pair_lists_what_the_toml_lists(self) -> None:
        directory = self.claims.parent
        header = "id\tstatus\tstatement\tstatus_note\n"
        opened, resolved = directory / "claims.tsv", directory / "claims_resolved.tsv"
        opened.write_text(header + "C-3\tProvisional\ts\tverified in Lean\n", encoding="utf-8")
        with self.claims.open("a", encoding="utf-8") as handle:
            handle.write(
                '[[claim]]\nid = "C-3"\nstatus = "Provisional"\nstatement = "s"\nplan = [{step = "verified in Lean"}]\n'
            )
        resolved.write_text(header + 'C-1\tVerified\t"s\tKernel-checked via Rocq\n', encoding="utf-8")
        command = [sys.executable, "-I", "-B", str(SCRIPT), "--ledger", str(self.ledger), "--claims"]
        pair = subprocess.run([*command, str(opened), str(resolved)], capture_output=True, text=True, check=False)  # noqa: S603
        self.assertEqual(pair.returncode, 0, pair.stderr)
        self.assertEqual(pair.stdout, self.run_report().stdout)
        self.assertEqual(len(pair.stdout.splitlines()), 2)
        for paths in ([resolved], [opened], [opened, resolved, resolved]):
            alone = subprocess.run([*command, *map(str, paths)], capture_output=True, text=True, check=False)  # noqa: S603
            self.assertEqual(alone.returncode, 2, alone.stdout)

    def test_a_malformed_registry_is_refused(self) -> None:
        header = "id\tstatus\tstatement\n"
        for name, text in (
            ("registry.tsv", header + "C-1\tVerified\n"),
            ("registry.tsv", header + "\tVerified\tKernel-checked\n"),
            ("registry.tsv", header),
            ("registry.tsv", "id\tstatus\tstatus\nC-1\tVerified\tVerified\n"),
            ("registry.tsv", header + "C-1\t \tKernel-checked\n"),
            ("registry.toml", '[[claim]]\nid = "C-1\\tx"\nstatus = "Verified"\nstatement = "s"\n'),
            ("registry.toml", '[[claim]]\nid = "C-1\\nC-2"\nstatus = "Verified"\nstatement = "s"\n'),
            ("registry.toml", '[[claim]]\nid = "C-1"\nstatus = "Verified"\n'),
            ("registry.tsv", "id\tstatus\nC-1\tVerified\n"),
            ("registry.toml", '[[claim]]\nid = "C-1"\n'),
        ):
            self.claims = self.ledger.with_name(name)
            self.claims.write_text(text, encoding="utf-8")
            self.assertEqual(self.run_report().returncode, 2, text)

    def test_a_ledger_source_that_stands_twice_is_refused(self) -> None:
        with self.ledger.open("a", encoding="utf-8") as handle:
            handle.write(row("C-1", "rocq", "proved", "a.v:t"))
        self.assertEqual(self.run_report().returncode, 2)

    def test_unparsed_input(self) -> None:
        self.claims.write_text("[[claim", encoding="utf-8")
        self.assertEqual(self.run_report().returncode, 2)

    def test_missing_input(self) -> None:
        self.ledger.unlink()
        self.assertEqual(self.run_report().returncode, 2)


if __name__ == "__main__":
    unittest.main()
