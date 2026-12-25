#!/usr/bin/env python3
"""Tests of expected_sources.py: "$PYTHON" -B ci/claims/test_expected_sources.py"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

import expected_sources

HEADER = "id\tstatus\tstatement\tdetail\n"
IDENTITY = ("-c", "user.name=test", "-c", "user.email=test@localhost", "-c", "core.hooksPath=/dev/null")


class RegistryClaims(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.git("init", "--quiet")

    def git(self, *arguments: str) -> str:
        command = ["git", "-C", str(self.root), *IDENTITY, *arguments]
        return subprocess.run(command, capture_output=True, text=True, check=True).stdout.strip()  # noqa: S603

    def commit(self, files: dict[str, str]) -> str:
        for name, text in files.items():
            path = self.root / "registry" / name
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding="utf-8")
        self.git("add", "--all")
        self.git("commit", "--quiet", "--message", "claims")
        return self.git("rev-parse", "HEAD")

    def test_the_pair_reads_as_the_toml_reads(self) -> None:
        old = self.commit(
            {
                "claims.toml": '[[claim]]\nid = "C-1"\nstatus = "Theoretical"\nstatement = "a\\tb\\nc \\\\t\\r"\n'
                '[[claim]]\nid = "C-2"\nstatus = "Verified"\nstatement = "\\"s"\n'
            }
        )
        (self.root / "registry" / "claims.toml").unlink()
        new = self.commit(
            {
                "claims.tsv": HEADER + "C-1\tTheoretical\ta\\tb\\nc \\\\t\\r\t\n",
                "claims_resolved.tsv": HEADER + 'C-2\tVerified\t"s\t{"phase":1}\n',
            }
        )
        claims = expected_sources.registry_claims(self.root, new)
        self.assertEqual(claims, expected_sources.registry_claims(self.root, old))
        self.assertEqual(claims[0]["statement"], "a\tb\nc \\t\r")

    def test_a_malformed_pair_is_refused(self) -> None:
        good = HEADER + "C-1\tTheoretical\ts\t\n"
        commit = self.commit({"claims.tsv": good})
        with self.assertRaises(expected_sources.SourceError):
            expected_sources.registry_claims(self.root, commit)
        for resolved in (
            "C-1\tVerified\ts\t\n",
            "C-2\tVerified\ta\\q\t\n",
            "C-2\tVerified\ts\n",
            "C-2\tVerified\ts\\\t\n",
        ):
            commit = self.commit({"claims.tsv": good, "claims_resolved.tsv": HEADER + resolved})
            with self.subTest(resolved), self.assertRaises((expected_sources.SourceError, KeyError, ValueError)):
                expected_sources.registry_claims(self.root, commit)


if __name__ == "__main__":
    unittest.main()
