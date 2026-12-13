"""Negative controls for the audit scripts. No changes to actual Lean sources.

Run with python3 scripts/test_verification.py. The mocked process output below
is solely for unit-testing the transcript parser. verify.py runs Lean itself.
"""

import contextlib
import io
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify
import check_archive
import check_statements
import check_materials


def read(path):
    return path.read_text(encoding="utf-8")


@contextlib.contextmanager
def substitute(path, old, new):
    """Override a single file read in this process only."""
    original = Path.read_text
    data = read(path)
    if old and old not in data:
        raise AssertionError(f"Control no longer matches {path.name}")
    changed = data.replace(old, new, 1) if old else data + "\n" + new + "\n"

    def modified(self, *args, **kwargs):
        if self == path:
            return changed
        return original(self, *args, **kwargs)

    with patch.object(Path, "read_text", modified):
        yield


class AuditTests(unittest.TestCase):
    def test_source_policy(self):
        with contextlib.redirect_stdout(io.StringIO()):
            verify.check_source()
        cases = [
            ("Statement.lean", "", "theorem bad : False := by sorry", "flagged 'sorry'"),
            ("Statement.lean", "", "axiom extra : False", "flagged 'axiom'"),
            ("Statement.lean", "", "example : True := by native_decide", "flagged 'native_decide'"),
            ("Statement.lean", "", "import Palomar.Laws.Challenge", "Specification reference"),
            ("Palomar/Freeness/Challenge.lean", "", "theorem extra : True := by sorry",
             "flagged 'sorry'"),
            ("Palomar/Freeness/Challenge.lean", "theorem Audit.yaari : Statement.yaari",
             "theorem Audit.yaari : Statement.rational", "Unexpected specification"),
            ("Palomar/Laws/Challenge.lean", "module\n", "module\nimport LUPlus\n",
             "Additional Challenge import"),
            ("Palomar/Laws/comparator.json", '"Quot.sound"', '"Quot.sound", "sorryAx"',
             "Bad axiom list"),
        ]
        for path, old, new, message in cases:
            with self.subTest(change=new), substitute(ROOT / path, old, new):
                with self.assertRaisesRegex(SystemExit, message):
                    verify.check_source()

    def test_statements(self):
        statements = read(ROOT / "Statement.lean")
        proofs = read(ROOT / "Audit.lean") + "\n" + "\n".join(
            read(p) for p in (ROOT / "Palomar").glob("*/Solution.lean")
        )
        self.assertEqual(len(check_statements.inspect(statements, proofs)), 26)
        with self.assertRaisesRegex(SystemExit, "lists disagree"):
            check_statements.inspect(statements, proofs.replace("theorem yaari :",
                                                               "theorem yaari (h : False) :"))
        with self.assertRaisesRegex(SystemExit, "must import only mathlib"):
            check_statements.inspect(statements + "\nimport LUPlus\n", proofs)

    def test_report_parser(self):
        text = read(ROOT / "verification/axioms.txt")
        reports = [line for line in text.splitlines() if line.startswith("'")]
        self.assertEqual(len(reports), 220)

        def parse(lines):
            stub = subprocess.CompletedProcess([], 0, stdout="\n".join(lines).encode("utf-8"))
            with patch.object(verify.subprocess, "run", return_value=stub):
                with contextlib.redirect_stdout(io.StringIO()):
                    verify.check_output("unused", {})

        parse(reports)
        with self.assertRaisesRegex(SystemExit, "Unexpected axioms"):
            parse([reports[0].replace("propext", "extraAx")] + reports[1:])
        with self.assertRaisesRegex(SystemExit, "Unexpected audit output"):
            parse(reports[1:])
        with self.assertRaisesRegex(SystemExit, "Duplicate axiom report"):
            parse(reports + [reports[0]])

    def test_digest(self):
        with self.assertRaisesRegex(SystemExit, "changed"):
            verify.check_digest(ROOT / "Audit.lean", bytes(32))


class ArchiveTests(unittest.TestCase):
    def test_project_imports(self):
        with contextlib.redirect_stdout(io.StringIO()):
            check_materials.check_imports()
            check_materials.check_index()
        cases = [
            ("LUPlus/Relative/Tables.lean", "import all Palomar.Laws.Challenge",
             "A Challenge entered the Audit import graph"),
            ("LUPlus/Relative/Tables.lean", "import all lyndonUllman.Initial",
             "Unknown project import"),
            ("Statement.lean", "public import LUPlus", "Project dependency in Statement"),
        ]
        for path, bad, error in cases:
            with self.subTest(change=bad), substitute(ROOT / path, "", bad):
                with self.assertRaisesRegex(SystemExit, error):
                    check_materials.check_imports()
        with substitute(ROOT / "README.md", "`yaari`", "omitted"):
            with self.assertRaisesRegex(SystemExit, "Missing README name"):
                check_materials.check_index()

    def test_manifest(self):
        text = read(ROOT.parent / "SHA256SUMS")
        duplicates = text + text.splitlines()[0] + "\n"
        outside = text + "0" * 64 + "  ../other\n"
        for source in (duplicates, outside):
            with self.assertRaisesRegex(ValueError, "Invalid or repeated"):
                check_archive.parse(source)

    def test_archive(self):
        files = list(check_archive.parse(read(ROOT.parent / "SHA256SUMS"))) + ["SHA256SUMS"]
        with TemporaryDirectory() as scratch:
            path = Path(scratch) / "control.zip"
            for change in ("none", "extra", "missing", "manifest", "contents"):
                with self.subTest(change=change):
                    with ZipFile(path, "w") as z:
                        for f in files:
                            if change == "missing" and f == "LICENSE":
                                continue
                            data = (ROOT.parent / f).read_bytes()
                            if ((change == "contents" and f == "LICENSE")
                                    or (change == "manifest" and f == "SHA256SUMS")):
                                data += b"X"
                            z.writestr("math-research/" + f, data)
                        if change == "extra":
                            z.writestr("math-research/extra.txt", b"additional file")
                    if change == "none":
                        with contextlib.redirect_stdout(io.StringIO()):
                            check_archive.check_archive(path)
                    else:
                        with self.assertRaises(ValueError):
                            check_archive.check_archive(path)


if __name__ == "__main__":
    unittest.main()
