"""Synthetic checks at the binary reader, renderer and Lean audit boundaries."""

import unittest
from unittest.mock import patch

from antt2lean.check import Candidate, screen
from antt2lean.export import Invalid, Reader
from antt2lean.translate import Renderer, Unsupported


def decode(data):
    reader = Reader(data)
    term = reader.root()
    reader.done()
    return term


class ExportBoundary(unittest.TestCase):
    def test_bad_references_and_framing(self):
        zero = bytes(4)
        var = b"\x01" + zero
        for data, message in (
            (b"\x00" + zero + b"\xff", "forward/cyclic"),
            (b"\x07\x00" + zero + b"\xff", "forward/cyclic"),
            (var[:-1], "truncated"),
            (var + b"\x00", "missing term terminator"),
            (var + b"\xff\x00", "trailing bytes"),
        ):
            with self.subTest(data=data), self.assertRaisesRegex(Invalid, message):
                decode(data)

    def test_scope_checked_after_decoding(self):
        var = decode(b"\x01" + bytes(4) + b"\xff")
        self.assertEqual(Renderer(()).term(var, ("x",)), "x")
        with self.assertRaisesRegex(Unsupported, "unsupported dependent field"):
            Renderer(()).term(var)

    def test_decodable_but_unsupported_literal(self):
        kind = b"not-a-supported-literal"
        literal = decode(b"\x34" + len(kind).to_bytes(8, "little") + kind + bytes(8) + b"\xff")
        with self.assertRaisesRegex(Unsupported, "unsupported literal"):
            Renderer(()).term(literal)

    @patch("antt2lean.check.check_file")
    def test_audit_filters_and_rechecks_survivors(self, check):
        # Synthetic Lean messages test screening logic only.
        good = {"severity": "information", "data": "'Antt.ok' does not depend on any axioms"}
        bad = {"severity": "information", "data": "'Antt.bad' depends on axioms: [sorryAx]"}
        check.side_effect = [[good, bad], [good]]
        rows = [Candidate(n, f"def {n} := 0", "test") for n in ("ok", "bad", "missing")]
        source, deps, failed = screen(rows)
        self.assertIn("unapproved dependency", failed["bad"])
        self.assertIn("missing axiom report", failed["missing"])
        self.assertEqual(deps, {"Antt.ok": []})
        self.assertNotIn("def bad", source)
        self.assertNotIn("def missing", source)
        self.assertEqual(check.call_count, 2)
