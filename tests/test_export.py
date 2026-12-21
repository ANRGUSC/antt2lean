import os
from pathlib import Path
import unittest
from antt2lean.export import Export, Reader, Invalid


class ParserTests(unittest.TestCase):
    def test_deep_checked_term_shape(self):
        depth = 2500
        source = Reader(bytes([7]) * depth + bytes([1, 0, 0, 0, 0, 255])).root()
        for _ in range(depth):
            self.assertEqual(source.tag, 7)
            source = source.args[0]
        self.assertEqual(source.tag, 1)

    def test_backref(self):
        root = Reader(bytes.fromhex("0801000000000001000000ff")).root()
        self.assertIs(root.args[0], root.args[1])
        for data in ("ff", "080000000000", "0001000000", "0100", "0100000000ff00"):
            with self.subTest(data=data), self.assertRaises(Invalid):
                r = Reader(bytes.fromhex(data))
                r.root()
                r.done()

    @unittest.skipUnless(
        os.environ.get("ANTT_ROOT"), "set ANTT_ROOT to the upstream antt directory"
    )
    def test_upstream_vectors(self):
        path = (
            Path(os.environ["ANTT_ROOT"]) / "crates/antt-export/tests/vectors.file.txt"
        )
        data = bytes.fromhex(path.read_text())
        e = Export(data)
        self.assertEqual(len(e.items), 16)
        self.assertEqual(e.items["id"].body().show(), "(λ (λ v0))")
        self.assertEqual(e.items["id"].signature().args[1].args[1].value, 1)
        offset = data.index(b"antt def iface")
        for broken in [
            data[:offset] + b"X" + data[offset + 1 :],
            data[:-1],
            data + b"X",
        ]:
            with self.assertRaises(Invalid):
                Export(broken)
