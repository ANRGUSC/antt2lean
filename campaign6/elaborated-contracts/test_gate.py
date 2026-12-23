"""Cheap fail-closed tests for the export identity gate (no AnTT binaries needed)."""
from types import SimpleNamespace
import unittest
from replay import BindingMismatch, bind_export, kernel_hashes


class FakeItem:
    def __init__(self, digests, mentions=(), admission=1):
        self._digests, self.mentions, self.admission = digests, mentions, admission

    def digests(self):
        return self._digests


class IdentityGate(unittest.TestCase):
    def setUp(self):
        self.a, self.b, self.c = (n * 64 for n in "abc")
        self.hashes = {"bridge.foo": [self.a, self.b], "lib.dep": [self.c]}
        self.export = SimpleNamespace(items={
            "bridge.foo": FakeItem([self.a, self.b], ["lib.dep"]),
            "lib.dep": FakeItem([self.c]),
        }, assumptions={"bridge.foo": frozenset(), "lib.dep": frozenset()})

    def test_identity(self):
        self.assertEqual(bind_export(self.export, ["bridge.foo"], self.hashes), self.hashes)

    def test_body_swap(self):
        self.export.items["bridge.foo"] = FakeItem([self.b, self.a])
        with self.assertRaises(BindingMismatch):
            bind_export(self.export, ["bridge.foo"], self.hashes)

    def test_dependency_change(self):
        self.export.items["lib.dep"] = FakeItem([self.a])
        with self.assertRaises(BindingMismatch):
            bind_export(self.export, ["bridge.foo"], self.hashes)

    def test_unchecked(self):
        self.export.items["lib.dep"].admission = 3
        with self.assertRaises(BindingMismatch):
            bind_export(self.export, ["bridge.foo"], self.hashes)

    def test_missing(self):
        del self.hashes["lib.dep"]
        with self.assertRaises(BindingMismatch):
            bind_export(self.export, ["bridge.foo"], self.hashes)

    def test_hash_parse(self):
        lines = f'-- content hash of "bridge.foo": {self.a} {self.b}\n' + \
                f'-- content hash of "lib.dep": {self.c}\n' + \
                f'-- content hash of the statement of "ignored.foo": {self.c}; 0 level parameters\n'
        self.assertEqual(kernel_hashes(lines), self.hashes)
        with self.assertRaises(ValueError):
            kernel_hashes(lines + f'-- content hash of "bridge.foo": {self.a} {self.c}\n')


if __name__ == "__main__":
    unittest.main()
