import unittest
from types import SimpleNamespace

from antt2lean.export import Item
from bench.n3_cohort import inventory, PIN


def sample():
    items = {}
    for i in range(5356):
        name = f"@{i}"
        deps = (f"@{i-1}",) if i else ()
        items[name] = Item(name, 1, 1, "antt def iface", 0, (b"a", b"b"), deps)
    items["@unused"] = items["@0"]
    for i in range(3654):
        name = f"n{i}"
        items[name] = Item(name, 1, 2, "antt def iface", 0, (b"a", b"b"), ("@5355",))
    return SimpleNamespace(digest=PIN, items=items)


class CohortTest(unittest.TestCase):
    def test_full_chain_and_unrelated_helper(self):
        data = sample()
        result = inventory(data)
        rows = result["rows"]
        self.assertEqual(len(rows), 9010)
        self.assertEqual(sum(row["target"] for row in rows), 3654)
        self.assertEqual(rows[0]["name"], "@0")
        self.assertEqual(rows[-1]["admission"], 2)
        self.assertEqual(rows[-1]["digests"], data.items["n3653"].digests())
        self.assertNotIn("@unused", {r["name"] for r in rows})

    def test_changed_bytes(self):
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            inventory(SimpleNamespace(digest="0" * 64))

    def test_population_drift(self):
        data = sample()
        del data.items["n1"]
        with self.assertRaisesRegex(ValueError, "population drift"):
            inventory(data)
