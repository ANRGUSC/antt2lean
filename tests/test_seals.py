"""Negative controls use complete AnTT wire messages, including fresh digests."""
from hashlib import sha256
from struct import pack
import unittest
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from antt2lean.export import Export, Invalid, Term
from antt2lean.seals import SEALED, SYMBOL, validate_table


def u32(n):
    return pack("<I", n)


def blob(data):
    if isinstance(data, str):
        data = data.encode()
    return pack("<Q", len(data)) + data


def node(tag, *args):
    return bytes([tag]) + u32(len(args)) + b"".join(args)


def symbol(name):
    return bytes([53]) + blob(name)


def fixture(*, guard="M.@{max}", ref="M.max", body_guard=None, argument=node(30),
            bound=node(27), result=None, ty=node(23), trailing=b"", owner_dep=True,
            admission=1, level=0, arity=0, local=False):
    """Two distinct symbols with identical messages and a lemma sharing one."""
    names, parts = [], []
    result = result or ty
    perm = symbol(guard)
    end = b"\xff"

    def add(name, form, content, body, deps=(), trust=1, universes=0):
        interface = blob(form) + u32(universes) + content
        data = bytes([1]) + blob(name) + u32(len(names)) + bytes([trust])
        for message in (interface, body):
            data += sha256(message).digest() + blob(message)
        data += blob(u32(universes) + blob("u") * universes + u32(len(deps))
                     + b"".join(u32(names.index(d)) for d in deps))
        parts.append(data)
        names.append(name)

    def unfolding(name, sig, body, deps=()):
        add(name + ".@unfolding", "antt def iface", sig + end,
            blob("antt def body") + body + end, deps, universes=arity)

    def sealed(name, token, reference, deps=(), guarded=False):
        lv = pack("<QIIQ", 0, 1, level, 0) * arity
        target = bytes([2]) + blob(reference + ".@unfolding") + u32(arity) + lv
        if guarded:
            target = bytes([8]) + target + argument
        add(name, SEALED, node(38, ty, symbol(token), target) + end,
            blob("antt def sealed"), (name + ".@unfolding", token, *deps), universes=arity)

    for name in ("M.max", "M.min"):
        token = "M.@{" + name[2:] + "}"
        add(token, SYMBOL, node(23) + end + bound + end, blob("antt def symbol") + trailing,
            trust=admission)
        unfolding(name, ty, ty)
        sealed(name, token, ref if name == "M.max" else name)
    deps = (guard,)
    if local:
        add("M.max.zero.@where.go", "antt def iface", bytes([6]) + node(29, perm) + result + end,
            blob("antt def body") + node(34, perm, ty) + end, (guard,))
        deps += ("M.max.zero.@where.go", "M.max")
    unfolding("M.max.zero", bytes([6]) + node(29, perm) + result,
              node(34, symbol(body_guard or guard), ty), deps)
    sealed("M.max.zero", guard, "M.max.zero", ("M.max",) if owner_dep else (), True)
    return Export(blob("antt stored items 2") + blob("build") + blob("session")
                  + bytes([0]) + u32(len(parts)) + b"".join(parts))


class SealTests(unittest.TestCase):
    def test_shared_guard_and_owner(self):
        e = fixture(arity=1)
        links = validate_table(e, e.items)
        self.assertEqual(e.items["M.@{max}"].digests(), e.items["M.@{min}"].digests())
        self.assertEqual(links["M.max.zero"].owner, "M.max")
        self.assertEqual(links["M.max.zero"].condition, Term(53, "M.@{max}"))
        self.assertIsNone(links["M.max"].condition)

    def test_reject_unrelated_or_changed_links(self):
        for changes in [
            {"guard": "M.@{min}"}, {"ref": "M.min"}, {"body_guard": "M.@{min}"},
            {"argument": node(27)}, {"bound": node(23)}, {"owner_dep": False},
            {"arity": 1, "level": 1}, {"result": node(27)}, {"trailing": b"x"},
            {"admission": 3},
        ]:
            with self.subTest(changes=changes), self.assertRaises(Invalid):
                e = fixture(**changes)
                validate_table(e, e.items)

    def test_guarded_unfoldings_need_exact_links(self):
        from antt2lean.translate import _candidates
        for changes in ({}, {"guard": "M.@{min}"}, {"body_guard": "M.@{min}"}):
            e = fixture(ty=bytes([5]) + pack("<QI", 0, 0), **changes)
            _, rows, _ = _candidates(e, e.items, False, ())
            unfolding = next(r for r in rows if r["name"] == "M.max.zero.@unfolding")
            if changes:
                self.assertEqual(unfolding["status"], "unsupported")
                self.assertIn("invalid guarded unfolding", unfolding["reason"])
            else:
                self.assertEqual(unfolding["status"], "definition")
                self.assertEqual(unfolding["set_level_interpretations"], ["core:guarded-unfolding"])

    def test_where_permission_requires_enclosing_owner_and_helper(self):
        from antt2lean.seals import where_permission
        e = fixture(local=True)
        name = "M.max.zero.@where.go"
        self.assertEqual(where_permission(e, name), Term(53, "M.@{max}"))
        u = e.items["M.max.zero.@unfolding"]
        full = u.mentions
        for dropped in ("M.max", name):
            u.mentions = tuple(n for n in full if n != dropped)
            with self.assertRaisesRegex(Invalid, "missing enclosing"):
                where_permission(e, name)

    def test_reject_incomplete_graph(self):
        e = fixture()
        for omitted in ("M.max", "M.max.zero.@unfolding", "M.@{max}"):
            with self.subTest(omitted=omitted), self.assertRaises(Invalid):
                validate_table(e, set(e.items) - {omitted})


class ClosureTests(unittest.TestCase):
    def setUp(self):
        self.e = fixture()
        self.links = validate_table(self.e, self.e.items)
        self.rows = {n: dict(name=n, status="unsupported" if i.form == SYMBOL else "definition",
                             axioms=[]) for n, i in self.e.items.items()}

    def classify(self, minima=()):
        from bench.seal_closure import classify
        return classify(self.e, self.rows, {"M.max", "M.max.zero"}, self.links, minima)

    def test_separate_totals(self):
        counts, evidence, links = self.classify()
        self.assertEqual(counts["with_seal_evidence"], 2)
        self.assertEqual(counts["strict"], 0)
        self.assertEqual(counts["closed"], 0)
        self.assertEqual(counts["covered_symbols"], 1)
        self.assertEqual(set(links), {"M.max", "M.max.zero"})
        self.assertEqual(evidence["M.max.zero"]["symbols"], ["M.@{max}"])

    def test_interpretations_are_bound_to_declarations(self):
        from bench.seal_closure import interpretations
        before = interpretations([dict(name="f", set_level_interpretations=["core:path"]), dict(name="g")])
        after = interpretations([dict(name="f"), dict(name="g", set_level_interpretations=["core:path"])])
        self.assertEqual(before["core"], after["core"])
        self.assertNotEqual(before["per_declaration_sha256"], after["per_declaration_sha256"])

    def test_ordinary_gaps_are_never_excused(self):
        self.rows["M.max.@unfolding"]["axioms"] = ["sorryAx"]
        self.assertEqual(self.classify()[0]["with_seal_evidence"], 0)
        with self.assertRaisesRegex(Invalid, "regressed"):
            self.classify(["M.max"])

    def test_foreign_success_does_not_supply_an_owner(self):
        # Mutate after table validation to isolate the per-target check.
        self.e.items["M.max.zero"].mentions = ("M.@{max}", "M.max.zero.@unfolding")
        counts, evidence, _ = self.classify()
        self.assertEqual(counts["with_seal_evidence"], 1)
        self.assertEqual(evidence["M.max.zero"]["missing_owners"], ["M.max"])

    def test_metadata_is_never_reported_as_translation(self):
        self.rows["M.@{max}"]["status"] = "definition"
        with self.assertRaisesRegex(Invalid, "metadata"):
            self.classify()

    def test_reject_unrelated_lean_source_before_replay(self):
        from bench.seal_closure import _regenerate
        with self.assertRaisesRegex(Invalid, "saved Lean differs"):
            _regenerate(self.e, self.rows, (), b"def unrelated := 0")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_same_proposition_different_proof_is_not_a_link(self):
        from antt2lean.check import check_file
        from antt2lean.translate import ident
        from bench.seal_closure import proofs
        owner = ident("M.max")
        unfolding = ident("M.max.@unfolding")
        tail, _ = proofs(self.e, {"M.max": self.links["M.max"]})
        prefix = f"""import Lean
namespace Antt
theorem {unfolding} : True := True.intro
theorem {owner} : True := id True.intro
end Antt
"""
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Detached.lean"
            path.write_text(prefix + tail)
            errors = [d["data"] for d in check_file(path) if d["severity"] == "error"]
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("seal expression mismatch", errors[0])


class CensusTests(unittest.TestCase):
    @staticmethod
    def terms(e):
        return {n for n, i in e.items.items() if i.form != SYMBOL}

    def test_bad_link_does_not_pardon_or_poison_neighbors(self):
        from bench.seal_census import coverage, scan
        e = fixture(guard="M.@{min}")
        links, tokens, rejected = scan(e, e.items)
        self.assertEqual(set(rejected), {"M.max.zero"})
        records, proofs = coverage(e, e.items, ["M.max", "M.max.zero"],
                                   self.terms(e), links, tokens)
        self.assertEqual(set(proofs), {"M.max"})
        self.assertTrue(records["M.max"]["with_seal_evidence"])
        self.assertEqual(records["M.max.zero"]["remaining_witness"], ["M.max.zero"])

    def test_audited_body_is_required_even_with_a_valid_link(self):
        from bench.seal_census import coverage, scan
        e = fixture()
        links, tokens, rejected = scan(e, e.items)
        self.assertFalse(rejected)
        recorded = self.terms(e) - {"M.max.@unfolding"}
        records, proofs = coverage(e, e.items, ["M.max.zero"], recorded, links, tokens)
        self.assertEqual(records["M.max.zero"]["remaining_witness"],
                         ["M.max.zero", "M.max", "M.max.@unfolding"])
        self.assertFalse(proofs)

    def test_owner_must_be_in_target_graph(self):
        from bench.seal_census import coverage, scan
        e = fixture()
        links, tokens, _ = scan(e, e.items)
        e.items["M.max.zero"].mentions = ("M.max.zero.@unfolding", "M.@{max}")
        records, proofs = coverage(e, e.items, ["M.max.zero"], self.terms(e), links, tokens)
        self.assertEqual(records["M.max.zero"]["missing_owner_for"], ["M.@{max}"])
        self.assertFalse(proofs)

    def test_reject_incomplete_graph_and_false_metadata_success(self):
        from bench.seal_census import coverage, scan
        e = fixture()
        links, tokens, _ = scan(e, e.items)
        for names, terms in [(list(e.items)[1:], self.terms(e)), (e.items, set(e.items))]:
            with self.assertRaises(Invalid):
                coverage(e, names, ["M.max"], terms, links, tokens)

    def test_otherwise_audited_reference_needs_a_recognized_role(self):
        from bench.seal_census import check_uses
        e = fixture()
        links = validate_table(e, e.items)
        self.assertEqual(check_uses(e, {}, e.items, links), {"seal": 3, "guarded_unfolding": 1})
        e.items["M.max.@unfolding"].mentions = ("M.@{max}",)
        with self.assertRaisesRegex(Invalid, "unaccounted permission"):
            check_uses(e, {}, e.items, links)
