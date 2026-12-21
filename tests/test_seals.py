"""Negative controls use complete AnTT wire messages, including fresh digests."""
from hashlib import sha256
from struct import pack
import unittest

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
            bound=node(27), result=node(23), trailing=b"", owner_dep=True,
            admission=1, level=0, arity=0):
    """Two distinct symbols with identical messages and a lemma sharing one."""
    names, parts = [], []
    ty = node(23)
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
        add(token, SYMBOL, ty + end + bound + end, blob("antt def symbol") + trailing,
            trust=admission)
        unfolding(name, ty, ty)
        sealed(name, token, ref if name == "M.max" else name)
    unfolding("M.max.zero", bytes([6]) + node(29, perm) + result,
              node(34, symbol(body_guard or guard), ty), (guard,))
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

    def test_reject_incomplete_graph(self):
        e = fixture()
        for omitted in ("M.max", "M.max.zero.@unfolding", "M.@{max}"):
            with self.subTest(omitted=omitted), self.assertRaises(Invalid):
                validate_table(e, set(e.items) - {omitted})
