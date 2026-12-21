"""The equality-indexed model accepts exactly the supported coe primitive."""
from types import SimpleNamespace
import unittest

from antt2lean.coercion import is_coercion
from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported, _candidates


def primitive(start=3, stop=2, family=2, point=0):
    def node(tag, *args):
        return Term(tag, args=args)

    def var(index):
        return Term(1, index)

    family_ty = node(6, Term(20), Term(5, (0, ((0, 0),))))
    signature = node(6, Term(20), node(6, Term(20), node(6, family_ty, node(6,
                     node(8, var(0), var(2)), node(8, var(1), var(2))))))
    line = node(31, node(8, var(family), var(point)))
    coe = node(42, var(start), var(stop), line, var(0))
    body = node(32, node(32, node(7, node(7, coe))))
    return SimpleNamespace(name="Prim.coerced", kind=1, arity=1, mentions=(),
                           form="antt def iface", admission=1, signature=lambda: signature,
                           body=lambda: body, digests=lambda: [])


class CoercionTests(unittest.TestCase):
    def test_requires_exact_closed_coercion(self):
        self.assertTrue(is_coercion(primitive()))
        for changes in ({"start": 2}, {"stop": 3}, {"family": 1}, {"point": 1}):
            self.assertFalse(is_coercion(primitive(**changes)))
        for attr, bad in (("arity", 2), ("mentions", ("x",)), ("admission", 3)):
            item = primitive()
            setattr(item, attr, bad)
            self.assertFalse(is_coercion(item))

    def test_malformed_primitive_also_blocks_interpreted_calls(self):
        x = Term(2, "Prim.coerced")
        for arg in (Term(21), Term(22), Term(32), Term(1, 0)):
            x = Term(8, args=(x, arg))
        renderer = Renderer()
        renderer.coercion_source = primitive(start=2)
        with self.assertRaisesRegex(Unsupported, "unrecognized implementation"):
            renderer.term(x, ("value",))

    def test_interpretation_is_explicit_and_never_used_in_original_mode(self):
        item = primitive()
        e = SimpleNamespace(items={item.name: item}, assumptions={item.name: set()})
        _, rows, _ = _candidates(e, e.items, False, ())
        self.assertEqual(rows[0]["set_level_interpretations"], ["core:equality-indexed-coercion"])
        _, rows, _ = _candidates(e, e.items, False, e.items)
        self.assertEqual(rows[0]["status"], "unsupported")
        with self.assertRaisesRegex(Unsupported, "outside"):
            Renderer(known=e.items).term(Term(2, item.name))
