import unittest
import shutil
from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported, ident, translate
from types import SimpleNamespace

nat = Term(13, "Prim.Native.Nat.ℕ")
v = Term(1, 0)


def call(name, *args):
    result = Term(2, name)
    for a in args:
        result = Term(8, args=(result, a))
    return result


class Terms(unittest.TestCase):
    def test_capture(self):
        self.assertEqual(
            Renderer().term(Term(7, args=(Term(7, args=(Term(1, 1),)),))),
            "(fun x0 => (fun x1 => x0))",
        )
        self.assertNotEqual(ident("f-g"), ident("f_2d_g"))

    def test_reject(self):
        for t in [
            Term(44),
            Term(1, 3),
            Term(2, "untrusted.◌≡◌"),
            Term(52, ("nat", b"\x00")),
            Term(12),
        ]:
            with self.assertRaises(Unsupported):
                Renderer().term(t)

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_proof_routes(self):
        def item(body):
            return SimpleNamespace(
                kind=1,
                arity=0,
                form="antt def iface",
                signature=lambda: Term(6, args=(nat, call("std.Path.◌≡◌", nat, v, v))),
                body=lambda: Term(7, args=(body,)),
                digests=lambda: [],
            )

        e = SimpleNamespace(
            items={
                "refl": item(call("std.Path.refl", nat, v)),
                "retry": item(Term(42)),
                "axiom": item(v),
            },
            assumptions={"refl": set(), "retry": set(), "axiom": {"postulate"}},
        )
        _, out = translate(e, e.items)
        self.assertEqual(
            [r["status"] for r in out], ["proof_term", "reproved", "unsupported"]
        )
