import unittest
import shutil
from antt2lean.export import Term
from antt2lean.translate import Renderer, Unsupported, ident, translate, INT, RAT, TEXT
from antt2lean.check import Candidate, screen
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
            "(fun x0 x1 => x0)",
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

    def test_truncation_and_pair_with_proof_field(self):
        r = Renderer()
        trunc = "Prim.∥◌∥₁"
        self.assertEqual(r.term(call(trunc, nat)), "(AnttTrunc Nat)")
        self.assertIn(trunc, r.interpretations)
        zero = Term(52, ("nat", b""))
        eq = call("std.Path.◌≡◌", nat, zero, zero)
        pair = Term(9, ("0", "1"), (nat, eq))
        self.assertEqual(r.term(pair), "(PSigma (fun (x0 : Nat) => (@Eq Nat (0 : Nat) (0 : Nat))))")
        # No claim of coverage for the higher constructor or recursor.
        with self.assertRaises(Unsupported):
            r.term(Term(14, trunc))

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_truncation_universe_and_no_computational_extractor(self):
        trunc = "Prim.∥◌∥₁"
        r = Renderer()
        small = r.term(call(trunc, nat))
        large = r.term(call(trunc, Term(5, (0, ()))))
        _, audit, failed = screen([
            Candidate("small", f"abbrev small : Type := {small}", "test"),
            Candidate("large", f"abbrev large : Type 1 := {large}", "test"),
            Candidate("intro", "def intro : small := ⟨⟨⟨7⟩⟩⟩", "test"),
            Candidate("extract", "def extract (x : small) : Nat := x.down.down.elim id", "negative"),
        ])
        self.assertEqual(set(failed), {"extract"}, failed)
        self.assertEqual(audit["Antt.small"], [])
        self.assertEqual(audit["Antt.large"], [])
        self.assertEqual(audit["Antt.intro"], [])

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_integer_interpretations_and_decidability(self):
        n = lambda i: Term(52, ("nat", bytes((i,)) if i else b""))
        pos = lambda i: call(INT + ".of_nat", n(i))
        neg = lambda i: call(INT + ".neg_succ", n(i))
        r = Renderer()
        div = r.term(call(INT + ".◌/◌", neg(6), pos(3)))
        rem = r.term(call(INT + ".◌%◌", neg(6), pos(3)))
        signed = r.term(call(INT + ".sign", neg(6)))
        frac = lambda a, b: call(RAT + ".◌//◌", n(a), n(b))
        sum_rat = r.term(call(RAT + ".◌+◌", frac(1,3), frac(1,6)))
        div0 = r.term(call(RAT + ".◌/◌", frac(1,2), frac(1,0)))
        self.assertIn(INT + ".◌/◌", r.interpretations)
        add_one = r.term(call(INT + ".◌+◌", pos(1)))
        _, audited, failed = screen([
            Candidate("addOne", f"def addOne : Int → Int := {add_one}", "test"),
            Candidate("addOneCheck", "theorem addOneCheck : addOne (-7) = -6 := rfl", "test"),
            Candidate("q", f"theorem q : {div} = -3 := rfl", "test"),
            Candidate("r", f"theorem r : {rem} = 2 := rfl", "test"),
            Candidate("s", f"theorem s : {signed} = -1 := rfl", "test"),
            Candidate("sumRat", f"theorem sumRat : {sum_rat} = Std.Internal.mkRat 1 2 := rfl", "test"),
            Candidate("divZeroRat", f"theorem divZeroRat : {div0} = 0 := rfl", "test"),
            Candidate("general",
                "def general : AnttDec Nat := AnttDec.yes 7", "test"),
            Candidate("computed",
                "theorem computed : antDecRec (m := fun _ => Nat) id "
                "(fun _ => 2) general = 7 := rfl", "test"),
            Candidate("badQ", f"theorem badQ : {div} = -2 := rfl", "negative"),
        ])
        self.assertEqual(set(failed), {"badQ"}, failed)
        self.assertEqual(audited["Antt.computed"], [])

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_unicode_byte_position_semantics(self):
        lit = lambda s: Term(52, ("string", s.encode("utf-8")))
        n = lambda i: Term(52, ("nat", bytes((i,)) if i else b""))
        r = Renderer()
        s = lit("aé💡z")
        checks = [
            ("len", "8", [s]), ("count", "4", [s]),
            ("char_at", "Char.ofNat 0", [s, n(2)]),
            ("char_at", "Char.ofNat 128161", [s, n(3)]),
            ("slice", "[Char.ofNat 128161]", [s, n(2), n(7)]),
            ("slice", "[]", [s, n(7), n(2)]),
            ("find", "3", [s, lit("💡")]), ("find", "9", [s, lit("😊")]),
            ("find", "0", [s, lit("")]),
        ]
        rows = []
        for i, (op, expected, args) in enumerate(checks):
            k = f"check{i}"
            rows.append(Candidate(k, f"theorem {k} : {r.term(call(TEXT+'.'+op,*args))} = {expected} := rfl", "test"))
        _, _, fail = screen(rows)
        self.assertEqual(fail, {})
        for ext, payload in (("char", b"ab"), ("string", b"\xed\xa0\x80")):
            with self.assertRaises(Unsupported):
                r.term(Term(52, (ext, payload)))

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

        _, strict = translate(e, e.items, reprove=False)
        self.assertEqual([r["status"] for r in strict],
                         ["proof_term", "unsupported", "unsupported"])

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_nested_pointwise_congruence_checks_in_lean(self):
        apply = lambda f, x: Term(8, args=(f, x))
        at_i = lambda p: Term(37, args=(p, Term(1, 0)))
        point = at_i(Term(1, 1))
        f, g = Term(1, 3), Term(1, 2)
        expr = Term(36, args=(apply(f, apply(g, point)),))
        renderer = Renderer()
        emitted = renderer.term(expr, ("f", "g", "p"))
        self.assertIn("core:pointwise-path-congruence", renderer.interpretations)
        sig = "(f g : Nat → Nat) {a b : Nat} (p : a = b)"
        candidates = [
            Candidate("good", f"theorem good {sig} : f (g a) = f (g b) := {emitted}", "test"),
            Candidate("bad", f"theorem bad {sig} : f (g a) = g (f b) := {emitted}", "negative"),
        ]
        _, audited, failed = screen(candidates)
        self.assertEqual(set(failed), {"bad"}, failed)
        self.assertEqual(audited["Antt.good"], [])
        # The ordinary renderer now supports simultaneous motion of the
        # function and its argument. Check both endpoints in the kernel.
        binary = Term(36, args=(apply(at_i(Term(1, 2)), point),))
        renderer = Renderer()
        value = renderer.term(binary, ("f", "g", "p"))
        self.assertIn("core:binary-path-congruence", renderer.interpretations)
        sig = "{f h : Nat → Nat} {a b : Nat} (g : f = h) (p : a = b)"
        _, audited, failed = screen([
            Candidate("both", f"theorem both {sig} : f a = h b := {value}", "test"),
            Candidate("wrong", f"theorem wrong {sig} : f a = h (b+1) := {value}", "negative"),
        ])
        self.assertEqual(set(failed), {"wrong"}, failed)
        self.assertEqual(audited["Antt.both"], [])
        with self.assertRaises(Unsupported):
            Renderer(original_names={"requested"}).term(binary, ("f", "g", "p"))
        with self.assertRaises(Unsupported):
            bad_body = Term(7, args=(at_i(Term(1, 1)),))
            Renderer().term(Term(36, args=(bad_body,)), ("f", "g", "p"))

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_projection_congruence_checks_in_lean(self):
        path = Term(37, args=(Term(1, 1), Term(1, 0)))
        expr = Term(36, args=(Term(11, "fst", (path,)),))
        renderer = Renderer()
        emitted = renderer.term(expr, ("p",))
        sig = "{a b : Nat × Nat} (p : a = b)"
        _, audited, failed = screen([
            Candidate("good", f"theorem good {sig} : a.fst = b.fst := {emitted}", "test"),
            Candidate("bad", f"theorem bad {sig} : a.fst = b.snd := {emitted}", "negative"),
        ])
        self.assertEqual(set(failed), {"bad"}, failed)
        self.assertEqual(audited["Antt.good"], [])
