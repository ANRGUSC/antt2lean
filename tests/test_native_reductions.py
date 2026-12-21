"""A native endpoint conversion must retain the source proof and exact guard."""
import unittest

from antt2lean.export import Term
from antt2lean.native_reductions import EQUATIONS, N, ORDERING, PREFIX, transport
from antt2lean.translate import Renderer, Unsupported


def node(tag, *args):
    return Term(tag, args=args)


def path(family, lhs, rhs):
    index = Term(1, 0)
    boundary = node(41, node(24, index, Term(21)), lhs, node(24, index, Term(22)), rhs)
    return node(35, node(51, family, boundary))


class NativeConversions(unittest.TestCase):
    def test_all_conversions_require_exact_guard_and_source_endpoint(self):
        self.assertEqual(len(EQUATIONS), 11)
        for arity, lhs, rhs in EQUATIONS:
            op = lhs.spine()[0].value.removeprefix(PREFIX)
            guard = Term(53, PREFIX + "@{" + op + "}")
            family = Term(13, ORDERING if op == "compare" else N)
            sig = path(family, lhs, rhs)
            proof = node(36, rhs)
            changed = node(36, lhs)
            for _ in range(arity):
                sig = node(6, Term(13, N), sig)
                proof = node(7, proof)
                changed = node(7, changed)
            with self.subTest(op=op):
                actual = transport(sig, proof, [guard], "sourceProof")
                self.assertIn("sourceProof", actual)
                self.assertIsNone(transport(sig, changed, [guard], "sourceProof"))
                self.assertIsNone(transport(sig, proof, [], "sourceProof"))
                self.assertIsNone(transport(sig, proof, [Term(53, "bad")], "sourceProof"))

    def test_binary_application_congruence_keeps_both_paths(self):
        def varying(i):
            return node(37, Term(1, i), Term(1, 0))

        add = Term(2, PREFIX + "◌+◌")
        term = node(36, node(8, node(8, add, varying(2)), varying(1)))
        r = Renderer()
        self.assertIn("anttCongr₂ p q", r.term(term, ("p", "q")))
        self.assertIn("core:binary-path-congruence", r.interpretations)
        with self.assertRaises(Unsupported):
            Renderer().term(node(36, node(8, term.args[0], varying(3))), ("r", "p", "q"))
