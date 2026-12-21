"""Mutation controls for the graph interpretation of native.Str.nat_over."""
import unittest

from antt2lean.check import Candidate
from antt2lean.export import Term
from bench.native_nat_over import (
    FIELDS, GLUE, LAWS, RULES, apply, decode, graph_body, operands, validate_audits,
)


def record(*, changed=None, index=5, dimension=0, fields=FIELDS):
    points = []
    for i, (field, law, rule) in enumerate(zip(FIELDS, LAWS, RULES, strict=True)):
        glue = next(n for n, r in GLUE.items() if r == rule)
        args = list(operands(field, law, min(i, 1) if i < 3 else 2))
        if changed is not None and i == 5:
            args[index] = changed
        levels = ((0, ()),) * (2 if rule == "overRelation" else 1)
        call = apply(Term(2, glue, levels=levels), *args)
        points.append(Term(37, args=(call, Term(1, dimension))))
    t = Term(10, fields, tuple(points))
    for tag in (36, 7, 7, 7, 7):
        t = Term(tag, args=(t,))
    return t


class NativeGraph(unittest.TestCase):
    def test_glue_calls_retain_all_arguments(self):
        code = graph_body(decode(record()))
        for name, count in (("overPoint", 1), ("overUnary", 2), ("overBinary", 8),
                            ("overRelation", 1)):
            self.assertEqual(code.count(":= " + name + " "), count)
        other = operands("◌+◌", "add", 2)
        for index, changed in enumerate((other[1], other[0], Term(1, 3), *other[3:])):
            with self.assertRaisesRegex(ValueError, "glue"):
                decode(record(changed=changed, index=index))
        with self.assertRaisesRegex(ValueError, "dimension"):
            decode(record(dimension=1))
        with self.assertRaisesRegex(ValueError, "NatStr"):
            decode(record(fields=tuple(reversed(FIELDS))))

    def test_missing_or_axiomatic_consumer_is_rejected(self):
        candidates = [Candidate("consumer", "", "consumer")]
        with self.assertRaisesRegex(ValueError, "audits"):
            validate_audits(candidates, set(), [])
        for axiom in ("Quot.sound", "Classical.choice", "sorryAx"):
            diag = dict(severity="information", data=f"'Antt.consumer' depends on axioms: [{axiom}]")
            with self.assertRaisesRegex(ValueError, "dependency"):
                validate_audits(candidates, set(), [diag])
