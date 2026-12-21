"""A set-level interpretation of resolved AnTT declarations in Lean."""
import re

from . import linear
from .data import declaration, split
from .export import Term
from .check import Candidate, screen


class Unsupported(ValueError):
    pass


def ident(name):
    # Injective, independent of import order. No source tokens are copied to Lean.
    return "d" + "".join(
        c if c.isascii() and c.isalnum() else f"_{ord(c):x}_" for c in name
    )


def field_ident(name):
    return {"0": "fst", "1": "snd", "fst": "fst", "snd": "snd"}.get(name, ident(name))


def app(f, *xs):
    return f if not xs else "(" + " ".join([f, *xs]) + ")"


NATS = ("Prim.Native.Nat", "std.Nat")
BOOL = "std.Bool"
LIST = "std.List.Defs"
OPTION = "std.Option"
PATH = "std.Path"
LOGIC = "std.Logic"
NATIVE = "native.Bool"
OPS = {}


def register(mod, entries):
    for op, fmt in entries.items():
        OPS[mod + "." + op] = fmt


for m in NATS:
    register(
        m,
        {
            "ℕ": "Nat",
            "zero": "(0 : Nat)",
            "one": "(1 : Nat)",
            "two": "(2 : Nat)",
            "three": "(3 : Nat)",
            "suc": "Nat.succ",
            "pred": "Nat.pred",
            "min": "Nat.min",
            "max": "Nat.max",
            "Fin": "Fin",
            "bit_and": "Nat.land",
            "bit_or": "Nat.lor",
            "bit_xor": "Nat.xor",
            "shift_left": "Nat.shiftLeft",
            "shift_right": "Nat.shiftRight",
            "log2": "Nat.log2",
        },
    )
    for op in ("+", "-", "*", "/", "%", "^", "≤", "<", "∣"):
        register(m, {"◌" + op + "◌": "({0} " + op + " {1})"})
register(
    PATH,
    {
        "◌≡◌": "(@Eq {0} {1} {2})",
        "Path": "(@Eq {0} {1} {2})",
        "refl": "(@Eq.refl {0} {1})",
        "sym": "(@Eq.symm {0} {1} {2} {3})",
        "◌∙◌": "(@Eq.trans {0} {1} {2} {3} {4} {5})",
        "ap": "(@congrArg {0} {1} {3} {4} {2} {5})",
    },
)
register(
    LOGIC, {"◌↔◌": "({0} ↔ {1})", "◌≢◌": "(¬ @Eq {0} {1} {2})", "◌∨₁◌": "({0} ∨ {1})",
            "◌⊎◌": "PSum"}
)
register(
    BOOL,
    {
        "Bool": "Bool",
        "not": "Bool.not",
        "true": "true",
        "false": "false",
        "cond": "(@cond {0} {1} {2} {3})",
        "◌&&◌": "Bool.and",
        "◌||◌": "Bool.or",
        "beq": "({0} == {1})",
        "xor": "Bool.xor",
        "So": "({0} = true)",
        "le": "({0} ≤ {1})",
        "lt": "({0} < {1})",
        "to_nat": "Bool.toNat",
        "false≢true": "Bool.false_ne_true",
        "true≢false": "(Ne.symm Bool.false_ne_true)",
    },
)
register(
    NATIVE,
    {
        "eqb": "({0} == {1})",
        "leb": "(decide ({0} ≤ {1}))",
        "ltb": "(decide ({0} < {1}))",
    },
)
register(
    LIST,
    {
        "List": "List",
        "length": "(@List.length {0} {1})",
        "◌++◌": "(@List.append {0} {1} {2})",
        "map": "(@List.map {0} {1} {2} {3})",
        "reverse": "(@List.reverse {0} {1})",
        "replicate": "(@List.replicate {0} {1} {2})",
        "foldr": "(@List.foldr {0} {1} {2} {3} {4})",
    },
)
register(OPTION, {"Option": "Option", "get_or": "(@Option.getD {0} {1} {2})"})
register(
    "native.List",
    {
        "length": "(@List.length {0} {1})",
        "take": "(@List.take {0} {1} {2})",
        "drop": "(@List.drop {0} {1} {2})",
    },
)


register("Prim", {"⊥": "False", "¬◌": "({0} → False)", "Unit": "Unit", "Dec": "AnttDec", "Path": "(@Eq {0} {1} {2})",
                  "absurd": "(@False.elim {0} {1})"})
# The source integers are differences of naturals quotiented by equality of
# differences. These substitutions are explicit set-level interpretations,
# not proofs identifying the two libraries' representations.
INT = "native.Int.Defs"
register(INT, {
    "ℤ": "Int",
    "of_nat": "Int.ofNat",
    "neg_succ": "Int.negSucc",
    "neg_of_nat": "(-Int.ofNat {0})",
    "diff": "(Int.ofNat {0} - Int.ofNat {1})",
    "nat_abs": "Int.natAbs",
    "abs": "(Int.ofNat (Int.natAbs {0}))",
    "sign": "Int.sign",
    "neg": "Int.neg",
    "succ": "({0} + (1 : Int))",
    "pred": "({0} - (1 : Int))",
    "𝟘": "(0 : Int)",
    "𝟙": "(1 : Int)",
    "up": "Int.toNat",
    "down": "(Int.toNat (-{0}))",
    "eqb": "({0} == {1})",
    "leb": "(decide ({0} ≤ {1}))",
    "ltb": "(decide ({0} < {1}))",
    "min": "(min ({0} : Int) {1})",
    "max": "(max ({0} : Int) {1})",
})
for op in ("+", "-", "*", "/", "%", "^", "≤", "<", "∣"):
    register(INT, {"◌" + op + "◌": "(({0} : Int) " + op + " {1})"})

RAT = "native.Rat.Defs"
register(RAT, {
    "ℚ": "Std.Internal.Rat",
    "◌//◌": "(Std.Internal.mkRat (Int.ofNat {0}) {1})",
    "nat": "(Std.Internal.mkRat (Int.ofNat {0}) 1)",
    "𝟘": "(0 : Std.Internal.Rat)",
    "𝟙": "(1 : Std.Internal.Rat)",
    "neg": "Std.Internal.Rat.neg",
    "inv": "Std.Internal.Rat.inv",
    "whole_part": "(Int.toNat (Std.Internal.Rat.floor {0}))",
    "nonpos": "(decide ({0} ≤ (0 : Std.Internal.Rat)))",
    "is_zero": "({0} == (0 : Std.Internal.Rat))",
    "leb": "(decide (({0} : Std.Internal.Rat) ≤ {1}))",
    "ltb": "Std.Internal.Rat.lt",
    "eqb": "({0} == {1})",
})
for op in ("+", "-", "*", "/", "≤", "<"):
    register(RAT, {"◌" + op + "◌": "(({0} : Std.Internal.Rat) " + op + " {1})"})
CHAR = "Prim.Native.Char"
TEXT = "Prim.Native.String"
register(CHAR, {
    "Char": "Char", "nul": "(Char.ofNat 0)", "code": "Char.toNat",
    "len_utf8": "charWidth",
})
register(TEXT, {
    "String": "(List Char)", "◌++◌": "(@List.append Char {0} {1})",
    "len": "textLen", "count": "(@List.length Char {0})",
    "compare": "textCompare", "char_at": "textAt", "slice": "textSlice",
    "find": "textFind",
})
# Preserve the original witness, not merely its propositional truncation.
register("text.TextBridge", {"IsPrefix": "TextPrefix", "IsSuffix": "TextSuffix"})
register("text.TextLemmas", {
    "prefix-append": "textPrefixAppend", "suffix-append": "textSuffixAppend",
    "IsSuffix-trans": "textSuffixTrans",
    "append-nil": "(@List.append_nil Char {0})",
    "append_assoc": "(@List.append_assoc Char {0} {1} {2})",
    "length-append": "(@List.length_append Char {0} {1})",
    "append_cancel_left": "(@List.append_cancel_left Char {0} {1} {2} {3})",
})
register("native.Nat", {"le_refl": "Nat.le_refl", "sub-le": "Nat.sub_le"})
register("Prim.Native.Nat.Arith", {"le_cases": "natLeCases"})
register("native.Rat.Dec", {"T": "({0} = true)"})
# Prim's h-level witnesses are functions that can be applied directly.
register("Prim", {"IsProp": "(∀ (x y : {0}), x = y)",
                  "IsSet": "(∀ (x y : {0}) (p q : x = y), p = q)",
                  "∥◌∥₁": "AnttTrunc"})
register("Prim.Native.Nat", {"Ordering": "Ordering", "compare": "(compare {0} {1})"})
register(
    "native.Compare",
    {
        "is_eq": "({0} == Ordering.eq)",
        "is_le": "({0} != Ordering.gt)",
        "is_lt": "({0} == Ordering.lt)",
    },
)
register("native.Bridge", {"to_ℕ": "(id (α := Nat))", "from_ℕ": "(id (α := Nat))"})
register("native.Bits", {"test_bit": "Nat.testBit"})
register("native.Gcd", {"gcd": "Nat.gcd"})
register("std.List.Membership", {"Mem": "({1} ∈ {2})", "Subset": "({1} ⊆ {2})"})
register("std.List.Permutation", {"Perm": "(@List.Perm {0} {1} {2})"})
register(
    LIST,
    {
        "Sublist": "(@List.Sublist {0} {1} {2})",
        "get_elem": "(({1})[{2}]'{3})",
        "reverse_aux": "(@List.reverseAux {0} {1} {2})",
        "filter_map": "(@List.filterMap {0} {1} {2} {3})",
    },
)
register(
    "std.List",
    {
        "range": "List.range",
        "range'": "List.range'",
        "IsPrefix": "(@List.IsPrefix {0} {1} {2})",
        "IsSuffix": "(@List.IsSuffix {0} {1} {2})",
        "of_fn": "(@List.ofFn {0} {1} {2})",
        "get_last": "(@List.getLast {0} {1} {2})",
    },
)
register(
    OPTION,
    {
        "map": "(@Option.map {0} {1} {2} {3})",
        "Mem": "({1} ∈ {2})",
        "IsSome": "(Option.isSome {1} = true)",
        "IsNone": "(Option.isNone {1} = true)",
    },
)
for mod in ("std.List", "native.List"):
    register(
        mod,
        {
            "get_or": "(@List.getD {0} {1} {2} {3})",
            "get_elem?": "(({1})[{2}]?)",
            "set": "(@List.set {0} {1} {2} {3})",
            "replicate": "(@List.replicate {0} {1} {2})",
            "drop": "(@List.drop {0} {1} {2})",
            "take": "(@List.take {0} {1} {2})",
        },
    )


def level(v):
    k, params = v
    parts = [f"(u{i} + {n})" if n else f"u{i}" for i, n in params]
    if not parts or k > max(n for _, n in params):
        parts.append(str(k))
    return parts[0] if len(parts) == 1 else "(max " + " ".join(parts) + ")"


def at_levels(name, levels):
    return name + ".{" + ", ".join(level(v) for v in levels) + "}" if levels else name


def ordinary_path(t):
    """Return a one-dimensional endpoint pair and its family, or None.

    This only recognizes the boundary syntax. Rendering under a deliberately
    unusable dimension binder separately rejects dependency on that dimension.
    """
    if t.tag != 35 or len(t.args) != 1:
        return None
    body = t.args[0]
    if body.tag != 51 or len(body.args) != 2:
        return None
    family, boundary = body.args
    if boundary.tag != 41 or len(boundary.args) != 4:
        return None
    endpoints = {}
    for face, endpoint in zip(boundary.args[::2], boundary.args[1::2]):
        if face.tag != 24 or len(face.args) != 2:
            return None
        var, end = face.args
        if var.tag != 1:
            var, end = end, var
        if var.tag != 1 or var.value != 0 or end.tag not in (21, 22):
            return None
        if end.tag in endpoints:
            return None
        endpoints[end.tag] = endpoint
    return family, endpoints[21], endpoints[22]


def closed_face(t):
    """Decide only immediately forced propositional faces."""
    if t.tag in (27, 28) and not t.args:
        return t.tag == 27
    if t.tag == 24 and len(t.args) == 2:
        a, b = t.args
        if a == b:
            return True
        if a.tag in (21, 22) and b.tag in (21, 22):
            return False
    if t.tag in (25, 26) and len(t.args) == 2:
        a, b = map(closed_face, t.args)
        absorbing = t.tag == 26
        if a is absorbing or b is absorbing:
            return absorbing
        if a is not None and b is not None:
            return not absorbing
    return None


# std.Logic defines ↔ as a pair of maps, and ∨₁ as the truncation of a sum.
# The Lean propositional shortcuts apply only when BOTH arguments land in Prop.
SORT_LOGIC = {
    LOGIC + ".◌↔◌": ("AnttMaps", "core:bidirectional-maps"),
    LOGIC + ".◌∨₁◌": ("(AnttTrunc (PSum {0} {1}))", "core:truncated-sum"),
}


def propositional_inputs(args, original_names=()):
    return len(args) == 2 and all(isprop(a, original_names) for a in args)


def isprop(t, original_names=()):
    h, args = t.spine()
    while h.tag == 6:
        h, args = h.args[1].spine()
    if ordinary_path(h) is not None:
        return True
    if h.tag == 9 and h.value in (("fst", "snd"), ("0", "1")):
        return all(isprop(a, original_names) for a in h.args)
    if h.tag in (2, 13):
        if h.value in original_names:
            return False
        if h.value in SORT_LOGIC:
            return propositional_inputs(args, original_names)
        return h.value in PROPS
    return False


PROPS = {
    "Prim.⊥",
    "Prim.¬◌",
    "Prim.Path",
    "Prim.IsProp",
    "Prim.IsSet",
    "native.Rat.Dec.T",
    "std.List.Membership.Mem",
    "std.List.Membership.Subset",
    "std.List.Permutation.Perm",
    "std.List.Defs.Sublist",
    "std.List.IsPrefix",
    "std.List.IsSuffix",
    "std.Option.Mem",
    "std.Option.IsSome",
    "std.Option.IsNone",
    PATH + ".◌≡◌",
    PATH + ".Path",
    LOGIC + ".◌≢◌",
    BOOL + ".So",
    BOOL + ".le",
    BOOL + ".lt",
} | {m + ".◌" + op + "◌" for m in (*NATS, INT) for op in ("≤", "<", "∣")} | {
    RAT + ".◌" + op + "◌" for op in ("≤", "<")
}



def path_application_context(body, hole, budget=15000):
    """Abstract the same p@i through applications, constructors and projections."""
    nodes, values, witnesses = [(body, False)], [], []
    while nodes:
        t, done = nodes.pop()
        if not done:
            budget -= 1
            if budget < 0:
                raise Unsupported("expansion limit")
        if done:
            start = len(values) - len(t.args)
            values[start:] = [Term(t.tag, t.value, tuple(values[start:]), t.levels)]
        elif (t.tag == 37 and len(t.args) == 2
              and t.args[1].tag == 1 and t.args[1].value == 0):
            witnesses.append(t.args[0])
            values.append(Term(-1, hole))
        elif t.tag in (8, 11, 15) and t.args:
            nodes.append((t, True))
            nodes.extend((arg, False) for arg in reversed(t.args))
        else:
            # Do not descend under binders or into other core constructs.
            # Their remaining interval uses still fail in the renderer.
            values.append(t)
    if witnesses and all(p == witnesses[0] for p in witnesses):
        return witnesses[0], values[0]
    return None

class Renderer:
    def __init__(self, known=(), kernel_only=(), original_names=()):
        self.original_names = frozenset(original_names)
        self.known = set(known)
        self.local_data = set()
        self.recursive_scope = False
        self.local_eliminators = set()
        self.kernel_only = kernel_only
        self.requires_kernel_reduction = False
        self.interpretations = set()
        self.budget = 15000

    def binders(self, head, ctx, tag):
        binders = []
        while head.tag == tag:
            if binders:
                self.budget -= 1
                if self.budget < 0:
                    raise Unsupported("expansion limit")
            name = f"x{len(ctx)}"
            if tag == 6:
                a, head = head.args
                binders.append(f"({name} : {self.term(a,ctx)})")
            else:
                head, = head.args
                binders.append(name)
            ctx += (name,)
        return binders, head, ctx

    def predicate_type(self, sig, ctx=()):
        if sig.tag == 5:
            return "Prop"
        binders, tail, _ = self.binders(sig, ctx, 6)
        if not binders or tail.tag != 5:
            raise Unsupported("non-predicate type")
        return f"(∀ {' '.join(binders)}, Prop)"

    def discriminate(self, coe, ctx):
        """Replay cc's transport of the empty record along a constructor test.

        Only a constant Unit/empty branch for each constructor qualifies.
        The carrier being tested remains the original datatype, and the
        transported witness in the predicate interpretation is True.intro.
        In particular this does not turn arbitrary universe paths into casts.
        """
        if self.original_names.intersection(("Prim.Unit", "Prim.⊥")):
            raise Unsupported("constructor discrimination requires interpreted branches")
        start, end, line, point = coe.args
        if (start.tag, end.tag) != (21, 22) or line.tag != 31 or len(line.args) != 1 \
                or point != Term(10, ()):
            raise Unsupported("unsupported constructor transport")
        h, args = line.args[0].spine()
        # Number of type parameters, binders in the second constructor case
        # (including recursive hypotheses).
        shape = {
            BOOL + ".Bool": (0, 0),
            OPTION + ".Option": (1, 1),
            LIST + ".List": (1, 3),
            **{name + ".ℕ": (0, 2) for name in NATS},
        }.get(h.value) if h.tag == 14 else None
        if shape is None or len(args) != shape[0] + 4:
            raise Unsupported("unsupported constructor transport")
        motive, first, second, path = args[-4:]
        for _ in range(shape[1]):
            if second.tag != 7:
                raise Unsupported("nonconstant constructor test")
            second, = second.args
        if (motive.tag != 7 or motive.args[0].tag != 5 or
                {first.value, second.value} != {"Prim.Unit", "Prim.⊥"} or
                first.tag not in (2, 13, 16) or second.tag not in (2, 13, 16) or
                path.tag != 37 or len(path.args) != 2 or path.args[1] != Term(1, 0)):
            raise Unsupported("unsupported constructor test")
        hidden = ctx + (None,)
        witness = self.term(path.args[0], hidden)
        rec = self.term(h, hidden)
        params = [self.term(a, hidden) for a in args[:-4]]
        a, b = ("True", "False") if first.value == "Prim.Unit" else ("False", "True")
        if shape[1]:
            b = "(fun " + "_ " * shape[1] + "=> " + b + ")"
        predicate = app(rec, *params, "(fun _ => Prop)", a, b)
        self.interpretations.update(("Prim.Unit", "Prim.⊥", "core:constructor-discrimination"))
        return app("anttTransport", witness, predicate, "True.intro")

    def nat_test(self, t, ctx):
        """Lower nested Nat constructor tests when every leaf is Unit or empty."""
        self.budget -= 1
        if self.budget < 0:
            raise Unsupported("expansion limit")
        if t.tag in (2, 13, 16) and t.value in ("Prim.Unit", "Prim.⊥") and t.value not in self.original_names:
            self.interpretations.add(t.value)
            return "True" if t.value == "Prim.Unit" else "False"
        h, args = t.spine()
        if (h.tag != 14 or h.value != "Prim.Native.Nat.ℕ" or len(args) != 4
                or args[0].tag != 7 or args[0].args[0].tag != 5
                or args[2].tag != 7 or args[2].args[0].tag != 7):
            raise Unsupported("not a natural number discrimination tree")
        _, z, s, n = args
        x = f"x{len(ctx)}"
        # The recursive hypothesis would have changed sorts, so forbid use.
        body = self.nat_test(s.args[0].args[0], ctx + (x, None))
        return app(self.term(h, ctx), "(fun _ => Prop)", self.nat_test(z, ctx),
                   f"(fun {x} _ => {body})", self.term(n, ctx))

    def nat_le_test(self, args, ctx):
        """Recognize the order recursor's unit-valued methods and test motive."""
        m, z, s = args[:3]
        def strip(t, n):
            for _ in range(n):
                if t.tag != 7:
                    raise Unsupported("expected order eliminator lambda")
                t, = t.args
            return t
        for method in (strip(z, 1), strip(s, 4)):
            if method.tag != 2 or method.value != "Prim.tt" or method.value in self.original_names:
                raise Unsupported("expected a unit method")
        names = tuple(f"x{i}" for i in range(len(ctx), len(ctx)+3))
        test = self.nat_test(strip(m, 3), ctx + names)
        self.interpretations.update(("Prim.tt", "core:order-discrimination"))
        return app("natLeRec", f"(fun {' '.join(names)} => {test})",
                   "(fun _ => True.intro)", "(fun _ _ _ _ => True.intro)")

    def term(self, t, ctx=()):
        self.budget -= 1
        if self.budget < 0:
            raise Unsupported("expansion limit")
        h, args = t.spine()

        def emit(a):
            return self.term(a, ctx)

        def at(a, name):
            return self.term(a, ctx + (name,))

        x = f"x{len(ctx)}"
        if h.tag == -1:
            # Internal elaboration node, never admitted by the export reader.
            f = h.value
        elif h.tag == 1:
            if h.value >= len(ctx) or ctx[-1 - h.value] is None:
                raise Unsupported("unsupported dependent field")
            f = ctx[-1 - h.value]
        elif h.tag == 5:
            f = "(Type " + level(h.value) + ")"
        elif h.tag in (6, 7):
            binders, body, scoped = self.binders(h, ctx, h.tag)
            if h.tag == 6:
                f = f"(∀ {' '.join(binders)}, {self.term(body, scoped)})"
            else:
                f = f"(fun {' '.join(binders)} => {self.term(body, scoped)})"
        elif h.tag == 3:
            a, b, c = h.args
            f = f"(let {x} : {emit(a)} := {emit(b)}; {at(c,x)})"
        elif h.tag == 4:
            a, b = h.args
            f = f"({emit(b)} : {emit(a)})"
        elif (path := ordinary_path(h)) is not None:
            pieces = [at(a, None) for a in path]
            f = app("@Eq", *pieces)
            self.interpretations.add("core:path-with-constant-family")
        elif h.tag == 36 and len(h.args) == 1:
            body = h.args[0]
            hole = f"pcong{len(ctx)}"
            if (context := path_application_context(body, hole, self.budget)) is not None:
                path, motive = context
                witness = at(path, None)
                f = app("anttCongrArg", witness, f"(fun {hole} => {at(motive, None)})")
                self.interpretations.add("core:pointwise-path-congruence")
            else:
                # If the body uses its bound dimension at all, this fails closed.
                f = app("Eq.refl", at(body, None))
                self.interpretations.add("core:dimension-independent-path-abstraction")
        elif h.tag == 37 and len(h.args) == 2 and h.args[1].tag in (21, 22):
            endpoint = "0" if h.args[1].tag == 21 else "1"
            f = f"(anttEndpoint%[{endpoint}]({emit(h.args[0])}))"
            self.interpretations.add("core:path-endpoint")
        elif h.tag in (42, 49) and len(h.args) == 4 and h.args[0] == h.args[1]:
            # AnTT H5: an extent with identical endpoints is definitionally
            # its starting term. This is not a general constant-line rule.
            f = emit(h.args[3])
            self.interpretations.add("core:coe-equal-endpoints")
        elif (h.tag == 42 and len(h.args) == 4 and h.args[:2] == (Term(22), Term(21))
              and h.args[2].tag == 31 and len(h.args[2].args) == 1):
            rel, endpoints = h.args[2].args[0].spine()
            if (rel.tag != 13 or rel.value != "Prim.Native.Nat.◌≤◌" or rel.value in self.original_names
                    or len(endpoints) != 2
                    or any(p.tag != 37 or len(p.args) != 2 or p.args[1] != Term(1, 0)
                           for p in endpoints)):
                raise Unsupported("unsupported order transport")
            f = app("natLeBy", *(at(p.args[0], None) for p in endpoints), emit(h.args[3]))
            self.interpretations.update((rel.value, "core:order-transport"))
        elif h.tag == 42 and len(h.args) == 4:
            f = self.discriminate(h, ctx)
        elif h.tag == 43 and len(h.args) >= 4 and h.args[0] == h.args[1]:
            f = emit(h.args[3])
            self.interpretations.add("core:hcom-equal-endpoints")
        elif h.tag == 40 and len(h.args) == 1 and h.args[0].tag == 39:
            t = h.args[0]
            if len(t.args) != 1:
                raise Unsupported("malformed extent introduction")
            f = emit(t.args[0])
            self.interpretations.add("core:extent-beta")
        elif h.tag == 44 and len(h.args) == 4 and h.args[0].tag in (21, 22):
            f = emit(h.args[1 if h.args[0].tag == 21 else 2])
            self.interpretations.add("core:V-at-endpoint")
        elif h.tag == 45 and len(h.args) == 6 and h.args[0].tag in (21, 22):
            f = emit(h.args[4 if h.args[0].tag == 21 else 5])
            self.interpretations.add("core:vin-at-endpoint")
        elif h.tag == 46 and len(h.args) == 5 and h.args[0].tag in (21, 22):
            if h.args[0].tag == 22:
                f = emit(h.args[4])
            else:
                f = app(emit(Term(11, "0", (h.args[3],))), emit(h.args[4]))
            self.interpretations.add("core:vproj-at-endpoint")
        elif h.tag in (47, 48) and len(h.args) >= 4 and h.args[0] == h.args[1]:
            f = emit(h.args[3])
            self.interpretations.add("core:box-cap-at-equal-endpoints")
        elif h.tag == 41:
            live = next((term for face, term in zip(h.args[::2], h.args[1::2])
                         if closed_face(face) is True), None)
            if live is None:
                raise Unsupported("no statically true system face")
            f = emit(live)
            self.interpretations.add("core:system-true-face")
        elif h.tag == 52:
            ext, payload = h.value
            if ext == "nat" and len(payload) <= 256 and not payload.endswith(b"\x00"):
                f = f"({int.from_bytes(payload,'little')} : Nat)"
            elif ext in ("char", "string") and len(payload) <= 65536:
                try:
                    letters = payload.decode("utf-8", errors="strict")
                except UnicodeDecodeError as err:
                    raise Unsupported("noncanonical UTF-8 literal") from err
                chars = [f"(Char.ofNat {ord(c)})" for c in letters]
                if ext == "char" and len(chars) != 1:
                    raise Unsupported("native char has to encode one Unicode scalar")
                f = chars[0] if ext == "char" else "([" + ", ".join(chars) + "] : List Char)"
                self.interpretations.add("native:" + ext)
            else:
                raise Unsupported("unsupported literal")
        elif h.tag == 9 and h.value in (("fst", "snd"), ("0", "1")) and not isprop(h, self.original_names):
            first = emit(h.args[0])
            try:
                second = at(h.args[1], None)
                if any(isprop(a, self.original_names) for a in h.args):
                    # A nondependent proof field is still a Sort-valued
                    # field; Prod only accepts Type-valued arguments.
                    f = f"(PSigma (fun ({x} : {first}) => {second}))"
                else:
                    f = f"(Prod {first} {second})"
            except Unsupported as err:
                if str(err) != "unsupported dependent field":
                    raise
                rel, pieces = h.args[1].spine()
                if (rel.tag == 2 and rel.value in ("Prim.Path", PATH + ".Path", PATH + ".◌≡◌")
                        and rel.value not in self.original_names
                        and len(pieces) == 3 and rel.levels != ((0, ()),)):
                    # A dependent equality can raise the universe of the pair
                    # even though the translated proof itself lives in Prop.
                    self.interpretations.update((rel.value, "core:universe-path-pair"))
                    f = app("AnttPathPair", first, *(
                        f"(fun {x} => {at(piece, x)})" for piece in pieces
                    ))
                else:
                    f = f"(PSigma (fun ({x} : {first}) => {at(h.args[1], x)}))"
        elif h.tag == 10 and h.value in (("fst", "snd"), ("0", "1")):
            # Elaborate against the target pair, And or Iff without copying
            # subterms at each nested introduction.
            a, b = map(emit, h.args)
            f = f"(anttPair%[{a},{b}])"
        elif h.tag == 10:
            if len(set(h.value)) != len(h.value):
                raise Unsupported("repeated fields in record introduction")
            if not h.value:
                f = "(by first | exact {} | exact PUnit.unit)"
            else:
                fields = []
                for n, a in zip(h.value, h.args):
                    value = emit(a)
                    # In a NatStr-like record the order is a Type-valued
                    # relation, while applications outside records use Prop.
                    # Lift only a bare, resolved natural order in that field.
                    if (n == "◌≤◌" and a.tag in (2, 13) and a.value not in self.original_names and
                            a.value in {m + ".◌≤◌" for m in NATS}):
                        self.interpretations.add("core:lifted-nat-order-field")
                        value = "(fun x y : Nat => PLift (x ≤ y))"
                    fields.append((n, value))
                nominal = "({ " + ", ".join(f"{field_ident(n)} := {a}" for n,a in fields) + " })"
                labelled = ", ".join(f'("{ident(n)}", {a})' for n,a in fields)
                f = f"(anttRow%[{nominal}; {labelled}])"
        elif h.tag == 11:
            target, projection = emit(h.args[0]), field_ident(h.value)
            f = f"(anttProj%[{projection},{ident(h.value)}]({target}))"
        elif h.tag == 9 and isprop(h, self.original_names):
            fields = [self.term(a, ctx + (None,) * i) for i, a in enumerate(h.args)]
            f = "(" + " ∧ ".join(fields) + ")"
        elif h.tag == 9:
            if len(set(h.value)) != len(h.value):
                raise Unsupported("repeated names in record type")
            def row(i):
                if i == len(h.value):
                    return "PUnit.{1}"
                bound = tuple(f"x{len(ctx)+k}" for k in range(i))
                ty = self.term(h.args[i], ctx + bound)
                q = f"x{len(ctx)+i}"
                return f'(RowCell "{ident(h.value[i])}" {ty} (fun {q} => {row(i+1)}))'
            f = row(0)
        elif h.tag in (2, 13, 16):
            name = h.value
            if name in self.local_data:
                # Lean treats these names as locals during the inductive.
                # Recursive use is at the declaration's universes by the
                # checked point-signature discipline.
                f = ident(name) if self.recursive_scope else at_levels(ident(name), h.levels)
            elif name in self.original_names and name not in self.known:
                raise Unsupported("original declaration unavailable: " + name)
            elif (name in ("Prim.Unit", "Prim.tt") and len(h.levels) == 1
                  and name not in self.original_names):
                k, offsets = h.levels[0]
                lift = (k + 1, tuple((i, offset + 1) for i, offset in offsets))
                f = at_levels("PUnit" if name == "Prim.Unit" else "PUnit.unit", (lift,))
                self.interpretations.add(name)
            elif (name in linear.CERTIFICATES and name not in self.original_names
                  and len(args) == (6 if name.endswith(".follows") else 3)):
                f = linear.certificate(self, name, args, ctx)
                args = ()
            elif name in OPS and name not in self.original_names:
                self.interpretations.add(name)
                fmt = OPS[name]
                if name in SORT_LOGIC and not propositional_inputs(args, self.original_names):
                    fmt, key = SORT_LOGIC[name]
                    self.interpretations.add(key)
                arity = 1 + max(map(int, re.findall(r"{([0-9]+)}", fmt)), default=-1)
                rendered = [emit(a) for a in args[:arity]]
                if len(rendered) < arity:
                    missing = [f"peta{len(ctx)}_{i}" for i in range(len(rendered), arity)]
                    f = f"(fun {' '.join(missing)} => {fmt.format(*rendered, *missing)})"
                else:
                    f = fmt.format(*rendered)
                args = args[arity:]
            elif name in self.known:
                f = at_levels(ident(name), h.levels)
                if name in self.kernel_only:
                    self.requires_kernel_reduction = True
            else:
                raise Unsupported("unmapped " + name)
        elif h.tag == 15:
            family, ctor = h.value
            if (family in self.original_names and family not in self.known
                    and family not in self.local_data):
                raise Unsupported("original constructor family unavailable: " + family)
            if (family in self.local_data or family in self.original_names
                    or (family in self.known and family not in OPS)):
                return app(
                    ident(family) + "." + ident(ctor), *(emit(a) for a in h.args + args)
                )
            ctor = ctor.split(".")[-1]
            if family in {m + ".ℕ" for m in NATS} and ctor in ("zero", "suc"):
                f = "Nat.zero" if ctor == "zero" else "Nat.succ"
            elif family == "Prim.Native.Nat.Ordering" and ctor in ("lt", "eq", "gt"):
                f = "Ordering." + ctor
                self.interpretations.add(family)
            elif family == "Prim.Native.Nat.◌≤◌" and ctor in ("zero-le", "suc-le-suc"):
                f = "Nat.zero_le" if ctor == "zero-le" else "@Nat.succ_le_succ"
                self.interpretations.add(family)
            elif family == LOGIC + ".◌⊎◌" and ctor in ("inl", "inr"):
                f = "PSum." + ctor
                self.interpretations.add(family)
            elif family == "Prim.Dec" and ctor in ("yes", "no"):
                f = "AnttDec." + ctor
                self.interpretations.add(family)
            elif family == BOOL + ".Bool" and ctor in ("true", "false"):
                f = ctor
            elif family == OPTION + ".Option" and ctor in ("none", "some"):
                f = ctor
            elif family in (LIST + ".List", TEXT + ".String") and ctor in ("[]", "◌∷◌"):
                f = "List.nil" if ctor == "[]" else "List.cons"
                self.interpretations.add(family)
            else:
                raise Unsupported("constructor " + str(h.value))
            self.interpretations.add(family)
            args = h.args + args
        elif h.tag == 14:
            f = {
                "Prim.Dec": "@antDecRec",
                "Prim.⊥": "@False.rec",
                "Prim.Native.Nat.Ordering": "@orderingRec",
                "Prim.Native.Nat.◌≤◌": "natLeRec",
                LOGIC + ".◌⊎◌": "@psumRec",
                BOOL + ".Bool": "@boolRec",
                LIST + ".List": "@listRec",
                OPTION + ".Option": "@optRec",
                **{m + ".ℕ": "@Nat.rec" for m in NATS},
            }.get(h.value)
            if h.value == TEXT + ".String":
                f = "(@listRec Char)"
            if h.value in self.original_names:
                f = None
            elif h.value == "Prim.Native.Nat.◌≤◌" and len(args) >= 3:
                try:
                    f = self.nat_le_test(args, ctx)
                    args = args[3:]
                except Unsupported:
                    # A regular Prop-valued motive needs no lowering.
                    pass
            if f:
                self.interpretations.add(h.value)
            if not f and h.value in self.local_eliminators:
                f = "@" + at_levels(ident(h.value) + "_elim", h.levels)
                self.requires_kernel_reduction = True
            if not f:
                raise Unsupported("eliminator " + h.value)
        else:
            raise Unsupported("unsupported core tag " + str(h.tag))
        return app(f, *(emit(a) for a in args))


def theorem_proof(name, ty, sig):
    # Hints are guesses. Lean checks the complete type for every suggestion.
    short = name.rsplit(".", 1)[-1].replace("-", "_")
    for src, dst in [
        ("bit_and", "and"),
        ("bit_or", "or"),
        ("bit_xor", "xor"),
        ("test_bit", "testBit"),
        ("shift_left", "shiftLeft"),
        ("shift_right", "shiftRight"),
        ("get_elem", "getElem"),
        ("get_or", "getD"),
        ("get_last", "getLast"),
        ("of_fn", "ofFn"),
        ("suc_", "succ_"),
    ]:
        short = short.replace(src, dst)
    if short.endswith("_suc"):
        short += "c"
    ns = next((s for s in ("Bool", "List", "Option", "Int") if "." + s + "." in name), "Nat")
    options = ["rfl", "(intros; rfl)"]
    if (
        short.isascii()
        and short.replace("_", "").replace("?", "").replace("'", "").isalnum()
        and short[0].isalpha()
    ):
        options += [
            f"exact @{ns}.{short}",
            f"(intros; apply {ns}.{short} <;> assumption)",
        ]
    options.extend(
        [
            "(intros; omega)",
            "(intros; infer_instance)",
            "(intros; simp_all)",
            "(intros; simp_all <;> omega)",
            "(intros; simp_all [Nat.add_comm, Nat.mul_comm, Nat.add_assoc, Nat.mul_assoc, Nat.left_distrib, Nat.right_distrib])",
            "(intros; solve | constructor <;> intros <;> omega)",
        ]
    )
    domains, _ = split(sig)
    bs = [
        i
        for i, t in enumerate(domains)
        if t.tag in (2, 13) and t.value == BOOL + ".Bool"
    ]
    if 0 < len(bs) <= 4:
        intro = "intro " + " ".join(f"v{i}" for i in range(len(domains)))
        cases = " <;> ".join(f"cases v{i}" for i in bs)
        options.append("(" + intro + "; " + cases + " <;> simp_all)")
    return "by\n  first\n" + "".join("  | (solve | " + p + ")\n" for p in options)


def translate(e, names, lean="lean", timeout=180, reprove=True, *, original_names=()):
    """Use the exported declarations for original_names, even when mappings exist.

    For those names refuse replacement proofs, missing dependencies and absent
    eliminators. This choice is local to the translation, not a registry edit.
    """
    original_names = frozenset(original_names)
    if original_names:
        names = tuple(names)
        missing = original_names.difference(names)
        if missing:
            raise ValueError("originals outside translation selection: " + str(sorted(missing)))
    rows = []
    results = []
    known = set()
    eliminators = set()
    kernel_only = set()
    fallback = {}
    for name in names:
        item = e.items[name]
        result = dict(name=name, digests=item.digests(), status="unsupported")
        results.append(result)
        try:
            if e.assumptions[name]:
                raise Unsupported(
                    "depends on assumptions: " + str(sorted(e.assumptions[name]))
                )
            if item.kind in (2, 3):
                lname = ident(name)
                kind = "inductive" if item.kind == 2 else "structure"
                data_renderer = Renderer(known, kernel_only, original_names)
                generated = declaration(item, data_renderer)
                if original_names.intersection(data_renderer.interpretations):
                    raise Unsupported("interpretation conflicts with an original declaration")
                if data_renderer.interpretations:
                    result["set_level_interpretations"] = sorted(data_renderer.interpretations)
                others = tuple(ident(family) for family in generated.families[1:])
                rows.append(Candidate(lname, generated.code, kind, others))
                records = []
                for family, elim_name, code in generated.eliminators:
                    rows.append(Candidate(elim_name, code, "eliminator"))
                    records.append(dict(family=family, lean=elim_name))
                    eliminators.add(family)
                if generated.computations:
                    result["iota_rules"] = []
                    for ctor, law, code in generated.computations:
                        rows.append(Candidate(law, code, "iota_rule"))
                        result["iota_rules"].append(dict(constructor=ctor, lean=law))
                if records:
                    result["eliminators"] = records
                    result["eliminator"] = records[0]["lean"]
                result.update(lean=lname, status=kind, families=generated.families)
                known.update(generated.families)
                continue
            if item.form == "antt symbol iface":
                raise Unsupported("not an ordinary definition")
            sig = item.signature()
            unseal = 0
            original = item
            if item.form == "antt sealed iface":
                if sig.tag != 38 or len(sig.args) != 3:
                    raise Unsupported("unexpected seal")
                sig, guard, body = sig.args
                body, conditions = body.spine()
                if any(c.tag != 30 or c.args for c in conditions):
                    raise Unsupported("unexpected side condition")
                unseal = len(conditions)
                if (
                    guard.tag != 53
                    or body.tag != 2
                    or body.value != name + ".@unfolding"
                    or body.value not in original.mentions
                ):
                    raise Unsupported("unrecognized unfolding reference")
                item = e.items[body.value]
                unfolding = item.signature()
                for _ in conditions:
                    if unfolding.tag != 6 or unfolding.args[0].tag != 29:
                        raise Unsupported("missing unfolding guard")
                    unfolding = unfolding.args[1]
                if (
                    item.form != "antt def iface"
                    or item.arity != original.arity
                    or unfolding != sig
                ):
                    raise Unsupported("unfolding type mismatch")
                result["unfolding"] = item.digests()

            def read_body():
                t = item.body()
                for _ in range(unseal):
                    if t.tag != 34 or len(t.args) != 2:
                        raise Unsupported("unexpected guarded body")
                    t = t.args[1]
                return t

            r = Renderer(known, kernel_only, original_names)
            r.local_eliminators = eliminators
            ty = r.term(sig)
            lname = ident(name)
            decl = lname
            if item.arity:
                decl += ".{" + ",".join(f"u{i}" for i in range(item.arity)) + "}"
            result["lean"] = lname
            result["type"] = ty
            if isprop(sig, original_names):
                try:
                    if item.form != "antt def iface":
                        raise Unsupported("proof body unavailable")
                    val = r.term(read_body())
                    kind = "proof_term"
                except (Unsupported, RecursionError):
                    if not reprove or name in original_names:
                        raise
                    val, kind = theorem_proof(name, ty, sig), "reproved"
                else:
                    if reprove and name not in original_names:
                        proof = theorem_proof(name, ty, sig)
                        fallback[lname] = Candidate(
                            lname, f"theorem {decl} : {ty} := {proof}", "reproved"
                        )
                command = "theorem"
            else:
                if item.form != "antt def iface":
                    raise Unsupported("opaque body")
                body = read_body()
                t, u = sig, body
                while t.tag == 6 and u.tag == 7:
                    t, u = t.args[1], u.args[0]
                if t.tag == 5 and isprop(u, original_names):
                    ty = r.predicate_type(sig)
                    result["type"] = ty
                val = r.term(body)
                kind = "definition"
                command = "def"
                if r.requires_kernel_reduction:
                    command = "noncomputable def"
                    result["evaluation"] = "kernel_only"
                    kernel_only.add(name)
            if original_names.intersection(r.interpretations):
                raise Unsupported("interpretation conflicts with an original declaration")
            rows.append(Candidate(lname, f"{command} {decl} : {ty} := {val}", kind))
            known.add(name)
            result["status"] = kind
            if r.interpretations:
                result["set_level_interpretations"] = sorted(r.interpretations)
        except (Unsupported, RecursionError) as ex:
            result["reason"] = str(ex)
    source, deps, fail = screen(rows, lean, timeout)
    retry = fail.keys() & fallback.keys()
    if retry:
        original = {c.name: c for c in rows if c.name in retry}
        rows = [fallback[c.name] if c.name in retry else c for c in rows]
        source, deps, fail = screen(rows, lean, timeout)

        # A batch may reject an otherwise correct source term because a referenced
        # declaration failed earlier in that batch. Once replacements have made
        # those declarations available, give rejected replacements their own
        # original bodies back. Keep even the successful first set of replacements
        # intact, and adopt this retry only if it loses no accepted declaration.
        restore = fail.keys() & original.keys()
        if restore:
            restored = [original[c.name] if c.name in restore else c for c in rows]
            new_source, new_deps, new_fail = screen(restored, lean, timeout)
            if new_fail.keys() <= fail.keys():
                source, deps, fail = new_source, new_deps, new_fail
                retry -= restore - fail.keys()
        for result in results:
            if result.get("lean") in retry:
                result["status"] = "reproved"
    for result in results:
        if result["status"] != "unsupported":
            n = result["lean"]
            if n in fail:
                result.update(status="lean_failed", reason=fail[n])
            else:
                result["axioms"] = deps["Antt." + n]
                if len(result.get("families", ())) > 1:
                    result["family_axioms"] = {
                        family: deps["Antt." + ident(family)] for family in result["families"]
                    }
            for record in result.get("eliminators", ()):
                el = record["lean"]
                if el in fail:
                    record.update(status="lean_failed", reason=fail[el])
                else:
                    record.update(status="definition", axioms=deps["Antt." + el])
            for rule in result.get("iota_rules", ()):
                name = rule["lean"]
                if name in fail:
                    rule.update(status="lean_failed", reason=fail[name])
                else:
                    rule.update(status="proof_term", axioms=deps["Antt." + name])
            if result.get("eliminators"):
                first = result["eliminators"][0]
                for key in ("status", "reason", "axioms"):
                    if key in first:
                        result["eliminator_" + key] = first[key]
    return source, results
