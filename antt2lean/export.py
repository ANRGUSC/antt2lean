"""Read AnTT's stored items 2 format. See upstream docs/export-format.md.

Digest validation detects damaged messages. Names, admissions, dependencies
and the pairing of messages are supplied by the exporter and remain trusted.
Only definition interfaces/bodies requested by clients are decoded as terms.
"""

from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from struct import unpack_from


class Invalid(ValueError):
    pass


@dataclass(frozen=True, slots=True)
class Term:
    tag: int
    value: object = None
    args: tuple = ()
    levels: tuple = ()

    def spine(self):
        head, args = self, []
        while head.tag == 8:
            head, arg = head.args
            args.append(arg)
        return head, tuple(reversed(args))

    def show(self, depth=20):
        if not depth:
            return "…"
        head, args = self.spine()
        if args:
            return "(" + " ".join(a.show(depth - 1) for a in (head, *args)) + ")"
        label = {
            1: "v",
            2: "",
            3: "let",
            4: "the",
            5: "T",
            6: "Π",
            7: "λ",
            9: "fields",
            10: "tuple",
            11: "proj",
            13: "",
            14: "elim:",
            15: "",
            16: "",
            52: "lit:",
        }.get(self.tag, str(self.tag) + ":")
        if self.value is not None:
            label += str(self.value)
        if not self.args:
            return label
        return "(" + label + " " + " ".join(a.show(depth - 1) for a in self.args) + ")"


class Reader:
    def __init__(self, data):
        self.data = memoryview(data)
        self.pos = 0

    def take(self, n):
        pos = self.pos
        if n > len(self.data) - pos:
            raise Invalid(f"truncated at byte {pos}")
        self.pos += n
        return self.data[pos : self.pos]

    def byte(self):
        return self.take(1)[0]

    def u32(self):
        return unpack_from("<I", self.take(4))[0]

    def u64(self):
        return unpack_from("<Q", self.take(8))[0]

    def blob(self):
        return self.take(self.u64())

    def string(self):
        return bytes(self.blob()).decode()

    def level(self):
        return (self.u64(), tuple((self.u32(), self.u64()) for _ in range(self.u32())))

    def done(self):
        if self.pos != len(self.data):
            raise Invalid(f"trailing bytes at {self.pos}")

    def root(self):
        # Back-references point to completed nodes. An explicit stack is
        # important here: checked compiler types are often deeply nested,
        # and the on-disk grammar has no Python recursion limit.
        nodes = []
        pending = []
        fixed = {3: 3, 4: 2, 6: 2, 7: 1, 8: 2, 11: 1}
        while True:
            if pending and pending[-1][1] in (9, 10):
                pending[-1][6].append(self.string())
            tag = self.byte()
            if tag == 0:
                i = self.u32()
                if i >= len(nodes) or nodes[i] is None:
                    raise Invalid("forward/cyclic back-reference")
                result = nodes[i]
            else:
                idx = len(nodes)
                nodes.append(None)
                value, levels, count = None, (), 0
                if tag == 1:
                    value = self.u32()
                elif tag in (2, 13, 14, 16, 17):
                    value = self.string()
                    if tag == 17:
                        value = (value, self.string())
                    levels = tuple(self.level() for _ in range(self.u32()))
                elif tag == 5:
                    value = self.level()
                elif tag in fixed:
                    count = fixed[tag]
                elif tag in (9, 10):
                    count = self.u32()
                    value = ()
                elif tag == 15:
                    value = (self.string(), self.string())
                    count = self.u32()
                elif tag == 52:
                    value = (self.string(), bytes(self.blob()))
                elif tag == 53:
                    value = self.string()
                elif 20 <= tag <= 51 or tag == 54:
                    count = self.u32()
                else:
                    raise Invalid(f"unknown term tag {tag}")
                if count:
                    pending.append((idx, tag, value, levels, count, [], []))
                    continue
                result = nodes[idx] = Term(tag, value, (), levels)
            while pending:
                idx, tag, value, levels, count, children, labels = pending[-1]
                children.append(result)
                if len(children) < count:
                    break
                pending.pop()
                if tag == 11:
                    value = self.string()
                elif tag in (9, 10):
                    value = tuple(labels)
                result = nodes[idx] = Term(tag, value, tuple(children), levels)
            else:
                if self.byte() != 255:
                    raise Invalid("missing term terminator")
                return result


@dataclass(slots=True)
class Item:
    name: str
    kind: int
    admission: int
    form: str
    arity: int
    messages: tuple
    mentions: tuple

    def signature(self):
        if self.kind != 1 or self.form == "antt symbol iface":
            raise Invalid("expected a definition")
        r = Reader(self.messages[0])
        r.string()
        r.u32()
        t = r.root()
        r.done()
        return t

    def body(self):
        if self.kind != 1:
            raise Invalid("expected a definition")
        r = Reader(self.messages[1])
        if r.string() != "antt def body":
            raise Invalid("body unavailable")
        t = r.root()
        r.done()
        return t

    def digests(self):
        return [sha256(m).hexdigest() for m in self.messages]


class Export:
    def __init__(self, data):
        self.digest = sha256(data).hexdigest()
        r = Reader(data)
        if r.string() != "antt stored items 2":
            raise Invalid("expected a whole AnTT stored items 2 export")
        self.build, self.session, self.clean = r.string(), r.string(), r.byte()
        if self.clean not in (0, 1):
            raise Invalid("bad trust flag")
        self.items = {}
        self.assumptions = {}
        names = []
        for index in range(r.u32()):
            kind, name, number, admission = r.byte(), r.string(), r.u32(), r.byte()
            if (
                number != index
                or kind not in (1, 2, 3)
                or admission not in (1, 2, 3)
                or name in self.items
            ):
                raise Invalid(f"invalid item {name!r} at {index}")
            messages = []
            for _ in range(2 if kind == 1 else 1):
                digest, body = r.take(32), r.blob()
                if sha256(body).digest() != digest:
                    raise Invalid(f"digest mismatch for {name}")
                messages.append(body)
            m = Reader(messages[0])
            form = m.string()
            if kind == 1:
                body_form = Reader(messages[1]).string()
                expected = {
                    "antt sealed iface": "antt def sealed",
                    "antt symbol iface": "antt def symbol",
                    "antt def iface": (
                        "antt def assumed" if admission == 2 else "antt def body"
                    ),
                }
                if expected.get(form) != body_form or (
                    admission == 2 and form != "antt def iface"
                ):
                    raise Invalid(f"interface/body mismatch for {name}")
            elif (
                form != ("antt data decl" if kind == 2 else "antt record decl")
                or admission == 2
            ):
                raise Invalid(f"bad declaration for {name}")
            if kind == 3 and m.string() != name:
                raise Invalid("record identity")
            arity = m.u32()
            extra = Reader(r.blob())
            if extra.u32() != arity:
                raise Invalid("level arity")
            for _ in range(arity):
                extra.string()
            deps = tuple(extra.u32() for _ in range(extra.u32()))
            if any(i >= index for i in deps) or len(set(deps)) != len(deps):
                raise Invalid(f"bad dependencies for {name}")
            if kind != 2:
                extra.done()
            mentions = tuple(names[i] for i in deps)
            self.items[name] = Item(
                name, kind, admission, form, arity, tuple(messages), mentions
            )
            uses = set() if admission == 1 else {name}
            for dep in mentions:
                uses.update(self.assumptions[dep])
            self.assumptions[name] = frozenset(uses)
            names.append(name)
        r.done()

    @classmethod
    def read(cls, path):
        return cls(Path(path).read_bytes())
