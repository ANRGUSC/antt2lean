"""Recover first-order inductive families and records from hashed signatures."""

from .export import Reader, Invalid


def split(t):
    domains = []
    while t.tag == 6:
        domains.append(t.args[0])
        t = t.args[1]
    return domains, t


def declaration(item, renderer):
    from .translate import level, ident, Unsupported

    r = Reader(item.messages[0])
    r.string()
    if item.kind == 3:
        r.string()
    arity = r.u32()
    u = level(r.level())

    def telescope():
        return [(r.string(), r.root()) for _ in range(r.u32())]

    if item.kind == 3:
        formation = r.root()
        params = telescope()
        fields = telescope()
        r.done()
        domains, end = split(formation)
        if domains != [t for _, t in params] or end.tag != 5:
            raise Invalid("record formation mismatch")
    else:
        if r.u32() != 1:
            raise Unsupported("mutual inductive")
        if r.string() != item.name:
            raise Invalid("data identity")
        indices = r.u32()
        formation = r.root()
        r.root()  # derived eliminator type, Lean derives its own
        domains, end = split(formation)
        if end.tag != 5 or indices > len(domains):
            raise Invalid("data formation mismatch")
        params = [(None, t) for t in domains[: len(domains) - indices]]
    univs = ".{" + ",".join(f"u{i}" for i in range(arity)) + "}" if arity else ""
    name = ident(item.name)
    context = ()
    binders = []
    for _, domain in params:
        x = "x" + str(len(context))
        binders.append(f"({x} : {renderer.term(domain, context)})")
        context += (x,)
        formation = formation.args[1]
    head = " ".join([name + univs, *binders])
    if item.kind == 3:
        lines = [f"structure {head} : Type {u} where"]
        for field, ty in fields:
            lines.append(f"  {ident(field)} : {renderer.term(ty,context)}")
            context += (ident(field),)
        return "\n".join(lines)
    lines = [f"inductive {head} : {renderer.term(formation,context)} where"]
    renderer.local_data.add(item.name)
    for _ in range(r.u32()):
        ctor, sort, dims = r.string(), r.u32(), r.u32()
        if dims or sort:
            raise Unsupported("higher or mutual constructor")
        ty = r.root()
        for _, a in params:
            if ty.tag != 6 or ty.args[0] != a:
                raise Invalid("constructor parameter mismatch")
            ty = ty.args[1]
        lines.append(f"  | {ident(ctor)} : {renderer.term(ty,context)}")
        r.root()
        r.root()
        r.root()
    r.done()
    return "\n".join(lines)
