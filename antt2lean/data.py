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
        elim_type = r.root()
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
    methods = []
    for k in range(r.u32()):
        ctor, sort, dims = r.string(), r.u32(), r.u32()
        if dims or sort:
            raise Unsupported("higher or mutual constructor")
        ty = r.root()
        for _, a in params:
            if ty.tag != 6 or ty.args[0] != a:
                raise Invalid("constructor parameter mismatch")
            ty = ty.args[1]
        lines.append(f"  | {ident(ctor)} : {renderer.term(ty,context)}")
        r.root()  # the source constructor function
        r.root()  # left side of the source computation rule
        rhs = r.root()
        fields, _ = split(ty)
        # AnTT interleaves each recursive field with its hypothesis; Lean
        # puts all the fields first. Read the actual source method invocation.
        method, args = rhs.spine()
        count = len(fields)
        if method.tag != 1 or set(
            a.value for a in args if a.tag == 1 and a.value < count
        ) != set(range(count)):
            raise Unsupported("unexpected point constructor computation rule")
        field_args = [a.value for a in args if a.tag == 1 and a.value < count]
        if field_args != list(reversed(range(count))):
            raise Unsupported("point constructor fields reordered or repeated")
        fields_then_hyps = [f"a{i}" for i in range(count)] + [
            f"h{i}" for i in range(len(args) - count)
        ]
        order = iter(fields_then_hyps[count:])
        interleaved = [
            f"a{count - 1 - a.value}" if a.tag == 1 and a.value < count else next(order)
            for a in args
        ]
        old_method = f"x{len(params) + 1 + k}"
        methods.append(
            f"(fun {' '.join(fields_then_hyps)} => ({old_method} {' '.join(interleaved)}))"
            if interleaved else old_method
        )
    r.done()
    # Declare a wrapper with exactly the source eliminator's type. The kernel
    # checks the adapters against Lean's actual dependent recursor.
    elim_domains, _ = split(elim_type)
    shared = len(params) + 1 + len(methods)
    if len(elim_domains) != shared + indices + 1:
        raise Unsupported("unexpected eliminator telescope")
    universes = ".{" + ",".join(f"u{i}" for i in range(arity + 1)) + "}"
    binders = [f"x{i}" for i in range(len(elim_domains))]
    supplied = binders[: len(params) + 1] + methods + binders[shared:]
    lines.append(
        f"noncomputable def {name}_elim{universes} : {renderer.term(elim_type)} := "
        f"fun {' '.join(binders)} => (@{name}.rec {' '.join(supplied)})"
    )
    return "\n".join(lines)
