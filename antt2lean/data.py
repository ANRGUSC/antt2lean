"""Recover ordinary inductive families and records from hashed signatures."""

from dataclasses import dataclass

from .export import Reader, Invalid, Term


def split(t):
    domains = []
    while t.tag == 6:
        domains.append(t.args[0])
        t = t.args[1]
    return domains, t


@dataclass(frozen=True)
class Generated:
    code: str
    families: tuple
    eliminators: tuple = ()
    computations: tuple = ()
    direct_recursor: bool = False
    recursor_parameters: int = 0


def declaration(item, renderer):
    from .translate import level, ident, field_ident, Unsupported

    r = Reader(item.messages[0])
    r.string()
    if item.kind == 3:
        r.string()
    arity = r.u32()
    u = level(r.level())
    univs = ".{" + ",".join(f"u{i}" for i in range(arity)) + "}" if arity else ""

    def telescope():
        return [(r.string(), r.root()) for _ in range(r.u32())]

    def bind_parameters(params):
        return [
            f"({x} : {renderer.term(domain, tuple(f'x{j}' for j in range(i)))})"
            for i, domain in enumerate(params) for x in (f"x{i}",)
        ]

    if item.kind == 3:
        formation = r.root()
        params = telescope()
        fields = telescope()
        r.done()
        domains, end = split(formation)
        if domains != [t for _, t in params] or end.tag != 5:
            raise Invalid("record formation mismatch")
        head = " ".join([ident(item.name) + univs, *bind_parameters(domains)])
        lines = [f"structure {head} : Type {u} where"]
        context = tuple(f"x{i}" for i in range(len(params)))
        f_names = [field_ident(field) for field, _ in fields]
        if len(set(f_names)) != len(f_names):
            raise Unsupported("colliding field names require a record-specific adapter")
        for fname, (_, ty) in zip(f_names, fields):
            lines.append(f"  {fname} : {renderer.term(ty, context)}")
            context += (fname,)
        return Generated("\n".join(lines), (item.name,))

    ns = r.u32()
    if not ns:
        raise Invalid("empty data declaration")
    params = None
    sorts = []
    for _ in range(ns):
        name, indices, formation, elim_type = r.string(), r.u32(), r.root(), r.root()
        domains, end = split(formation)
        if end.tag != 5 or indices > len(domains):
            raise Invalid("data formation mismatch")
        ps = domains[: len(domains) - indices]
        if params is not None and ps != params:
            raise Invalid("mutual family parameter mismatch")
        params = ps
        for _ in ps:
            formation = formation.args[1]
        sorts.append((name, indices, formation, elim_type))
    families = tuple(name for name, _, _, _ in sorts)
    if families[0] != item.name or len(set(families)) != ns:
        raise Invalid("data identity")
    renderer.local_data.update(families)
    renderer.recursive_scope = True
    context = tuple(f"x{i}" for i in range(len(params)))
    headers = []
    cases, method_rows = [[] for _ in sorts], [[] for _ in sorts]
    for name, _, formation, _ in sorts:
        head = " ".join([ident(name) + univs, *bind_parameters(params)])
        headers.append(f"inductive {head} : {renderer.term(formation, context)} where")
    nc = r.u32()
    rules = []
    # For a single family the Lean recursor
    # has the same argument order precisely when no method needs a shuffle.
    direct_recursor = ns == 1
    for k in range(nc):
        ctor, sort, dims = r.string(), r.u32(), r.u32()
        if sort >= ns:
            raise Invalid("constructor sort is out of range")
        if dims:
            raise Unsupported("higher constructor")
        ty = r.root()
        for a in params:
            if ty.tag != 6 or ty.args[0] != a:
                raise Invalid("constructor parameter mismatch")
            ty = ty.args[1]
        cases[sort].append(f"  | {ident(ctor)} : {renderer.term(ty, context)}")
        r.root()  # source constructor function
        lhs, rhs = r.root(), r.root()
        fields, _ = split(ty)
        rules.append((ctor, fields, lhs, rhs))
        # AnTT interleaves each recursive field with its hypothesis. Lean
        # puts all the fields first. AnTT also interleaves constructors
        # across mutually recursive families; Lean groups them by sort.
        method, args = rhs.spine()
        n = len(fields)
        expected = nc - 1 - k + ns + n
        if method.tag != 1 or method.value != expected:
            raise Invalid("point computation rule selects another method")
        field_args = [a.value for a in args if a.tag == 1 and a.value < n]
        if field_args != list(reversed(range(n))):
            raise Invalid("point constructor fields reordered or repeated")
        fs = [f"a{i}" for i in range(n)]
        hs = [f"h{i}" for i in range(len(args) - n)]
        order = iter(hs)
        interleaved = [
            fs[n - 1 - a.value] if a.tag == 1 and a.value < n else next(order)
            for a in args
        ]
        direct_recursor &= interleaved == fs + hs
        old_method = f"x{len(params) + ns + k}"
        method_rows[sort].append(
            f"(fun {' '.join(fs + hs)} => ({old_method} {' '.join(interleaved)}))"
            if interleaved else old_method
        )
    r.done()
    renderer.recursive_scope = False
    methods = [method for row in method_rows for method in row]
    lines = [line for head, rows in zip(headers, cases) for line in (head, *rows)]
    if ns > 1:
        lines = ["mutual", *("  " + line for line in lines), "end"]

    # The source type checks each reorder against the generated dependent Lean
    # recursor. Each wrapper is a separate candidate so definitional coverage
    # and eliminator coverage cannot be conflated.
    shared = len(params) + ns + nc
    universes = ".{" + ",".join(f"u{i}" for i in range(arity + 1)) + "}"
    adapters = []
    for name, indices, _, elim_type in sorts:
        elim_domains, _ = split(elim_type)
        if len(elim_domains) != shared + indices + 1:
            raise Invalid("unexpected eliminator telescope")
        bs = [f"x{i}" for i in range(len(elim_domains))]
        supplied = bs[: len(params) + ns] + methods + bs[shared:]
        lean_name = ident(name) + "_elim"
        adapters.append((name, lean_name,
            f"noncomputable def {lean_name}{universes} : {renderer.term(elim_type)} := "
            f"fun {' '.join(bs)} => (@{ident(name)}.rec {' '.join(supplied)})"
        ))
        # In arithmetic proofs the same interleaved methods may target
        # Prop. Reuse the checked argument permutation and telescope, changing
        # only the codomain of the motive. Each use is checked inline.
        if (name.startswith("Prim.Native.Nat.Arith.") and ns == 1
                and not indices and arity == 0 and name not in renderer.original_names):
            m = elim_domains[len(params)]
            if m.tag == 6 and m.args[1] == Term(5, (0, ((0, 0),))):
                domains = list(elim_domains)
                domains[len(params)] = Term(6, args=(m.args[0], Term(-1, "Prop")))
                annotation = split(elim_type)[1]
                for dom in reversed(domains):
                    annotation = Term(6, args=(dom, annotation))
                renderer.prop_adapters[name] = (len(params),
                    f"((fun {' '.join(bs)} => (@{ident(name)}.rec.{{0}} {' '.join(supplied)}))"
                    f" : {renderer.term(annotation)})")
    # Replay the *exported* source point computation rules as Lean
    # definitional equalities, not generated examples with chosen numerals.
    # The exported rule scopes one local E for each shared partial eliminator.
    shared_types = split(sorts[0][3])[0][:shared]
    shared_ctx = tuple(f"x{i}" for i in range(shared))
    shared_binders = [
        f"({x} : {renderer.term(ty, shared_ctx[:i])})"
        for i, (x, ty) in enumerate(zip(shared_ctx, shared_types))
    ]
    e_ctx = tuple(f"e{i}" for i in range(ns))
    e_lets = " ".join(
        f"let {e} := (@{en}{universes} {' '.join(shared_ctx)});"
        for e, (_, en, _) in zip(e_ctx, adapters)
    )
    computations = []
    for k, (ctor, fields, lhs, rhs) in enumerate(rules):
        f_ctx = tuple(f"a{i}" for i in range(len(fields)))
        fs = [f"({x} : {renderer.term(ty, context + f_ctx[:i])})"
              for i, (x, ty) in enumerate(zip(f_ctx, fields))]
        ctx = shared_ctx + e_ctx + f_ctx
        l, rr = renderer.term(lhs, ctx), renderer.term(rhs, ctx)
        rule_name = ident(item.name) + f"_iota{k}"
        proof = (
            f"theorem {rule_name}{universes} {' '.join(shared_binders + fs)} : "
            f"({e_lets} {l} = {rr}) := rfl"
        )
        computations.append((ctor, rule_name, proof))
    return Generated("\n".join(lines), families, tuple(adapters), tuple(computations),
                     direct_recursor, len(params))
