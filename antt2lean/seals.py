"""Validate the pinned elaborator's single-owner seal, symbol and unfolding triples.

A symbol is a cofibration variable. It has a bound but no term body. Identical
symbol messages can have different owners. The trusted export supplies the names
and dependency graph; callers must pin them as well as both message digests.
Mutual blocks, arbitrary core names and non-canonical bounds are out of scope.
"""
from dataclasses import dataclass

from .export import Invalid, Reader, Term

SYMBOL = "antt symbol iface"
SEALED = "antt sealed iface"


@dataclass(frozen=True)
class Seal:
    name: str
    symbol: str
    owner: str
    unfolding: str
    bound: Term
    condition: Term | None


def _require(ok, message):
    if not ok:
        raise Invalid(message)


def _symbols(t):
    """Only conjunctions of earlier symbols or the universal bound."""
    if t == Term(27):
        return set()
    names = set()
    pending = [t]
    while pending:
        term = pending.pop()
        if term.tag == 25 and len(term.args) == 2:
            pending.extend(term.args)
        elif term.tag == 53 and not term.args:
            _require(term.value not in names, "repeated symbol in bound")
            names.add(term.value)
        else:
            raise Invalid("unexpected symbol bound")
    return names


def _item(export, name, form):
    item = export.items.get(name)
    _require(item is not None and item.name == name and item.kind == 1
             and item.admission == 1 and item.form == form
             and not export.assumptions[name], "missing or untrusted " + name)
    return item


def _terminal(message, marker):
    r = Reader(message)
    _require(r.string() == marker, "unexpected seal marker")
    r.done()


def symbol_bound(export, name):
    item = _item(export, name, SYMBOL)
    r = Reader(item.messages[0])
    _require(r.string() == SYMBOL and item.arity == r.u32() == 0
             and r.root() == Term(23), "expected a closed cofibration symbol")
    bound = r.root()
    r.done()
    _terminal(item.messages[1], "antt def symbol")
    deps = _symbols(bound)
    _require(deps == set(item.mentions), "symbol bound dependency mismatch")
    for dep in deps:
        _item(export, dep, SYMBOL)
    return bound


def _canonical_owner(symbol):
    module, sep, stem = symbol.rpartition(".@{")
    _require(module and sep and stem.endswith("}") and stem[:-1]
             and not any(c in stem[:-1] for c in ",{}."), "unsupported symbol name")
    return module + "." + stem[:-1]


def validate_seal(export, name):
    """Check the manifest binding using the actual interface AST and body."""
    item = _item(export, name, SEALED)
    _terminal(item.messages[1], "antt def sealed")
    sig = item.signature()
    _require(sig.tag == 38 and len(sig.args) == 3, "invalid sealed subtype")
    ty, guard, reference = sig.args
    _require(guard.tag == 53 and guard.value in item.mentions, "missing seal symbol")
    owner = _canonical_owner(guard.value)
    bound = symbol_bound(export, guard.value)
    # A lemma can share the operation's guard, e.g. max.zero uses @{max}.
    # These lemmas have an explicit argument for the SAME permission.
    if owner != name:
        _require(owner in item.mentions, "unrelated seal owner")
        owner_sig = _item(export, owner, SEALED).signature()
        _require(owner_sig.tag == 38 and len(owner_sig.args) == 3
                 and owner_sig.args[1] == guard, "owner uses a different guard")
    uname = name + ".@unfolding"
    u = _item(export, uname, "antt def iface")
    levels = tuple((0, ((i, 0),)) for i in range(item.arity))
    ref, args = reference.spine()
    _require(uname in item.mentions and u.arity == item.arity
             and ref == Term(2, uname, levels=levels), "wrong unfolding reference")
    condition = (guard if owner != name else
                 None if bound == Term(27) else bound)
    uty, body = u.signature(), u.body()
    if condition is None:
        _require(not args, "unexpected unfolding argument")
    else:
        _require(args == (Term(30),) and uty.tag == 6
                 and uty.args[0] == Term(29, args=(condition,))
                 and body.tag == 34 and len(body.args) == 2
                 and body.args[0] == condition
                 and _symbols(condition).issubset(u.mentions),
                 "invalid guarded unfolding")
        uty = uty.args[1]
    _require(uty == ty, "unfolding result type differs from seal")
    return Seal(name, guard.value, owner, uname, bound, condition)


def validate_table(export, names):
    """Require a canonical owner for each symbol, distinct from other users."""
    names = set(names)
    symbols = {n for n in names if export.items[n].form == SYMBOL}
    links = {n: validate_seal(export, n) for n in names if export.items[n].form == SEALED}
    for link in links.values():
        _require(link.symbol in symbols and link.unfolding in names
                 and link.owner in links and links[link.owner].symbol == link.symbol,
                 "incomplete seal dependencies for " + link.name)
    for symbol in symbols:
        owner = links.get(_canonical_owner(symbol))
        _require(owner and owner.symbol == symbol and set(export.items[symbol].mentions) <= symbols,
                 "missing owner or bound for " + symbol)
    return links


def where_permission(export, name):
    """A local helper may inherit the guard of its enclosing unfolding."""
    parent, sep, local = name.rpartition(".@where.")
    _require(parent and sep and local and "." not in local, "invalid local helper")
    helper = _item(export, name, "antt def iface")
    link = validate_seal(export, parent)
    unfolding = export.items[link.unfolding]
    guard = link.condition
    _require(guard and guard.tag == 53 and guard.value in helper.mentions
             and name in unfolding.mentions and _canonical_owner(guard.value) in unfolding.mentions,
             "missing enclosing permission")
    owner = validate_seal(export, _canonical_owner(guard.value))
    _require(owner.symbol == guard.value, "wrong inherited symbol")
    return guard
