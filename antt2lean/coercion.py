"""Recognize the polymorphic coe primitive used by the rewrite-line fragment."""

from .export import Term


def is_coercion(item):
    """Check the full interface and implementation, including de Bruijn indices.

    (r s : I) (A : I → Type u) → A r → A s
    λ r s A x => coe r s (i ↦ A i) x
    """
    if (item.name != "Prim.coerced" or item.arity != 1 or item.mentions
            or item.form != "antt def iface" or item.admission != 1):
        return False

    def node(tag, *args):
        return Term(tag, args=args)

    interval = Term(20)
    v0, v1, v2, v3 = (Term(1, i) for i in range(4))
    family = node(6, interval, Term(5, (0, ((0, 0),))))
    sig = node(6, interval, node(6, interval, node(6, family,
               node(6, node(8, v0, v2), node(8, v1, v2)))))
    coe = node(42, v3, v2, node(31, node(8, v2, v0)), v0)
    body = node(32, node(32, node(7, node(7, coe))))
    return item.signature() == sig and item.body() == body
