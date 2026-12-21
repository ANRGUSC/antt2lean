"""Replay nat_over at the graph of the supplied equivalence, without a ua axiom."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from antt2lean.check import Candidate, audit, check_file, render
from antt2lean.cli import dependency_order
from antt2lean.export import Export, Term
from antt2lean.seals import validate_table
from antt2lean.translate import Renderer, _candidates, ident
from antt2lean.truncation import FAMILY
from .seal_closure import proofs
from .std_nat_original import fingerprint

OVER = "native.Str.nat_over"
HOM = "native.Str.IsNatHom"
NUM = "native.Str.NatType"
STR = "native.Str.NatStr"
EQUIV = "std.Equiv.◌≃◌"
ENDPOINTS = ("native.Nat.Mathlibℕ", "native.Nat.Nativeℕ")
CLOSURE = "1de136b0e6f2a5518f6ac7ff580a42d03a53bdd099837a53fc823fd16e58f581"
VALUES = "68c45839cc694dec7b966fceb387e8795482e6c92862c9248e8cfa86a0b2538a"
FIELDS = ("zero", "suc", "pred", "◌+◌", "◌*◌", "◌-◌", "◌/◌", "◌%◌", "◌^◌", "min", "max", "◌≤◌")
LAWS = ("zero", "suc", "pred", "add", "mul", "sub", "div", "mod", "pow", "min", "max", "le")
GLUE = {
    "std.Univalence.ua-glue_path": "overPoint",
    "native.Str.ua-glue_op₁": "overUnary",
    "std.Univalence.ua-glue_op₂": "overBinary",
    "native.Str.ua-glue_rel₂": "overRelation",
}
RULES = ("overPoint", "overUnary", "overUnary") + ("overBinary",) * 8 + ("overRelation",)


def apply(head, *args):
    for arg in args:
        head = Term(8, args=(head, arg))
    return head


def proj(key, arg):
    return Term(11, key, (arg,))


def expected_signature():
    """The only supported universe line is NatStr (ua e i) at these endpoints."""
    v0, v1, v2, v3, v4 = (Term(1, i) for i in range(5))
    iso = apply(Term(2, EQUIV, levels=((0, ()),) * 2), proj("0", v1), proj("0", v0))
    hom = apply(Term(16, HOM), v2, v1, v0)
    ua = apply(Term(2, "std.Univalence.ua", levels=((0, ()),)), proj("0", v4), proj("0", v3), v2)
    line = Term(32, args=(apply(Term(16, STR), Term(37, args=(ua, v0))),))
    sig = apply(Term(2, "std.Path.PathP", levels=((1, ()),)), line, proj("1", v3), proj("1", v2))
    for domain in (hom, iso, Term(2, NUM), Term(2, NUM)):
        sig = Term(6, args=(domain, sig))
    return sig


def operands(field, law, arity):
    """Match both endpoint projections and the exported eta expansion on the left."""
    left = proj(field, proj("1", Term(1, 4 + arity)))
    left = apply(left, *(Term(1, i) for i in reversed(range(arity))))
    for _ in range(arity):
        left = Term(7, args=(left,))
    return (proj("0", Term(1, 4)), proj("0", Term(1, 3)), Term(1, 2),
            left, proj(field, proj("1", Term(1, 3))), proj(law + "_hom", Term(1, 1)))


def decode(body):
    """Read the actual 12-field record, preserving all six glue arguments."""
    for tag in (7, 7, 7, 7, 36):
        if body.tag != tag or len(body.args) != 1:
            raise ValueError("unexpected nat_over binders")
        body, = body.args
    if body.tag != 10 or body.value != FIELDS or len(body.args) != len(FIELDS):
        raise ValueError("unexpected NatStr record")
    calls = []
    for field, witness, rule, point in zip(FIELDS, LAWS, RULES, body.args, strict=True):
        if point.tag != 37 or len(point.args) != 2 or point.args[1] != Term(1, 0):
            raise ValueError("expected evaluation at the bound dimension")
        head, args = point.args[0].spine()
        levels = ((0, ()),) * (2 if rule == "overRelation" else 1)
        arity = {"overPoint": 0, "overUnary": 1}.get(rule, 2)
        if (head.tag != 2 or GLUE.get(head.value) != rule or head.levels != levels
                or args != operands(field, witness, arity)):
            raise ValueError("unexpected glue or homomorphism witness for " + field)
        calls.append((field, head.value, args))
    return calls


def graph_body(calls):
    renderer = Renderer()
    fields = []
    for field, glue, args in calls:
        arguments = " ".join(renderer.term(a, ("a", "b", "e", "h", None)) for a in args)
        fields.append(f"  {ident(field)} := {GLUE[glue]} {arguments}")
    if renderer.interpretations:
        raise ValueError("unexpected interpretation in field arguments")
    return "(a b : Numbers) (e : IsoData a.fst b.fst) (h : HomData a b e) : " \
        "NumbersOver a b e := {\n" + "\n".join(fields) + "\n}"


def support():
    return f"""
abbrev Numbers := {ident(NUM)}
abbrev Ops := {ident(STR)}
abbrev IsoData := {ident(EQUIV)}.{{0,0}}
abbrev HomData := {ident(HOM)}
def Graph {{X Y : Type}} (e : IsoData X Y) (x : X) (y : Y) : Prop := e.fst x = y
def UnaryOver {{X Y : Type}} (e : IsoData X Y) (f : X → X) (g : Y → Y) : Prop :=
  ∀ x y, Graph e x y → Graph e (f x) (g y)
def BinaryOver {{X Y : Type}} (e : IsoData X Y) (f : X → X → X) (g : Y → Y → Y) : Prop :=
  ∀ x y z w, Graph e x z → Graph e y w → Graph e (f x y) (g z w)
def RelationOver {{X Y : Type}} (e : IsoData X Y) (R : X → X → Type) (S : Y → Y → Type) : Type :=
  ∀ x y z w, Graph e x z → Graph e y w → IsoData (R x y) (S z w)
def overPoint (X Y : Type) (e : IsoData X Y) (x : X) (y : Y)
    (h : AnttPath (e.fst x) y) : Graph e x y := h.proof
def overUnary (X Y : Type) (e : IsoData X Y) (f : X → X) (g : Y → Y)
    (h : ∀ x, AnttPath (e.fst (f x)) (g (e.fst x))) : UnaryOver e f g := by
  intro x y hx
  cases hx
  exact (h x).proof
def overBinary (X Y : Type) (e : IsoData X Y) (f : X → X → X) (g : Y → Y → Y)
    (h : ∀ x y, AnttPath (e.fst (f x y)) (g (e.fst x) (e.fst y))) : BinaryOver e f g := by
  intro x y z w hx hy
  cases hx
  cases hy
  exact (h x y).proof
def overRelation (X Y : Type) (e : IsoData X Y) (R : X → X → Type) (S : Y → Y → Type)
    (h : ∀ x y, IsoData (R x y) (S (e.fst x) (e.fst y))) : RelationOver e R S := by
  intro x y z w hx hy
  cases hx
  cases hy
  exact h x y
structure NumbersOver (a b : Numbers) (e : IsoData a.fst b.fst) : Type where
""" + "\n".join(f"  {ident(f)} : {kind} e a.snd.{ident(f)} b.snd.{ident(f)}"
                 for f, kind in zip(FIELDS, ("Graph", "UnaryOver", "UnaryOver")
                                    + ("BinaryOver",) * 8 + ("RelationOver",), strict=True))


def round_trips():
    fields = []
    for f, law, rule in zip(FIELDS, LAWS, RULES, strict=True):
        p = "p." + ident(f)
        expr = {
            "overPoint": f"⟨{p}⟩",
            "overUnary": f"fun x => ⟨{p} x _ rfl⟩",
            "overBinary": f"fun x y => ⟨{p} x y _ _ rfl rfl⟩",
            "overRelation": f"fun x y => {p} x y _ _ rfl rfl",
        }[rule]
        fields.append(f"  {ident(law + '_hom')} := {expr}")
    order = ident(FIELDS[-1])
    return """def homOfOver (a b : Numbers) (e : IsoData a.fst b.fst)
    (p : NumbersOver a b e) : HomData a b e := {
""" + "\n".join(fields) + f"""
}}
theorem homRoundTrip (a b : Numbers) (e : IsoData a.fst b.fst) (h : HomData a b e) :
    homOfOver a b e ({ident(OVER)} a b e h) = h := rfl
theorem overRoundTrip (a b : Numbers) (e : IsoData a.fst b.fst) (p : NumbersOver a b e) :
    {ident(OVER)} a b e (homOfOver a b e p) = p := by
  have ext : ∀ q : NumbersOver a b e, q.{order} = p.{order} → q = p := by
    intro q h
    cases p
    cases q
    cases h
    rfl
  apply ext
  funext x y z w hx hy
  cases hx
  cases hy
  rfl
"""


def realization():
    equalities = "\n".join(
        f"    (h{i} : a.{ident(f)} = b.{ident(f)})" for i, f in enumerate(FIELDS))
    operations = []
    concrete = []
    for f, law, rule in zip(FIELDS, LAWS, RULES, strict=True):
        p = "p." + ident(f)
        statement, value = {
            "overPoint": (p, "⟨rfl⟩"),
            "overUnary": (f"funext fun x => {p} x _ rfl", "fun _ => ⟨rfl⟩"),
            "overBinary": (f"funext fun x => funext fun y => {p} x y _ _ rfl rfl",
                           "fun _ _ => ⟨rfl⟩"),
            "overRelation": ("funext fun x => funext fun y => (order x y).eq",
                             "fun _ _ => idIsoData _"),
        }[rule]
        operations.append("  · exact " + statement)
        concrete.append(f"  {ident(law + '_hom')} := {value}")
    order = ident(FIELDS[-1])
    left, right = map(ident, ENDPOINTS)
    return f"""
structure Realization {{X Y : Type}} (e : IsoData X Y) where
  eq : X = Y
  action : ∀ x, e.fst x = cast eq x
theorem opsExt {{X : Type}} (a b : Ops X)
{equalities} : a = b := by
  cases a
  cases b
  simp only at *
  subst_vars
  rfl
def realizedFields {{X Y : Type}} (a : Ops X) (b : Ops Y) (e : IsoData X Y)
    (p : NumbersOver ⟨X, a⟩ ⟨Y, b⟩ e) (carrier : Realization e)
    (order : ∀ x y, Realization (p.{order} x y _ _ rfl rfl)) :
    AnttPathP (anttLine ⟨carrier.eq⟩ Ops) a b := by
  obtain ⟨eq, action⟩ := carrier
  cases eq
  obtain ⟨f, hf⟩ := e
  have h : f = id := funext action
  subst f
  change AnttPath a b
  refine ⟨?_⟩
  apply opsExt
{chr(10).join(operations)}
def realizedNumbers {{X Y : Type}} (a : Ops X) (b : Ops Y) (e : IsoData X Y)
    (p : NumbersOver ⟨X, a⟩ ⟨Y, b⟩ e) (carrier : Realization e)
    (order : ∀ x y, Realization (p.{order} x y _ _ rfl rfl)) :
    AnttPath (A := Numbers) ⟨X, a⟩ ⟨Y, b⟩ :=
  anttPairPath Type Ops ⟨X, a⟩ ⟨Y, b⟩ ⟨carrier.eq⟩ (realizedFields a b e p carrier order)

def idIsoData (X : Type) : IsoData X X :=
  ⟨id, fun y => ⟨⟨y, ⟨rfl⟩⟩, fun ⟨x, ⟨h⟩⟩ => ⟨by
    change x = y at h
    cases h
    rfl⟩⟩⟩
def concreteHom : HomData {left} {right} (idIsoData Nat) := {{
{chr(10).join(concrete)}
}}
def concreteOver : NumbersOver {left} {right} (idIsoData Nat) :=
  {ident(OVER)} _ _ _ concreteHom
theorem concreteAgreement : {left} = {right} :=
  (realizedNumbers {left}.snd {right}.snd (idIsoData Nat) concreteOver
    ⟨rfl, fun _ => rfl⟩ (fun _ _ => ⟨rfl, fun _ => rfl⟩)).proof

-- A nonidentity automorphism has a graph, but no such Lean type equality.
def swapIso : IsoData Bool Bool :=
  ⟨Bool.not, fun y => ⟨⟨!y, ⟨by cases y <;> rfl⟩⟩, fun ⟨x, ⟨h⟩⟩ => ⟨by
    change (!x) = y at h
    cases x <;> cases y <;> first | rfl | cases h⟩⟩⟩
theorem swapNotRealized (r : Realization swapIso) : False := by
  have clash : true = false := r.action false
  cases clash
"""


def fixture(export):
    names = dependency_order(export, [OVER])
    if fingerprint(export, names) != CLOSURE or fingerprint(export, ENDPOINTS) != VALUES:
        raise ValueError("native structure population or digests changed")
    if any(export.assumptions[n] for n in [*names, *ENDPOINTS]):
        raise ValueError("assumption in native structure audit")
    links = validate_table(export, names)
    seal = links[OVER]
    if export.items[seal.unfolding].signature() != expected_signature():
        raise ValueError("expected a NatStr path over ua at the supplied equivalence")
    calls = decode(export.items[seal.unfolding].body())
    base = dependency_order(export, [HOM])
    # Reuse the universe-preserving path prelude. The quotient declaration
    # is infrastructure only, outside the 26-item nat_over source graph.
    rows, results, _ = _candidates(export, [FAMILY, *base], False, base,
                                   quotient_truncation=True, lifted_paths=True)
    if any(r["status"] not in {"definition", "structure"} for r in results[1:]):
        raise ValueError("failed to render original structure and equivalence declarations")
    rows.append(Candidate("NumbersOver", support(), "model", (
        "Numbers", "Ops", "IsoData", "HomData", "Graph", "UnaryOver", "BinaryOver",
        "RelationOver", *GLUE.values())))
    for name in (seal.unfolding, OVER):
        rows.append(Candidate(ident(name), "def " + ident(name) + " " + graph_body(calls), "consumer"))
    rows.append(Candidate("homOfOver", round_trips(), "audit", ("homRoundTrip", "overRoundTrip")))
    endpoint_mappings = {}
    for name in ENDPOINTS:
        r = Renderer(known=base, original_names=base)
        term = r.term(export.items[name].body())
        rows.append(Candidate(ident(name), f"def {ident(name)} : Numbers := {term}", "endpoint"))
        endpoint_mappings[name] = sorted(r.interpretations)
    rows.append(Candidate("Realization", realization(), "audit", (
        "opsExt", "realizedFields", "realizedNumbers", "idIsoData", "concreteHom",
        "concreteOver", "concreteAgreement", "swapIso", "swapNotRealized")))
    source, _ = render(rows)
    tail, certificates = proofs(export, {OVER: seal})
    return source + tail, rows, certificates, endpoint_mappings


def validate_audits(rows, certificates, diagnostics):
    errors = [d["data"] for d in diagnostics if d["severity"] == "error"]
    if errors:
        raise ValueError("\n".join(errors))
    audited = audit(diagnostics)
    expected = {"Antt." + n for c in rows for n in (c.name, *c.additional_audits)} | certificates
    if set(audited) != expected:
        raise ValueError("missing or extra Lean dependency audits")
    quotient = {"Antt." + n for n in ("anttSquash", "anttTruncSquashBeta", "overRoundTrip",
                                     "realizedFields", "realizedNumbers", "concreteAgreement")}
    for name, deps in audited.items():
        if deps and not (name in quotient and deps == ["Quot.sound"]):
            raise ValueError(f"unexpected dependency for {name}: {deps}")
    return audited


def run(export, out):
    source, rows, certificates, mappings = fixture(export)
    out.mkdir(parents=True, exist_ok=True)
    path = out / "NatOver.lean"
    path.write_text(source)
    audited = validate_audits(rows, certificates, check_file(path, timeout=300))
    names = dependency_order(export, [OVER])
    links = validate_table(export, names)
    roles = {n: "exported declaration" for n in dependency_order(export, [HOM])}
    for n in GLUE:
        roles[n] = roles[links[n].unfolding] = "interpreted glue"
    for n in ("std.Univalence.ua", "std.Path.PathP"):
        roles[n] = "interpreted by the graph, no type equality"
    for seal in links.values():
        roles[seal.symbol] = "permission metadata"
    roles[OVER] = roles[links[OVER].unfolding] = "graph consumer"
    if roles.keys() != set(names):
        raise ValueError("unclassified nat_over dependency")
    report = {
        "target": OVER, "interpretation": "equivalence graph", "reprove": False,
        "export_sha256": export.digest, "closure_sha256": CLOSURE,
        "lean_sha256": sha256(path.read_bytes()).hexdigest(),
        "source_items": {n: {"role": roles[n], "digests": export.items[n].digests()}
                         for n in names},
        "field_glue": {f: name for f, name, _ in decode(export.items[links[OVER].unfolding].body())},
        "endpoint_interpretations": mappings,
        "endpoint_sha256": VALUES,
        "infrastructure_outside_closure": [FAMILY],
        "axioms": audited,
    }
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    return dict(target=OVER, fields=len(report["field_glue"]), dependencies=len(names) - 1,
                graph_consumer_axioms=audited["Antt." + ident(OVER)], audits=len(audited),
                concrete_comparison="mapped endpoints only", lean_sha256=report["lean_sha256"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    print(json.dumps(run(Export.read(args.export), args.out), indent=2))


if __name__ == "__main__":
    main()
