"""Named endpoint interpretations for a small, pinned fragment of AnTT.

Every declaration here is reported as an interpretation, never an original
proof. In this model line families keep both endpoint types and the equality
between them. A connection records a path in the dependent total space.
Higher squares in a set are unique. General cubical Kan filling is absent.
"""
from .check import Candidate

# Both the exported interface and body must match. No lookup by name alone.
DIGESTS = {
    "std.Path.PathP": (
        "4b10bfc22066507a4e0581adbe1a7a52e2a2ca4f0d1e7d0bbd1153e0433e6509",
        "426d641680e3747f739020e661d348c3eb4c87de6226443d2bac31d43badaa90",
    ),
    "std.Path.Σ_path": (
        "38a35d8ce4d65fe485a6e772e8e5750c8dc40ab68960d12c31fa531d106363ce",
        "8c3ef4e72a00570c8826b91cdd34850c51046b2c6e6d6122678867b6194c5016",
    ),
    "std.Path.conn": (
        "ef895c76437689310e1fcc69dccd9dd9852ac79d22a9859921250cf8ba72995a",
        "7e7e02bbaf036af354c536599eaf04867f76a9155cbc13d680f1ce60804d567a",
    ),
    "std.Path.path_j": (
        "038cbb76467c7a2a82d73fd6dbac4533b7e54742eb1d30e417a623543107d69b",
        "66ae97c06c741f33d9bb5de06f4c527f1e5e9f220b9e792d89de7dd77ec40934",
    ),
    "std.HLevel.prop→set": (
        "879dadd6ba367a2d21df4b94053855d2f5d6a6c0789fa04354926e64f0f64a9d",
        "967141f1d70f87edbff040405b04d4d8e3991403165ec3953a17c134eb56a9dd",
    ),
    "std.HLevel.is_prop→PathP": (
        "bdbc6ce0541566e52e97cfd17724d1908eb6f7fdfa1363cb3c4103c32f5b0566",
        "df4aabfce0b1f541adbd639aea55b3f993c891d710a3c263f4e7fe361d432a66",
    ),
    "std.HLevel.collapsible→set": (
        "2554a527fb63fd37951be0499a007cdf31da78149a3a9ff30a96ab93796b359d",
        "01d2cbdc34be30f59e6bd9c9306a02270cb0fd06d6f8f3f19e8f2f5e5a51d05f",
    ),
}

LINES = """\
structure AnttLine where
  left : Type u
  right : Type u
  eq : left = right
def anttLine {A : Type u} {x y : A} (p : AnttPath x y) (B : A → Type v) : AnttLine.{v} :=
  ⟨B x, B y, congrArg B p.proof⟩
def anttEnds {A : Type u} {x y : A} (p : AnttPath x y) {B : A → Type v}
    (f : ∀ a, B a) : B x × B y := (f x, f y)
def AnttPathP (L : AnttLine) (x : L.left) (y : L.right) : Type _ :=
  AnttPath (cast L.eq x) y
def anttPairPath (A : Type u) (B : A → Type v) (x y : PSigma B)
    (p : AnttPath x.fst y.fst) (q : AnttPathP (anttLine p B) x.snd y.snd) :
    AnttPath x y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  obtain ⟨h⟩ := p
  change a = c at h
  cases h
  have eq : b = d := q.proof
  exact ⟨congrArg (fun z => PSigma.mk a z) eq⟩
def AnttConn {A : Type u} (x y : A) (p : AnttPath x y) :=
  AnttPath (A := PSigma (fun z => AnttPath x z)) ⟨x, ⟨rfl⟩⟩ ⟨y, p⟩
def anttConn (A : Type u) (x y : A) (p : AnttPath x y) : AnttConn x y p := by
  obtain ⟨h⟩ := p
  cases h
  exact ⟨rfl⟩
def anttJ (A : Type u) (x : A) (M : ∀ y, AnttPath x y → Type v)
    (base : M x ⟨rfl⟩) (y : A) (p : AnttPath x y) : M y p :=
  Eq.ndrec (motive := fun z => M z.fst z.snd) base (anttConn A x y p).proof
theorem anttJBeta (A : Type u) (x : A) (M : ∀ y, AnttPath x y → Type v)
    (base : M x ⟨rfl⟩) : anttJ A x M base x ⟨rfl⟩ = base := rfl
"""

AUDITS = ("AnttLine", "anttLine", "anttEnds", "AnttPathP", "anttPairPath",
          "AnttConn", "anttConn", "anttJ", "anttJBeta")


def candidate(item, ident):
    """Explicitly model the named operations, with original primitive predicates."""
    name = item.name
    if item.form != "antt def iface" or tuple(item.digests()) != DIGESTS[name]:
        raise ValueError("unrecognized boundary declaration: " + name)
    prop, is_set = ident("Prim.IsProp"), ident("Prim.IsSet")
    # The last two operations use the same contraction in a set. Their
    # different assumptions remain required at every translated call.
    rules = {
        "std.Path.PathP": ".{u0} := @AnttPathP.{u0}",
        "std.Path.Σ_path": ".{u0,u1} := @anttPairPath.{u0,u1}",
        "std.Path.conn": ".{u0} := @anttConn.{u0}",
        "std.Path.path_j": ".{u0,u1} := @anttJ.{u0,u1}",
        "std.HLevel.is_prop→PathP": f""".{{u0}} (L : AnttLine.{{u0}})
    (h : {prop} L.left × {prop} L.right) (x : L.left) (y : L.right) :
    AnttPathP L x y := h.snd (cast L.eq x) y""",
        "std.HLevel.prop→set": f""".{{u0}} (A : Type u0) (_ : {prop} A) :
    {is_set} A := fun _ _ p q => ⟨anttPathUnique p q⟩""",
        "std.HLevel.collapsible→set": f""".{{u0}} (A : Type u0)
    (f : ∀ x y : A, AnttPath x y → AnttPath x y)
    (_ : ∀ x y : A, ∀ p q : AnttPath x y, AnttPath (f x y p) (f x y q)) :
    {is_set} A := fun _ _ p q => ⟨anttPathUnique p q⟩""",
    }
    return Candidate(ident(name), "def " + ident(name) + rules[name], "interpretation")
