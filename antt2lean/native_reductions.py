"""Transport source reflexivity along checked Lean native computation laws."""

from .export import Term


PREFIX = "Prim.Native.Nat."
N = PREFIX + "ℕ"
ORDERING = PREFIX + "Ordering"


def _equations():
    """The variables are below the dimension binder of the source path."""
    zero = Term(15, (N, PREFIX + "zero"))
    lt = Term(15, (ORDERING, PREFIX + "lt"))
    a, b = Term(1, 2), Term(1, 1)

    def suc(x):
        return Term(15, (N, PREFIX + "suc"), (x,))

    def op(name, x, y):
        return Term(8, args=(Term(8, args=(Term(2, PREFIX + name), x)), y))

    add, mul, sub = "◌+◌", "◌*◌", "◌-◌"
    yield 1, op(add, zero, b), b, "Nat.zero_add x0"
    yield 2, op(add, suc(a), b), suc(op(add, a, b)), "Nat.succ_add x0 x1"
    yield 1, op(mul, zero, b), zero, "Nat.zero_mul x0"
    yield (2, op(mul, suc(a), b), op(add, b, op(mul, a, b)),
           "Eq.trans (Nat.succ_mul x0 x1) (Nat.add_comm _ _)")
    yield 2, op(sub, suc(a), suc(b)), op(sub, a, b), "Nat.succ_sub_succ_eq_sub x0 x1"
    yield 1, op("min", zero, b), zero, "Nat.min_eq_left (Nat.zero_le x0)"
    yield 1, op("max", zero, b), b, "Nat.max_eq_right (Nat.zero_le x0)"
    for name in ("min", "max"):
        yield 2, op(name, suc(a), suc(b)), suc(op(name, a, b)), f"AnttNative.{name}Succ x0 x1"
    yield 1, op("compare", zero, suc(b)), lt, "AnttNative.compareZero x0"
    yield 2, op("compare", suc(a), suc(b)), op("compare", a, b), "AnttNative.compareSucc x0 x1"


EQUATIONS = {(n, lhs, rhs): proof for n, lhs, rhs, proof in _equations()}


def transport(sig, body, active, val):
    from .translate import ordinary_path

    if len(active) != 1 or active[0].tag != 53:
        return None
    count = 0
    while sig.tag == 6 and sig.args[0] == Term(13, N) and body.tag == 7 and count < 2:
        count += 1
        sig, body = sig.args[1], body.args[0]
    path = ordinary_path(sig)
    if not path or body != Term(36, args=(path[2],)):
        return None
    family, lhs, rhs = path
    op = lhs.spine()[0]
    if op.tag != 2 or op.value not in {PREFIX + n for n in ("◌+◌", "◌*◌", "◌-◌", "min", "max", "compare")}:
        return None
    guard = PREFIX + "@{" + op.value.removeprefix(PREFIX) + "}"
    if active[0].value != guard or family != Term(13, ORDERING if op.value == PREFIX + "compare" else N):
        return None
    proof = EQUATIONS.get((count, lhs, rhs))
    if proof is None:
        return None
    binders = "x0" if count == 1 else "x0 x1"
    return f"(fun {binders} => Eq.trans ({proof}) ({val} {binders}))"


HEADER = """
namespace AnttNative
theorem minSucc (a b : Nat) :
    min a.succ b.succ = Nat.succ (min a b) := by
  change (if a.succ ≤ b.succ then a.succ else b.succ) =
    Nat.succ (if a ≤ b then a else b)
  by_cases h : a ≤ b
  · rw [if_pos (Nat.succ_le_succ h), if_pos h]
  · rw [if_neg (fun p => h (Nat.le_of_succ_le_succ p)), if_neg h]
theorem maxSucc (a b : Nat) :
    max a.succ b.succ = Nat.succ (max a b) := by
  change (if a.succ ≤ b.succ then b.succ else a.succ) =
    Nat.succ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [if_pos (Nat.succ_le_succ h), if_pos h]
  · rw [if_neg (fun p => h (Nat.le_of_succ_le_succ p)), if_neg h]
theorem compareZero (a : Nat) :
    compare 0 a.succ = Ordering.lt := by
  change (if 0 < a.succ then Ordering.lt else if 0 = a.succ then .eq else .gt) = _
  rw [if_pos (Nat.succ_pos a)]
theorem compareSucc (a b : Nat) :
    compare a.succ b.succ = compare a b := by
  change (if a.succ < b.succ then Ordering.lt else if a.succ = b.succ then .eq else .gt) =
    (if a < b then Ordering.lt else if a = b then .eq else .gt)
  by_cases h : a < b
  · rw [if_pos (Nat.succ_lt_succ h), if_pos h]
  · rw [if_neg (fun p => h (Nat.lt_of_succ_lt_succ p)), if_neg h]
    by_cases e : a = b
    · rw [if_pos (congrArg Nat.succ e), if_pos e]
    · rw [if_neg (fun p => e (Nat.succ.inj p)), if_neg e]
-- Recurse on the two indices for a data-valued motive. Proof irrelevance
-- identifies the evidence at each recursive call.
def leRec.{v1} (m : (a b : Nat) → a ≤ b → Sort v1)
    (z : (b : Nat) → m 0 b (Nat.zero_le b))
    (s : (a b : Nat) → (h : a ≤ b) → m a b h → m a.succ b.succ (Nat.succ_le_succ h)) :
    (a b : Nat) → (h : a ≤ b) → m a b h
  | 0, b, _ => z b
  | a+1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a+1, b+1, h => s a b (Nat.le_of_succ_le_succ h) (leRec m z s a b (Nat.le_of_succ_le_succ h))
end AnttNative
"""
