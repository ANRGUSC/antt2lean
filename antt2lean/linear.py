"""Replay the linear fragment of the checked native arithmetic certificates.

Keep the expression trees, all source factors, premises and the final bound.
The Lean support proves soundness of this dense, linear interpretation from
scratch. It does not recreate the upstream polynomial tally implementation.
"""

from .export import Term

ARITH = "Prim.Native.Nat.Arith."
CERTIFICATES = {ARITH + "follows": 6, ARITH + "clash": 3, ARITH + "same": 4}


def certificate(renderer, name, args, ctx):
    from .translate import Unsupported, app

    def emit(t):
        return renderer.term(t, ctx)

    def constructor(t, family):
        renderer.budget -= 1
        if renderer.budget < 0:
            raise Unsupported("expansion limit")
        if t.tag != 15 or t.value[0] != ARITH + family:
            raise Unsupported("expected an explicit arithmetic " + family)
        if t.value[0] in renderer.original_names:
            raise Unsupported("arithmetic certificates require interpreted expressions")
        renderer.interpretations.add(t.value[0])
        return t.value[1], t.args

    env = app(emit(Term(2, ARITH + "look")), emit(args[0]))

    def form(t):
        tag, fields = constructor(t, "Ex")
        if tag == ARITH + "num" and len(fields) == 1:
            return app("AnttLinear.num", env, emit(fields[0]))
        if tag == ARITH + "at" and len(fields) == 1:
            key = fields[0]
            if key.tag != 52 or key.value[0] != "nat" or int.from_bytes(key.value[1], "little") > 256:
                raise Unsupported("expected small concrete arithmetic key")
            return app("AnttLinear.atom", env, emit(key))
        if tag == ARITH + "up" and len(fields) == 1:
            return app("AnttLinear.up", form(fields[0]))
        if tag == ARITH + "add" and len(fields) == 2:
            return app("AnttLinear.add", *map(form, fields))
        if tag == ARITH + "mul" and len(fields) == 2:
            left, payload = constructor(fields[0], "Ex")
            if left == ARITH + "num" and len(payload) == 1:
                return app("AnttLinear.scale", emit(payload[0]), form(fields[1]))
        raise Unsupported("expected a linear arithmetic expression")

    def facts(t):
        tag, fields = constructor(t, "Sum")
        if tag == ARITH + "start" and not fields:
            return app("AnttLinear.start", env)
        if tag == ARITH + "le" and len(fields) == 5:
            op = "AnttLinear.le"
        elif tag == ARITH + "eq" and len(fields) == 6:
            op = "AnttLinear.eq"
        else:
            raise Unsupported("expected arithmetic sum constructor")
        *weights, a, b, premise, rest = fields
        return app(op, *map(emit, weights), form(a), form(b), emit(premise), facts(rest))

    renderer.interpretations.update((name, "core:linear-certificate"))
    if name == ARITH + "follows":
        _, c, a, b, s, z = args
        return app("AnttLinear.follows", emit(c), form(a), form(b), facts(s), emit(z))
    if name == ARITH + "same":
        _, a, b, z = args
        return app("AnttLinear.same", form(a), form(b), emit(z))
    _, s, z = args
    return app("AnttLinear.clash", facts(s), emit(z))


HEADER = """
namespace AnttLinear
-- Coefficient zero is the constant. Later coefficients index the original
-- environment. A trailing stretch of zeros need not be present.
abbrev Env := Nat → Nat
def weight (ρ : Env) : Nat → Nat
 | 0 => 1
 | i+1 => ρ i
def eval (ρ : Env) (i : Nat) : List Nat → Nat
 | [] => 0
 | a :: t => a * weight ρ i + eval ρ (i+1) t
def single : Nat → Nat → List Nat
 | 0, a => [a]
 | i+1, a => 0 :: single i a
def plus : List Nat → List Nat → List Nat
 | [], ys => ys
 | a :: xs, [] => a :: xs
 | a :: xs, b :: ys => (a+b) :: plus xs ys
def gap : List Nat → List Nat → Nat
 | _, [] => 0
 | [], b :: ys => b + gap [] ys
 | a :: xs, b :: ys => (b-a) + gap xs ys
theorem evalSingle (ρ : Env) (i a k : Nat) :
    eval ρ i (single k a) = a * weight ρ (i+k) := by
  induction k generalizing i with
  | zero => rw [single, eval, eval, Nat.add_zero, Nat.add_zero]
  | succ k ih => rw [single, eval, Nat.zero_mul, Nat.zero_add, ih, Nat.add_assoc, Nat.add_comm 1]
-- These two derivations keep the certificate checker free of propext.
theorem addMul (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem mulAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]
theorem evalPlus (ρ : Env) (i : Nat) (xs ys : List Nat) :
    eval ρ i (plus xs ys) = eval ρ i xs + eval ρ i ys := by
  induction xs generalizing i ys with
  | nil => rw [plus, eval, Nat.zero_add]
  | cons a xs ih =>
    cases ys with
    | nil => rw [plus, eval, Nat.add_zero]
    | cons b ys => rw [plus, eval, eval, eval, ih, addMul, Nat.add_add_add_comm]
theorem evalScale (ρ : Env) (i k : Nat) (xs : List Nat) :
    eval ρ i (xs.map (k * ·)) = k * eval ρ i xs := by
  induction xs generalizing i with
  | nil => rw [List.map_nil, eval, Nat.mul_zero]
  | cons a xs ih => rw [List.map_cons, eval, eval, ih, Nat.mul_add, mulAssoc]
theorem ofGap (ρ : Env) (i : Nat) (xs ys : List Nat) (z : gap xs ys ≤ 0) :
    eval ρ i ys ≤ eval ρ i xs := by
  induction ys generalizing i xs with
  | nil => exact Nat.zero_le _
  | cons b ys ih =>
    cases xs with
    | nil =>
      rw [gap] at z
      have h := ih (i+1) [] (Nat.le_trans (Nat.le_add_left _ _) z)
      have hb := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) z)
      rw [eval, eval, hb, Nat.zero_mul, Nat.zero_add]
      exact h
    | cons a xs =>
      rw [gap] at z
      have h := ih (i+1) xs (Nat.le_trans (Nat.le_add_left _ _) z)
      have hba := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) z))
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hba) h
structure Form (ρ : Env) where
  n : Nat
  cs : List Nat
  ok : eval ρ 0 cs = n
def num (ρ : Env) (n : Nat) : Form ρ := ⟨n, [n], by rw [eval, weight, eval, Nat.mul_one, Nat.add_zero]⟩
def atom (ρ : Env) (i : Nat) : Form ρ := ⟨ρ i, single (i+1) 1, by rw [evalSingle, Nat.zero_add, weight, Nat.one_mul]⟩
variable {ρ : Env}
def add (a b : Form ρ) : Form ρ :=
  ⟨a.n+b.n, plus a.cs b.cs, by rw [evalPlus, a.ok, b.ok]⟩
def up (a : Form ρ) := add a (num ρ 1)
def scale (c : Nat) (a : Form ρ) : Form ρ :=
  ⟨c*a.n, a.cs.map (c * ·), by rw [evalScale, a.ok]⟩
structure Facts (ρ : Env) where
  l : Form ρ
  r : Form ρ
  holds : l.n ≤ r.n
def start (ρ : Env) : Facts ρ := ⟨num ρ 0, num ρ 0, Nat.le_refl 0⟩
def le (c : Nat) (a b : Form ρ) (p : a.n ≤ b.n) (s : Facts ρ) : Facts ρ :=
  ⟨add (scale c a) s.l, add (scale c b) s.r,
    Nat.add_le_add (Nat.mul_le_mul_left c p) s.holds⟩
def eq (c d : Nat) (a b : Form ρ) (p : a.n = b.n) (s : Facts ρ) : Facts ρ :=
  le c a b (Nat.le_of_eq p) (le d b a (Nat.le_of_eq p.symm) s)
theorem clash (s : Facts ρ) (z : gap s.l.cs (up s.r).cs ≤ 0) : False := by
  have absurd := ofGap ρ 0 _ _ z
  rw [s.l.ok, (up s.r).ok] at absurd
  exact Nat.not_lt_of_le s.holds absurd
theorem follows (c : Nat) (a b : Form ρ) (s : Facts ρ)
    (z : gap (add (scale c (up b)) s.l).cs (up (add (scale c a) s.r)).cs ≤ 0) : a.n ≤ b.n :=
  Nat.le_of_not_gt (fun neg => clash (le c (up b) a neg s) z)
theorem same (a b : Form ρ) (z : gap a.cs b.cs + gap b.cs a.cs ≤ 0) : a.n = b.n := by
  rw [← a.ok, ← b.ok]
  exact Nat.le_antisymm (ofGap ρ 0 _ _ (Nat.le_trans (Nat.le_add_left _ _) z))
    (ofGap ρ 0 _ _ (Nat.le_trans (Nat.le_add_right _ _) z))
end AnttLinear
"""
