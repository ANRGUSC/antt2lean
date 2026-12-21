"""Relate the exported natural numbers and operations to Lean's Nat."""
from pathlib import Path

from antt2lean.check import audit, check_file
from antt2lean.translate import ident


def n(name):
    return ident("std.Nat." + name)


NUM = n("ℕ")
ZERO = NUM + "." + n("zero")
SUCC = NUM + "." + n("suc")
ADD, MUL, SUB, DIV, MOD, LE, DVD = (n("◌" + op + "◌") for op in "+*-/%≤∣")

LAWS = ("encode", "decode", "encodeDecode", "decodeEncode", "add", "mul", "pred", "sub",
        "le", "divMod", "div", "mod", "dvd")


def obligations():
    return f"""
namespace Antt.Standard
def encode : {NUM} → Nat
  | {ZERO} => 0
  | {SUCC} n => Nat.succ (encode n)
def decode : Nat → {NUM}
  | 0 => {ZERO}
  | Nat.succ n => {SUCC} (decode n)
theorem encodeDecode (n : Nat) : encode (decode n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih
theorem decodeEncode (x : {NUM}) : decode (encode x) = x := by
  induction x with
  | {n('zero')} => rfl
  | {n('suc')} x ih => exact congrArg {SUCC} ih
theorem add (x y : {NUM}) : encode ({ADD} x y) = encode x + encode y := by
  induction y with
  | {n('zero')} => rfl
  | {n('suc')} y ih => exact congrArg Nat.succ ih
theorem mul (x y : {NUM}) : encode ({MUL} x y) = encode x * encode y := by
  induction y with
  | {n('zero')} => rfl
  | {n('suc')} y ih =>
    change encode ({ADD} ({MUL} x y) x) = encode x * encode y + encode x
    rw [add, ih]
theorem pred (x : {NUM}) : encode ({n('pred')} x) = encode x - 1 := by
  cases x <;> rfl
theorem sub (x y : {NUM}) : encode ({SUB} x y) = encode x - encode y := by
  induction y with
  | {n('zero')} => rfl
  | {n('suc')} y ih =>
    change encode ({n('pred')} ({SUB} x y)) = encode x - (encode y + 1)
    rw [pred, ih, Nat.sub_sub]
theorem le (x y : {NUM}) (h : {LE} x y) : encode x ≤ encode y := by
  induction h with
  | {n('zero-le')} y => exact Nat.zero_le _
  | {n('suc-le-suc')} _ _ _ ih => exact Nat.succ_le_succ ih
-- Use the original mod-lt and mod-add-div witnesses for positive divisors.
theorem divMod (x y : {NUM}) :
    encode ({DIV} x y) = encode x / encode y ∧
    encode ({MOD} x y) = encode x % encode y := by
  cases y with
  | {n('zero')} =>
    change _ = encode x / 0 ∧ _ = encode x % 0
    rw [Nat.div_zero, Nat.mod_zero]
    cases x <;> exact ⟨rfl, rfl⟩
  | {n('suc')} y =>
    let b := {SUCC} y
    have pos : 0 < encode b := Nat.succ_pos _
    have small : encode ({MOD} x b) < encode b :=
      le _ _ ({n('mod-lt')} x b ({n('zero-lt-suc')} y))
    have sum := congrArg encode ({n('mod-add-div')} x b).proof
    rw [add, mul] at sum
    constructor
    · have q := congrArg (fun z => z / encode b) sum
      dsimp only at q
      rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt small, Nat.zero_add] at q
      exact q
    · have r := congrArg (fun z => z % encode b) sum
      dsimp only at r
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] at r
      exact r
theorem div (x y : {NUM}) : encode ({DIV} x y) = encode x / encode y := (divMod x y).1
theorem mod (x y : {NUM}) : encode ({MOD} x y) = encode x % encode y := (divMod x y).2
theorem dvd (x y : {NUM}) : Nonempty ({DVD} x y) ↔ encode x ∣ encode y := by
  change Nonempty (AnttQuotTrunc (PSigma fun k : {NUM} => AnttPath y ({MUL} x k))) ↔ _
  rw [anttTruncNonempty]
  constructor
  · rintro ⟨⟨k, h⟩⟩
    exact ⟨encode k, (congrArg encode h.proof).trans (mul x k)⟩
  · rintro ⟨k, h⟩
    refine ⟨⟨decode k, ⟨?_⟩⟩⟩
    have he : encode y = encode ({MUL} x (decode k)) := by
      rw [mul, encodeDecode, h]
    exact (decodeEncode y).symm.trans ((congrArg decode he).trans (decodeEncode _))
""" + "\n".join("#print axioms " + name for name in LAWS) + "\nend Antt.Standard\n"


def check(path: Path, source, expected):
    path.write_text(source + obligations())
    diagnostics = check_file(path, timeout=600)
    errors = [d["data"] for d in diagnostics if d["severity"] == "error"]
    if errors:
        raise ValueError("\n".join(errors))
    audited = audit(diagnostics)
    dependencies = {name: audited["Antt.Standard." + name] for name in LAWS}
    for name, axioms in dependencies.items():
        if set(axioms) - {"propext"}:
            raise ValueError(f"unexpected axiom for {name}: {axioms}")
    seals = {name: audited[name] for name in sorted(expected)}
    for name, axioms in seals.items():
        if set(axioms) - {"Quot.sound", "propext"}:
            raise ValueError(f"unexpected axiom for {name}: {axioms}")
    return dependencies, seals
