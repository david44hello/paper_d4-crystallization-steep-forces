-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CreditCode

@[expose] public section

/-! Rational polynomial arithmetic on packed natural number coefficients.
    The width is needed only at variable creation and at comparison. -/
namespace D4.Credit.Triple

structure Q where
  a : Code
  d : Nat

namespace Q

def X (w : Nat) : Q := ⟨Code.positive w ⟨1,0,0⟩ 1,1⟩
def Y (w : Nat) : Q := ⟨Code.positive w ⟨0,1,0⟩ 1,1⟩
def Z (w : Nat) : Q := ⟨Code.positive w ⟨0,0,1⟩ 1,1⟩

def fixed (n : Int) : Code :=
  match n with
  | .ofNat v => ⟨v,0,v,⟨0,0,0⟩⟩
  | .negSucc v => ⟨0,Nat.succ v,Nat.succ v,⟨0,0,0⟩⟩

def const (n : Int) (d : Nat := 1) : Q := ⟨fixed n,d⟩
def num (n : Nat) : Q := const (Int.ofNat n)
instance (n : Nat) : OfNat Q n := ⟨num n⟩

def stretch (k : Nat) (a : Code) : Code :=
  ⟨Nat.mul k a.plus, Nat.mul k a.minus, Nat.mul k a.size, a.deg⟩

def add (p r : Q) : Q :=
  let d := Nat.lcm p.d r.d
  ⟨(stretch (d / p.d) p.a).plusCode (stretch (d / r.d) r.a), d⟩
def neg (p : Q) : Q := ⟨p.a.negCode,p.d⟩
def sub (p r : Q) : Q := add p (neg r)
def mul (p r : Q) : Q := ⟨p.a.times r.a,Nat.mul p.d r.d⟩
def scale (k : Nat) (p : Q) : Q := ⟨stretch k p.a,p.d⟩
def div (p : Q) (k : Nat) : Q := ⟨p.a,Nat.mul p.d k⟩

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : HDiv Q Nat Q := ⟨div⟩

def sum (f : Nat → Q) : Nat → Q
  | 0 => 0
  | n+1 => sum f n + f n

def same (w : Nat) (p r : Q) : Bool :=
  let d := Nat.lcm p.d r.d
  Code.same w (stretch (d / p.d) p.a) (stretch (d / r.d) r.a)

def power (p : Q) : Nat → Q
  | 0 => 1
  | n+1 => power p n * p
instance : Pow Q Nat := ⟨power⟩

end Q
end D4.Credit.Triple
