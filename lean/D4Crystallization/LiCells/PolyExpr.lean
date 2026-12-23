-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountQ

@[expose] public section

/-! Rational polynomial syntax, with nonzero denominators by construction.
Paper: the sign checks of `cells:checks`. -/
namespace D4.Cell.Flag
open D4.Credit.Triple

inductive Form where
  | x | y | z
  | scalar (n : Int) (d : Nat)
  | plus (p q : Form)
  | times (p q : Form)
  | minus (p q : Form)
  | opp (p : Form)
  | power (p : Form) (k : Nat)

namespace Form
instance : Add Form := ⟨plus⟩
instance : Mul Form := ⟨times⟩
instance : Sub Form := ⟨minus⟩
instance : Neg Form := ⟨opp⟩
instance : Pow Form Nat := ⟨power⟩
instance (n : Nat) : OfNat Form n := ⟨scalar n 0⟩

def frac (n : Int) (d : Nat) : Form := scalar n (d-1)

def total (f : Nat → Form) : Nat → Form
  | 0 => 0
  | n+1 => total f n + f n

def code (w : Nat) : Form → Q
  | x => Q.X w
  | y => Q.Y w
  | z => Q.Z w
  | scalar n d => Q.const n (d+1)
  | plus p q => code w p + code w q
  | times p q => code w p * code w q
  | minus p q => code w p - code w q
  | opp p => -code w p
  | power p k => code w p ^ k

end Form
end D4.Cell.Flag
