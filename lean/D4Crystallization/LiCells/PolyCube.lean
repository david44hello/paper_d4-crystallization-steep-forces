-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyCore
public import D4Crystallization.LiCells.WordBernCalc

@[expose] public section

/-! Each of the six coefficients in Bernstein degree 5 is a trivariate
polynomial on the full cube.
Paper: the sign checks of `cells:checks`.
-/
namespace D4.Cell.Flag.Cube
open D4.Credit.Triple D4.BernBlock

structure Block where
  bits : Nat
  den : Nat
  data : Nat

def side : Edge := ⟨0,1⟩

def Block.check (s : Block) (w : Nat) (p : Form) : Bool :=
  let r := Form.code w p
  good s.bits s.data &&
    Bridge.verify w s.bits s.data 1 side side side r.a r.d s.den

end D4.Cell.Flag.Cube
