-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyExpr

@[expose] public section

/-! One-dimensional unbounded-axis variant for degree 21.
Paper: the sign checks of `cells:checks`. -/
namespace D4.Cell.Flag.Uni
open D4.Credit.Triple Form

def thin (a : Code) : Bool :=
  Nat.blt a.deg.x 4913 && Nat.beq a.deg.y 0 && Nat.beq a.deg.z 0

def matchCode (w : Nat) (a b : Code) : Bool :=
  thin a && thin b && Nat.blt (Nat.add a.size b.size) (Nat.shiftLeft 1 w) &&
    Nat.beq (Nat.add a.plus b.minus) (Nat.add b.plus a.minus)

def matchQ (w : Nat) (a b : Q) : Bool :=
  let d := Nat.lcm a.d b.d
  matchCode w (Q.stretch (d/a.d) a.a) (Q.stretch (d/b.d) b.a)

def series (l r : Form) : List Nat → Form
  | [] => 0
  | k::ks => scalar k 0 * l ^ ks.length + r * series l r ks

structure Piece where
  lo : Int
  hi : Int
  scale : Nat
  den : Nat
  co : List Nat

def Piece.poly (p : Piece) : Form :=
  scalar 1 (p.den - 1) *
    series (scalar p.hi 0 - scalar p.scale 0 * x) (scalar p.scale 0 * x - scalar p.lo 0) p.co

def Piece.ok (p : Piece) (f : Form) (w : Nat) : Bool :=
  Nat.blt 0 p.den && matchQ w (code w f) (code w p.poly)

end D4.Cell.Flag.Uni
