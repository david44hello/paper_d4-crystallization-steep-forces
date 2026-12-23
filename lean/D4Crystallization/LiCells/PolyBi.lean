-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyUni

@[expose] public section

namespace D4.Cell.Flag.Bi
open D4.Credit.Triple Form

/-! Nonnegative products in two real variables.
Paper: the sign checks of `cells:checks`. -/

structure Seg where
  lo : Int
  hi : Int
  scale : Nat

def Seg.left (p : Seg) (t : Form) := scalar p.hi 0 - scalar p.scale 0 * t
def Seg.right (p : Seg) (t : Form) := scalar p.scale 0 * t - scalar p.lo 0

def layer (l r : Form) : List Form → Form
  | [] => 0
  | k::ks => if ks.isEmpty then k else k * l ^ ks.length + r * layer l r ks

structure Rect where
  a : Seg
  b : Seg
  den : Nat
  co : List (List Nat)

def Rect.poly (p : Rect) : Form :=
  scalar 1 (p.den - 1) *
    layer (p.b.left y) (p.b.right y) (p.co.map (fun row => layer (p.a.left x) (p.a.right x) (row.map fun k : Nat => scalar k 0)))

def Rect.ok (p : Rect) (f : Form) (w : Nat) : Bool :=
  Nat.blt 0 p.den && Q.same w (code w f) (code w p.poly)

end D4.Cell.Flag.Bi
