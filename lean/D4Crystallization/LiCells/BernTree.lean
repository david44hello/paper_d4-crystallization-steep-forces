-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BernAxis

@[expose] public section

/-! Closed subboxes use an integer grid with a common positive denominator.
A rotation only changes the stride and the order of the axes. A split
doubles the denominator, so there is no rational arithmetic in the test. -/
namespace D4.BernBlock

structure Edge where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

namespace Edge
def twice (a : Edge) : Edge := ⟨2*a.lo, 2*a.hi⟩
def left (a : Edge) : Edge := ⟨2*a.lo, a.lo+a.hi⟩
def right (a : Edge) : Edge := ⟨a.lo+a.hi, 2*a.hi⟩
def len (a : Edge) := a.hi-a.lo
end Edge

def below (d : Nat) (h u v : Int) : Bool :=
  let n := (d:Int)
  let t := n*n
  let dif := u*v - h*n
  decide (0 < u+v ∧ 0 < dif ∧ (t-u*u)*(t-v*v) < dif*dif)

def discardOne (d : Nat) (I J K : Edge) :=
  below d I.hi J.lo K.lo || below d I.hi (-J.hi) (-K.hi)

def discard (d : Nat) (I J K : Edge) :=
  discardOne d I J K || discardOne d J K I || discardOne d K I J

def short (I J K : Edge) := decide (I.len < J.len ∨ I.len < K.len)

def pass (w : Nat) : Nat → Axis → Nat → Edge → Edge → Edge → Nat → Bool
  | 0, _, d, I, J, K, q => good w q || discard d I J K
  | fuel+1, a, d, I, J, K, q =>
    good w q || discard d I J K ||
    (bif short I J K then pass w fuel a.next d J K I q else
      pass w fuel a.next (2*d) J.twice K.twice I.left (half w a.stride q false) &&
      pass w fuel a.next (2*d) J.twice K.twice I.right (half w a.stride q true))
termination_by structural fuel => fuel

end D4.BernBlock
