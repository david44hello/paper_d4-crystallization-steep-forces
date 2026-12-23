-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BernBlock

@[expose] public section

/-! Cyclically permuting coordinates only changes the indexing stride.
The packed word itself stays in one fixed order. -/
namespace D4.BernBlock

inductive Axis where
  | x | y | z
  deriving Repr, DecidableEq

namespace Axis

def next : Axis → Axis
  | x => y
  | y => z
  | z => x

def stride : Axis → Nat
  | x => 1
  | y => 17
  | z => 289

def index (a : Axis) (i j k : Nat) := match a with
  | x => i + 17*j + 289*k
  | y => k + 17*i + 289*j
  | z => j + 17*k + 289*i

theorem cycle (a : Axis) (i j k : Nat) : a.next.index j k i = a.index i j k := by
  cases a <;> rfl

theorem index_lt (a : Axis) {i j k : Nat} (hi : i < 17) (hj : j < 17) (hk : k < 17) :
    a.index i j k < 4913 := by
  cases a <;> simp only [index] <;> omega

end Axis
end D4.BernBlock
