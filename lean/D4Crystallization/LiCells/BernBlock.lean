-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Init

@[expose] public section

/-! A packed degree sixteen de Casteljau step. Shifted scaled coefficient
deficits use w+2 bits each. The high bit is reserved for addition. -/
namespace D4.BernBlock

def width (w : Nat) := w+2
def runs (bits n pat : Nat) : Nat :=
  (((1 <<< (bits*n)) - 1) / ((1 <<< bits) - 1)) * pat

def lowMask (w : Nat) := runs (width w) 4913 ((1 <<< (w+1)) - 1)
def signMask (w : Nat) := runs (width w) 4913 (1 <<< w)
def face (w s : Nat) := runs (width w * (s*17)) (4913 / (s*17)) ((1 <<< (width w*s)) - 1)
def good (w q : Nat) := Nat.beq (q &&& signMask w) (signMask w)

def stage (w s q : Nat) : Nat → Nat
  | 0 => q &&& lowMask w
  | j+1 =>
    let a := stage w s q j
    ((a + (a >>> (width w*s))) >>> 1) &&& lowMask w

def collect (w s q : Nat) (right : Bool) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let offset := width w * (s*i)
    let field := face w s <<< offset
    let values := bif right then stage w s q (16-i) else stage w s q i <<< offset
    collect w s q right i ||| (field &&& values)

def half (w s q : Nat) (right : Bool) := collect w s q right 17

end D4.BernBlock
