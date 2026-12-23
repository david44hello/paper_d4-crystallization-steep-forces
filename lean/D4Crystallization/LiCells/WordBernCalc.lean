-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountQ
public import D4Crystallization.LiCells.BernTree

@[expose] public section

/-! Transform a degree-sixteen Bernstein coefficient cube into a signed
trivariate code in the original variables. Each closed rational interval
contributes its integer length to the sixteenth power as a scale. -/
namespace D4.Credit.Triple.Bridge
open D4.BernBlock

def binom : Nat → Nat
  | 0 | 16 => 1
  | 1 | 15 => 16
  | 2 | 14 => 120
  | 3 | 13 => 560
  | 4 | 12 => 1820
  | 5 | 11 => 4368
  | 6 | 10 => 8008
  | 7 | 9 => 11440
  | 8 => 12870
  | _ => 0

def one (n : Nat) : Code := ⟨n,0,n,⟨0,0,0⟩⟩

def power (s : Code) : Nat → Code
  | 0 => one 1
  | n+1 => s.times (power s n)

def factor (w d : Nat) (I : Edge) (D : Degree) (i : Nat) : Code :=
  let v := Code.positive w D d
  let l := (Code.mono w ⟨0,0,0⟩ I.hi).plusCode v.negCode
  let h := v.plusCode (Code.mono w ⟨0,0,0⟩ I.lo).negCode
  (one (binom i)).times ((power l (Nat.sub 16 i)).times (power h i))

def fold (f g : Nat → Code) : Nat → Code
  | 0 => Code.zero
  | n+1 => (fold f g n).plusCode ((f n).times (g n))

def cut (a n q i : Nat) : Nat :=
  let b := Nat.mul (width a) n
  Nat.mod (Nat.shiftRight q (Nat.mul b i)) (Nat.shiftLeft 1 b)

def coeff (a q i : Nat) : Code :=
  let v := Nat.mod (Nat.shiftRight q (Nat.mul (width a) i)) (Nat.shiftLeft 1 (Nat.succ a))
  (one v).plusCode (one (Nat.shiftLeft 1 a)).negCode

def row (w a q d : Nat) (I : Edge) : Code :=
  fold (factor w d I ⟨1,0,0⟩) (coeff a q) 17

def plane (w a q d : Nat) (I J : Edge) : Code :=
  fold (factor w d J ⟨0,1,0⟩) (fun j => row w a (cut a 17 q j) d I) 17

def packed (w a q d : Nat) (I J K : Edge) : Code :=
  fold (factor w d K ⟨0,0,1⟩) (fun k => plane w a (cut a 289 q k) d I J) 17

def scale (I J K : Edge) : Nat := Nat.pow (I.len * J.len * K.len).toNat 16

def verify (w a q d : Nat) (I J K : Edge) (A : Code) (p r : Nat) : Bool :=
  let b := Nat.mul r (scale I J K)
  Nat.blt 0 b && Q.same w ⟨A,p⟩ ⟨packed w a q d I J K,b⟩

end D4.Credit.Triple.Bridge
