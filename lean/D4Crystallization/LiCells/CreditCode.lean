-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Init

@[expose] public section

/-! A signed radix code for polynomials of individual degrees at most
sixteen. The two unsigned words avoid an arithmetic sign extension for
each input term. The size field bounds the coefficient one-norm. -/
namespace D4.Credit.Triple

structure Degree where
  x : Nat
  y : Nat
  z : Nat

def Degree.key (d : Degree) := Nat.add d.x (Nat.mul 17 (Nat.add d.y (Nat.mul 17 d.z)))
def Degree.add (d e : Degree) : Degree :=
  ⟨Nat.add d.x e.x,Nat.add d.y e.y,Nat.add d.z e.z⟩
def Degree.join (d e : Degree) : Degree :=
  ⟨Nat.max d.x e.x,Nat.max d.y e.y,Nat.max d.z e.z⟩
def Degree.ok (d : Degree) := Nat.ble d.x 16 && Nat.ble d.y 16 && Nat.ble d.z 16

structure Code where
  plus : Nat
  minus : Nat
  size : Nat
  deg : Degree

namespace Code
def diff (a : Code) : Int := Int.sub (Int.ofNat a.plus) (Int.ofNat a.minus)

def zero : Code := ⟨0,0,0,⟨0,0,0⟩⟩
def positive (w : Nat) (d : Degree) (v : Nat) : Code :=
  ⟨Nat.shiftLeft v (Nat.mul w d.key),0,v,d⟩
def negative (w : Nat) (d : Degree) (v : Nat) : Code :=
  ⟨0,Nat.shiftLeft v (Nat.mul w d.key),v,d⟩

def mono (w : Nat) (d : Degree) : Int → Code
  | .ofNat n => positive w d n
  | .negSucc n => negative w d (Nat.succ n)

def plusCode (a b : Code) : Code :=
  ⟨Nat.add a.plus b.plus, Nat.add a.minus b.minus, Nat.add a.size b.size, a.deg.join b.deg⟩

def negCode (a : Code) : Code := ⟨a.minus,a.plus,a.size,a.deg⟩

def times (a b : Code) : Code :=
  ⟨Nat.add (Nat.mul a.plus b.plus) (Nat.mul a.minus b.minus),
   Nat.add (Nat.mul a.plus b.minus) (Nat.mul a.minus b.plus),
   Nat.mul a.size b.size, a.deg.add b.deg⟩

def same (w : Nat) (a b : Code) :=
  a.deg.ok && b.deg.ok && Nat.blt (Nat.add a.size b.size) (Nat.shiftLeft 1 w) &&
    Nat.beq (Nat.add a.plus b.minus) (Nat.add b.plus a.minus)

end Code

inductive Shape where
  | diagonal
  | common
  | mixed
  | single
  | plain

def Shape.project (s : Shape) (u v a b c d : Nat) : Degree :=
  match s with
  | .diagonal => ⟨Nat.add (Nat.add (Nat.add u v) b) c,0,0⟩
  | .common => ⟨Nat.add u c,Nat.add v b,d⟩
  | .mixed => ⟨Nat.add a b,Nat.add c d,u⟩
  | .single => ⟨Nat.add (Nat.add (Nat.add a b) c) d,0,0⟩
  | .plain => ⟨u,v,a⟩

def one (s : Shape) (w f t : Nat) : Code :=
  let k := Nat.mod t 1073741824
  let d := s.project (k/33554432) (k/1048576%32) (k/32768%32) (k/1024%32) (k/32%32) (k%32)
  let v := Nat.mod (Nat.shiftRight t 30) (Nat.shiftLeft 1 f)
  Code.mono w d (Int.sub (Int.ofNat v) (Int.ofNat (Nat.shiftLeft 1 (f-1))))

def part (s : Shape) (w f : Nat) : Nat → Nat → Code
  | 0, _ => Code.zero
  | i+1, t =>
    if Nat.beq t 0 then Code.zero
    else (one s w f t).plusCode (part s w f i (Nat.shiftRight t (Nat.add f 30)))

def scan (s : Shape) (w f : Nat) : List Nat → Code
  | [] => Code.zero
  | t::ts => (part s w f 32 t).plusCode (scan s w f ts)

end D4.Credit.Triple
