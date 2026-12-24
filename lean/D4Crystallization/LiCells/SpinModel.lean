-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinSlice

@[expose] public section

/-!
# Quadratics and their discriminants in the canonical frame

The complex variables are a, ib, c, id, e, f, ig. The distinction between
these variables and the original real coordinates is explicit in `embed`.
The middle coefficient and the six discriminants suffice for the central
recurrence. All discriminants are independent of the sign of g.
-/

noncomputable section
namespace D4.Spin
open Polynomial
open scoped ComplexConjugate

structure Coord where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ
  g : ℂ

def embed (a b c d e f g : ℝ) : Coord :=
  ⟨a,Complex.I*b,c,Complex.I*d,e,f,Complex.I*g⟩

structure Coord.Legal (x : Coord) : Prop where
  lhs : x.e^2 + x.a^2 - x.b^2 = 1
  rhs : x.f^2 - x.g^2 + x.c^2 - x.d^2 = 1
  mix : x.e*x.f + x.a*x.c - x.b*x.d = 0

theorem Relations.legal {a b c d e f g : ℝ} (h : Relations a b c d e f g) :
    (embed a b c d e f g).Legal := by
  obtain ⟨g₂,m,e₂⟩ := h
  constructor
  · simp only [embed,mul_pow,Complex.I_sq,← Complex.ofReal_pow]
    rw [e₂]
    push_cast
    ring
  · simp only [embed,mul_pow,Complex.I_sq,← Complex.ofReal_pow]
    rw [g₂]
    push_cast
    ring
  · have hm := congrArg (fun t : ℝ => (t:ℂ)) m
    simp only [embed,mul_mul_mul_comm Complex.I _ Complex.I,← pow_two,Complex.I_sq]
    push_cast at hm
    linear_combination hm

theorem Relations.flip {a b c d e f g : ℝ} (h : Relations a b c d e f g) :
    Relations a b c d e f (-g) := ⟨by rw [neg_sq,h.gg],h.ef,h.ee⟩

namespace Coord

def J (x : Coord) := x.e*x.g

def S (x : Coord) :=
  (x.a*x.d-x.b*x.c)^2 + x.a^2 - x.b^2 + x.c^2 - x.d^2 - 1

def A (x : Coord) : Quad :=
  ⟨(x.c-x.d)*x.e - (x.a-x.b)*(x.f+x.g), 2*(x.a*x.d-x.b*x.c-x.J),
   (x.c+x.d)*x.e - (x.a+x.b)*(x.f-x.g)⟩

def B (x : Coord) (z : ℂ) : Quad :=
  ⟨-z*x.e,x.a-x.b+z*(x.a+x.b),x.e⟩

def D (x : Coord) (z : ℂ) : Quad :=
  ⟨-z*(x.f+x.g),x.c-x.d+z*(x.c+x.d),x.f-x.g⟩

def U (x : Coord) (z : ℂ) := z*(x.a+x.b)-(x.a-x.b)

def V (x : Coord) (z : ℂ) := z*(x.c+x.d)-(x.c-x.d)

variable {x : Coord}

theorem Legal.square (h : x.Legal) : x.J^2 = x.S := by
  unfold J S
  linear_combination (x.e*x.f-x.a*x.c+x.b*x.d)*h.mix -
    (x.f^2-x.g^2)*h.lhs - (1-x.a^2+x.b^2)*h.rhs

theorem Legal.aa (h : x.Legal) : x.A.disc x.A = -4 := by
  simp only [Quad.disc,A,J]
  linear_combination 4*(x.a*x.c-x.b*x.d+x.e*x.f)*h.mix -
    4*(x.c^2-x.d^2+x.f^2-x.g^2)*h.lhs - 4*h.rhs

theorem Legal.ab (h : x.Legal) (z : ℂ) : x.A.disc (x.B z) = 2*x.V z := by
  simp only [Quad.disc,A,B,J,V]
  linear_combination 2*(z*(x.c+x.d)-(x.c-x.d))*h.lhs -
    2*(z*(x.a+x.b)-(x.a-x.b))*h.mix

theorem Legal.ad (h : x.Legal) (z : ℂ) : x.A.disc (x.D z) = -2*x.U z := by
  simp only [Quad.disc,A,D,J,U]
  linear_combination -2*(z*(x.a+x.b)-(x.a-x.b))*h.rhs +
    2*(z*(x.c+x.d)-(x.c-x.d))*h.mix

theorem Legal.bb (h : x.Legal) (z : ℂ) : (x.B z).disc (x.B z) = (x.U z)^2+4*z := by
  simp only [Quad.disc,B,U]
  linear_combination 4*z*h.lhs

theorem Legal.bd (h : x.Legal) (z : ℂ) : (x.B z).disc (x.D z) = x.U z*x.V z := by
  simp only [Quad.disc,B,D,U,V]
  linear_combination 4*z*h.mix

theorem Legal.dd (h : x.Legal) (z : ℂ) : (x.D z).disc (x.D z) = (x.V z)^2+4*z := by
  simp only [Quad.disc,D,V]
  linear_combination 4*z*h.rhs

def fstCol (x : Coord) (t : ℂ) : Col :=
  ((x.a-x.b)*t+x.e,-x.e*t+(x.a+x.b))

def sndCol (x : Coord) (t : ℂ) : Col :=
  ((x.c-x.d)*t+x.f-x.g,-(x.f+x.g)*t+(x.c+x.d))

theorem first_eval (x : Coord) (z t : ℂ) :
    lin (1,t*z) (x.fstCol t) = (x.B z).poly.eval t := by
  simp only [lin,fstCol,B,Quad.poly,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

theorem second_eval (x : Coord) (z t : ℂ) :
    lin (1,t*z) (x.sndCol t) = (x.D z).poly.eval t := by
  simp only [lin,sndCol,D,Quad.poly,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

theorem det_eval (x : Coord) (t : ℂ) :
    det (x.fstCol t) (x.sndCol t) = x.A.poly.eval t := by
  simp only [det,fstCol,sndCol,A,J,Quad.poly,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

end Coord

theorem first_model (a b c d e f g : ℝ) (t : ℂ) :
    act (q (vec a b e 0)) (t,1) = (embed a b c d e f g).fstCol t := by
  apply Prod.ext <;> apply Complex.ext <;> simp [act,q,vec,Coord.fstCol,embed]

theorem second_model (a b c d e f g : ℝ) (t : ℂ) :
    act (q (vec c d f g)) (t,1) = (embed a b c d e f g).sndCol t := by
  apply Prod.ext <;> apply Complex.ext <;> simp [act,q,vec,Coord.sndCol,embed] <;> ring

variable {s : ℕ}

theorem sliced_model (m : ℕ) (j : Fin (s+1)) (a b c d e f g : ℝ) (z : ℂ) :
    let x := embed a b c d e f g
    sliced (feature m j (model a b c d e f g)) z =
      power3 x.A (x.B z) (x.D z) m (s-j.val) j.val := by
  apply Polynomial.funext
  intro t
  rw [sliced_eval,feature_ev]
  simp only [form,args,model,first_model a b c d e f g,second_model a b c d e f g,
    Coord.first_eval,Coord.second_eval,Coord.det_eval,power3,eval_mul,eval_pow,mul_assoc]

theorem weighted_model (m : ℕ) (j : Fin (s+1)) (a b c d e f g : ℝ) (z : ℂ) :
    let x := embed a b c d e f g
    weighted x.A (x.B z) (x.D z) (m+s) m (s-j.val) j.val =
      ((m+s).factorial:ℂ)^2 * (slice (feature m j (model a b c d e f g)) (m+s)).eval z := by
  rw [slice_eval,sliced_model]
  rfl

end D4.Spin
