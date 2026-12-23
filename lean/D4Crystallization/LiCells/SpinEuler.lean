-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinTable
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# The Euler operator for extracting a central coefficient

The operator on a product of n quadratic factors is X d/dX minus n.
Its coefficient at degree n is zero. Applying the operator twice
gives a recurrence in smaller products. No division is used.
-/

noncomputable section
namespace D4.Spin
open Polynomial

structure Quad where
  p : ℂ
  m : ℂ
  q : ℂ

def Quad.poly (A : Quad) : ℂ[X] := C A.p * X^2 + C A.m * X + C A.q

def Quad.disc (A B : Quad) : ℂ := A.m*B.m - 2*(A.p*B.q + A.q*B.p)

def shift (n : ℕ) (f : ℂ[X]) : ℂ[X] := X*derivative f - (n:ℂ[X])*f

def second (n : ℕ) (f : ℂ[X]) : ℂ[X] := shift n (shift n f)

theorem shift_center (n : ℕ) (f : ℂ[X]) : (shift n f).coeff n = 0 := by
  cases n with
  | zero => simp [shift]
  | succ n =>
    rw [shift,coeff_sub,coeff_X_mul,coeff_derivative,coeff_natCast_mul,Nat.cast_succ]
    ring

theorem shift_add (n : ℕ) (f g : ℂ[X]) : shift n (f+g) = shift n f + shift n g := by
  simp only [shift,map_add]
  ring

theorem shift_mul (n m : ℕ) (f g : ℂ[X]) :
    shift (n+m) (f*g) = shift n f*g + f*shift m g := by
  simp only [shift,derivative_mul,Nat.cast_add]
  ring

theorem second_mul (n m : ℕ) (f g : ℂ[X]) :
    second (n+m) (f*g) = second n f*g + 2*shift n f*shift m g + f*second m g := by
  rw [second,shift_mul,shift_add,shift_mul,shift_mul]
  unfold second
  ring

theorem shift_num (n k : ℕ) (f : ℂ[X]) :
    shift n (k*f) = k*shift n f := by
  simp only [shift,derivative_natCast_mul]
  ring

theorem Quad.first (A : Quad) : shift 1 A.poly = C A.p * X^2 - C A.q := by
  simp [shift,poly,derivative_pow,map_ofNat]
  ring

theorem Quad.second_eq (A : Quad) : second 1 A.poly = A.poly - C A.m * X := by
  rw [second,A.first]
  simp [shift,poly,derivative_pow,map_ofNat]
  ring

theorem Quad.mixed (A B : Quad) :
    shift 1 A.poly * shift 1 B.poly =
      A.poly*B.poly - C A.m*X*B.poly - C B.m*X*A.poly + C (A.disc B)*X^2 := by
  rw [A.first,B.first]
  simp only [poly,disc,map_sub,map_add,map_mul,map_ofNat]
  ring

def lower (n : ℕ) (f : ℂ[X]) : ℂ[X] := n*f^(n-1)

def lower₂ (n : ℕ) (f : ℂ[X]) : ℂ[X] := ((n:ℂ[X])*(n-1))*f^(n-2)

theorem cancel_lower (n : ℕ) (f : ℂ[X]) : lower n f * f = n*f^n := by
  cases n with
  | zero => simp [lower]
  | succ n => rw [lower,Nat.add_sub_cancel,mul_assoc,pow_succ]

theorem cancel_lower₂ (n : ℕ) (f : ℂ[X]) :
    lower₂ n f * f = (n-1 : ℂ[X]) * lower n f := by
  cases n with
  | zero => simp [lower₂,lower]
  | succ n =>
    simp only [lower₂,lower,Nat.add_sub_cancel,Nat.cast_succ,add_sub_cancel_right,
      show n+1-2=n-1 by omega]
    have g := cancel_lower n f
    unfold lower at g
    calc
      _ = (n+1 : ℂ[X]) * (n * f^(n-1)*f) := by ring
      _ = _ := by rw [g];ring

theorem shift_pow (n : ℕ) (f : ℂ[X]) :
    shift n (f^n) = lower n f * shift 1 f := by
  rw [shift,shift,derivative_pow,C_eq_natCast,Nat.cast_one,one_mul,mul_sub,cancel_lower]
  unfold lower
  ring

theorem second_pow (n : ℕ) (f : ℂ[X]) :
    second n (f^n) = lower n f * second 1 f + lower₂ n f * (shift 1 f)^2 := by
  cases n with
  | zero => simp [second,shift,lower,lower₂]
  | succ n =>
    rw [second,shift_pow,show lower (n+1) f = (↑(n+1:ℕ):ℂ[X])*f^n by
      rw [lower,Nat.add_sub_cancel],mul_assoc,shift_num,shift_mul,shift_pow]
    simp only [second,lower,lower₂,Nat.cast_succ,add_sub_cancel_right,show n+1-2=n-1 by omega]
    ring

theorem Quad.diagonal (A : Quad) (n : ℕ) :
    second n (A.poly^n) = (n:ℂ[X])^2*A.poly^n -
      (2*n-1:ℂ[X])*C A.m*X*lower n A.poly + C (A.disc A)*X^2*lower₂ n A.poly := by
  rw [second_pow,second_eq,pow_two (shift 1 A.poly),mixed]
  calc
    _ = lower n A.poly * A.poly - C A.m * X * lower n A.poly +
        (lower₂ n A.poly*A.poly)*A.poly -
        2*C A.m*X*(lower₂ n A.poly*A.poly) + C (A.disc A)*X^2*lower₂ n A.poly := by ring
    _ = _ := by rw [cancel_lower₂,mul_assoc ((n:ℂ[X])-1) (lower n A.poly),cancel_lower];ring

theorem Quad.cross (A B : Quad) (n m : ℕ) :
    shift n (A.poly^n) * shift m (B.poly^m) =
      (n:ℂ[X])*(m:ℂ[X])*A.poly^n*B.poly^m -
      (m:ℂ[X])*C A.m*X*lower n A.poly*B.poly^m -
      (n:ℂ[X])*C B.m*X*A.poly^n*lower m B.poly +
      C (A.disc B)*X^2*lower n A.poly*lower m B.poly := by
  rw [shift_pow,shift_pow]
  calc
    _ = lower n A.poly * lower m B.poly * (shift 1 A.poly * shift 1 B.poly) := by ring
    _ = (lower n A.poly*A.poly)*(lower m B.poly*B.poly) -
        C A.m*X*lower n A.poly*(lower m B.poly*B.poly) -
        C B.m*X*(lower n A.poly*A.poly)*lower m B.poly +
        C (A.disc B)*X^2*lower n A.poly*lower m B.poly := by rw [mixed];ring
    _ = _ := by rw [cancel_lower,cancel_lower];ring

end D4.Spin
