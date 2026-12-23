-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinEuler
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Central coefficient of three powers of quadratics

The recurrence deletes one or two factors. Every coefficient is an
integer polynomial in the three middle coefficients and six polarized
discriminants after scaling by the square of the factorial of total degree.
-/

noncomputable section
namespace D4.Spin
open Polynomial

def power3 (A B D : Quad) (a b c : ℕ) := A.poly^a * B.poly^b * D.poly^c

def center (A B D : Quad) (n a b c : ℕ) : ℂ := (power3 A B D a b c).coeff n

def weighted (A B D : Quad) (n a b c : ℕ) : ℂ :=
  (n.factorial:ℂ)^2 * center A B D n a b c

theorem split_second (f g h : ℂ[X]) (a b c : ℕ) :
    second (a+b+c) (f*g*h) =
    second a f*g*h + f*second b g*h + f*g*second c h +
    2*((shift a f*shift b g)*h + (shift a f*shift c h)*g + (shift b g*shift c h)*f) := by
  rw [second_mul,second_mul,shift_mul]
  ring

def del₁ (A B D : Quad) (a b c : ℕ) : ℂ[X] :=
  C (a*A.m) * power3 A B D (a-1) b c +
  C (b*B.m) * power3 A B D a (b-1) c +
  C (c*D.m) * power3 A B D a b (c-1)

def del₂ (A B D : Quad) (a b c : ℕ) : ℂ[X] :=
  C (a*(a-1:ℂ)*A.disc A) * power3 A B D (a-2) b c +
  C (b*(b-1:ℂ)*B.disc B) * power3 A B D a (b-2) c +
  C (c*(c-1:ℂ)*D.disc D) * power3 A B D a b (c-2) +
  C (2*a*b*A.disc B) * power3 A B D (a-1) (b-1) c +
  C (2*a*c*A.disc D) * power3 A B D (a-1) b (c-1) +
  C (2*b*c*B.disc D) * power3 A B D a (b-1) (c-1)

set_option maxHeartbeats 800000 in
theorem second3 (A B D : Quad) (a b c : ℕ) :
    second (a+b+c) (power3 A B D a b c) =
      C (((a:ℂ)+b+c)^2) * power3 A B D a b c -
      C (2*((a:ℂ)+b+c)-1) * (X * del₁ A B D a b c) +
      X^2 * del₂ A B D a b c := by
  unfold power3
  rw [split_second,A.diagonal,B.diagonal,D.diagonal,A.cross B,A.cross D,B.cross D]
  simp only [del₁,del₂,power3,lower,lower₂,map_mul,map_pow,map_add,map_sub,map_one,
    map_ofNat,C_eq_natCast]
  ring

def firstAt (A B D : Quad) (f : ℕ → ℕ → ℕ → ℂ) (a b c : ℕ) : ℂ :=
  a*A.m * f (a-1) b c +
  b*B.m * f a (b-1) c +
  c*D.m * f a b (c-1)

def secondAt (A B D : Quad) (f : ℕ → ℕ → ℕ → ℂ) (a b c : ℕ) : ℂ :=
  a*(a-1:ℂ)*A.disc A * f (a-2) b c +
  b*(b-1:ℂ)*B.disc B * f a (b-2) c +
  c*(c-1:ℂ)*D.disc D * f a b (c-2) +
  2*a*b*A.disc B * f (a-1) (b-1) c +
  2*a*c*A.disc D * f (a-1) b (c-1) +
  2*b*c*B.disc D * f a (b-1) (c-1)

theorem center_rec (A B D : Quad) (n a b c : ℕ) (h : a+b+c=n) (hp : 2 ≤ n) :
    (n:ℂ)^2 * center A B D n a b c =
    (2*n-1:ℂ)*firstAt A B D (center A B D (n-1)) a b c -
    secondAt A B D (center A B D (n-2)) a b c := by
  have r : (second (a+b+c) (power3 A B D a b c)).coeff n = 0 := by
    rw [h,second,shift_center]
  rw [second3,← Nat.cast_add,← Nat.cast_add,h,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',if_pos hp] at r
  have e : (X*del₁ A B D a b c).coeff n = (del₁ A B D a b c).coeff (n-1) := by
    cases n with
    | zero => omega
    | succ n => exact coeff_X_mul _ _
  rw [e] at r
  simp only [del₁,del₂,coeff_add,coeff_C_mul] at r
  unfold center firstAt secondAt
  linear_combination r

theorem center_one (A B D : Quad) (a b c : ℕ) (h : a+b+c=1) :
    center A B D 1 a b c = firstAt A B D (center A B D 0) a b c := by
  have ha : a ≤ 1 := by omega
  have hb : b ≤ 1 := by omega
  have hc : c ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | omega | simp [center,power3,firstAt,Quad.poly,coeff_X_pow]

theorem center_zero (A B D : Quad) : weighted A B D 0 0 0 0 = 1 := by
  simp [weighted,center,power3]

theorem weighted_rec (A B D : Quad) (n a b c : ℕ) (h : a+b+c=n) (hp : 1 ≤ n) :
    weighted A B D n a b c =
    (2*n-1:ℂ) * firstAt A B D (weighted A B D (n-1)) a b c -
    (n-1:ℂ)^2 * secondAt A B D (weighted A B D (n-2)) a b c := by
  match n with
  | 0 => omega
  | 1 => simp [weighted,center_one A B D a b c h]; norm_num [firstAt,weighted]
  | n+2 =>
    have r := center_rec A B D (n+2) a b c h (by omega)
    simp only [weighted,show n+2-1=n+1 by omega,Nat.add_sub_cancel,Nat.factorial_succ,firstAt,secondAt,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at r ⊢
    linear_combination ((n+1:ℂ)*(n.factorial:ℂ))^2*r

end D4.Spin
