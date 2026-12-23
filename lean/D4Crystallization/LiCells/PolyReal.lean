-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyCore
public import D4Crystallization.LiCells.PolyExprSound
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Real values of the polynomial tables used by the scalar estimates.
Paper: the polynomials of `cells:data` (`cells:table1`, `cells:table2`). -/
noncomputable section
namespace D4.Cell.Flag
open Finset hiding val
open Form

def coefR (p : List ℤ) (i : ℕ) : ℝ := (↑((p[i]?).getD 0) : ℝ) / 1000000000

def value (p : List ℤ) (t : ℝ) : ℝ :=
  ∑ i ∈ range p.length, coefR p i * t^i

def slope (p : List ℤ) (t : ℝ) : ℝ :=
  ∑ i ∈ range p.length, coefR p i * i * t^(i-1)

def bound8 (t : ℝ) : ℝ :=
  ∑ i ∈ range Poly.B8.length, coefR Poly.B8 i * t^i * (1 / (↑(2*i+5 : ℕ):ℝ))

def g (s q : ℝ) : ℝ :=
  value Poly.G0 q + s*value Poly.G1 q + s^2*value Poly.G2 q +
    s^3*value Poly.G3 q + s^4*value Poly.G4 q

def momentR (n j : ℕ) : ℝ := (Poly.numerator j : ℝ) / Poly.denominator n j

def vertex5 (s q : ℝ) : ℝ :=
  ∑ n ∈ range Poly.B5.length, coefR Poly.B5 n * ∑ i ∈ range (n+1),
    (n.choose i : ℝ) * (1 / (↑(i+1 : ℕ):ℝ)) * s^i * q^(n-i) * momentR (2*(n-i)+2) (i+1)

def avgPower (b c d : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ) * b^i * (2*momentR (2*(n-i)+1) i) *
    ∑ j ∈ range (n-i+1), ((n-i).choose j : ℝ) * c^j * d^(n-i-j) * momentR (2*(n-i-j)) j

def avg (p : List ℤ) (m t r : ℝ) : ℝ :=
  ∑ n ∈ range p.length, coefR p n * avgPower ((1+2*m)/3) ((1+t)/2) (1-2*r/5) n

theorem pick_eq (n i : ℕ) : Poly.pick n i = n.choose i := by
  induction n generalizing i with
  | zero => cases i <;> simp [Poly.pick]
  | succ n h => cases i <;> simp [Poly.pick,h,Nat.choose_succ_succ]

theorem den_pos (n j : ℕ) : 0 < Poly.denominator n j := by
  induction j with
  | zero => simp [Poly.denominator]
  | succ j h =>
    rw [Poly.denominator]
    exact Nat.mul_pos h (by omega)

namespace Poly
variable {a b c : ℝ} {u v r : Form}

@[simp] theorem val_one : val a b c 1 = 1 := by simpa using (val_nat (a:=a) (b:=b) (c:=c) 1)
@[simp] theorem val_two : val a b c 2 = 2 := by simpa using (val_nat (a:=a) (b:=b) (c:=c) 2)
@[simp] theorem val_three : val a b c 3 = 3 := by simpa using (val_nat (a:=a) (b:=b) (c:=c) 3)
@[simp] theorem val_four : val a b c 4 = 4 := by simpa using (val_nat (a:=a) (b:=b) (c:=c) 4)
@[simp] theorem val_72 : val a b c 72 = 72 := by simpa using (val_nat (a:=a) (b:=b) (c:=c) 72)
@[simp] theorem val_144 : val a b c 144 = 144 := by simpa using (val_nat (a:=a) (b:=b) (c:=c) 144)

@[simp] theorem val_natF (i : ℕ) : val a b c (natF i) = (i:ℝ) := val_nat i

@[simp] theorem val_coef (p : List ℤ) (i : ℕ) :
    val a b c (coef p i) = coefR p i := by
  unfold coef coefR
  rw [val_frac _ (by decide)]
  norm_num

@[simp] theorem val_series (p : List ℤ) :
    val a b c (series p u) = value p (val a b c u) := by simp [series,value]

@[simp] theorem val_slope (p : List ℤ) :
    val a b c (slope p u) = Flag.slope p (val a b c u) := by simp [slope,Flag.slope]

@[simp] theorem val_a8 :
    val a b c (a8 u) = bound8 (val a b c u) := by
  unfold a8 bound8
  rw [val_total]
  refine sum_congr rfl fun i _ => ?_
  rw [val_mul,val_mul,val_coef,val_pow,val_frac _ (by omega),Int.cast_one]

@[simp] theorem val_g :
    val a b c (g u v) = Flag.g (val a b c u) (val a b c v) := by simp [g,Flag.g]

@[simp] theorem val_moment (n j : ℕ) :
    val a b c (moment n j) = Flag.momentR n j := by
  rw [moment,val_frac _ (den_pos n j),Int.cast_natCast]
  rfl

@[simp] theorem val_vertex5 :
    val a b c (vertex5 u v) = Flag.vertex5 (val a b c u) (val a b c v) := by
  unfold vertex5 Flag.vertex5
  rw [val_total]
  refine sum_congr rfl fun n _ => ?_
  rw [val_mul,val_coef,val_total]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [val_mul,val_natF,pick_eq,val_pow,val_moment]
  rw [val_frac _ (by omega),Int.cast_one]

@[simp] theorem val_avgPower (n : ℕ) :
    val a b c (avgPower u v r n) =
      Flag.avgPower (val a b c u) (val a b c v) (val a b c r) n := by
  simp [avgPower,Flag.avgPower,pick_eq]

@[simp] theorem val_avg (p : List ℤ) :
    val a b c (avg p u v r) = Flag.avg p (val a b c u) (val a b c v) (val a b c r) := by
  have hB : val a b c (baseB u) = (1+2*val a b c u)/3 := by
    rw [baseB,val_mul,val_add,val_mul,val_one,val_two,val_frac _ (by decide)]
    norm_num
    ring
  have hC : val a b c (baseC v) = (1+val a b c v)/2 := by
    rw [baseC,val_mul,val_add,val_one,val_frac _ (by decide)]
    norm_num
    ring
  have hD : val a b c (baseD r) = 1-2*val a b c r/5 := by
    rw [baseD,val_sub,val_mul,val_mul,val_one,val_two,val_frac _ (by decide)]
    norm_num
    ring
  simp [avg,Flag.avg,hB,hC,hD]

end Poly
end D4.Cell.Flag
