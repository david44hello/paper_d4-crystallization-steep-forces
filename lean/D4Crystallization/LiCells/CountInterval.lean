-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Radial

@[expose] public section

/-! An integer polynomial sign check used for both the 78-site count and
    the mixed exterior bound. Coefficients are written in ascending order.
    For a ≤ d x < b, use the positive variable y = (d x - a)/(b - d x)
    and clear the positive denominator d(1+y). -/
noncomputable section
namespace D4
namespace SignCheck

def evalP : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x * evalP p x

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def times (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::p => k*a :: times k p

def lin (a b : ℤ) (p : List ℤ) : List ℤ :=
  plus (times a p) (0::times b p)

def powers (d : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => lin d d (powers d n)

def changeVar (a b d : ℤ) : List ℤ → List ℤ
  | [] => []
  | c::p => plus (times c (powers d (p.length+1))) (lin a b (changeVar a b d p))

theorem addP (p q : List ℤ) (x : ℝ) :
    evalP (plus p q) x = evalP p x + evalP q x := by
  induction p generalizing q with
  | nil => simp [plus,evalP]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,evalP]
    | cons b q => simp only [plus,evalP,Int.cast_add,ih]; ring

theorem scaleP (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalP (times k p) x = k * evalP p x := by
  induction p with
  | nil => simp [times,evalP]
  | cons a p ih => simp only [times,evalP,Int.cast_mul,ih]; ring

theorem linearP (a b : ℤ) (p : List ℤ) (x : ℝ) :
    evalP (lin a b p) x = (a + b*x) * evalP p x := by
  rw [lin,addP,scaleP,evalP,scaleP,Int.cast_zero]
  ring

theorem powerP (d : ℤ) (n : ℕ) (y : ℝ) :
    evalP (powers d n) y = (d + d*y)^n := by
  induction n with
  | zero => simp [powers,evalP]
  | succ n ih => rw [powers,linearP,ih,pow_succ,mul_comm]

theorem changeP (p : List ℤ) (a b d : ℤ) (x y : ℝ)
    (h : a + b*y = (d + d*y)*x) :
    evalP (changeVar a b d p) y = (d + d*y)^p.length * evalP p x := by
  induction p with
  | nil => simp [changeVar,evalP]
  | cons c p ih =>
    rw [changeVar,addP,scaleP,powerP,linearP,ih,h,List.length_cons,evalP,pow_succ]
    ring

def nonnegative (p : List ℤ) : Bool := p.all (fun z => decide (0 ≤ z))

theorem evalNonneg (p : List ℤ) (x : ℝ) (hx : 0 ≤ x)
    (check : nonnegative p = true) : 0 ≤ evalP p x := by
  induction p with
  | nil => simp [evalP]
  | cons a p ih =>
    simp only [nonnegative,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at check
    rw [evalP]
    exact add_nonneg (by exact_mod_cast check.1) (mul_nonneg hx (ih check.2))

theorem leaf (p : List ℤ) (a b d : ℤ)
    (check : nonnegative (changeVar a b d p) = true)
    {x : ℝ} (hd : 0 < (d:ℝ)) (hl : (a:ℝ) ≤ d*x) (hu : d*x < (b:ℝ)) :
    0 ≤ evalP p x := by
  let y := (d*x-a)/(b-d*x)
  have up := sub_pos.mpr hu
  have yp : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) up.le
  have k : a + b*y = (d + d*y)*x := by
    unfold y
    field_simp
    ring
  have test := evalNonneg _ y yp check
  rw [changeP p a b d x y k] at test
  exact nonneg_of_mul_nonneg_right test (by positivity)

end SignCheck
end D4
