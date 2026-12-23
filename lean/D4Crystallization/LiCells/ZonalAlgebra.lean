-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Radial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Polynomial Gram kernels on real coordinate spaces

These lemmas use ordinary coordinate derivatives to lift a finite formula
K(x,y) = ∑ wᵣ fᵣ(x) fᵣ(y), wᵣ ≥ 0, to a new one. Replace fᵣ(x) by
xᵢ fᵣ(x) - c |x|² ∂ᵢ fᵣ(x) and sum over i. Keeping all three derivative
terms explicit lets us prove the spherical addition rules algebraically.
-/

noncomputable section
namespace D4
namespace Zonal

open Finset
abbrev V (d : ℕ) := Fin d → ℝ
abbrev K (d : ℕ) := V d → V d → ℝ

variable {d : ℕ}

def xy (x y : V d) := ∑ i, x i * y i
def len (x : V d) := xy x x
def shift (x : V d) (i : Fin d) (t : ℝ) : V d :=
  fun j => x j + t * (if i = j then (1:ℝ) else 0)

@[simp] theorem shift_zero (x : V d) (i : Fin d) : shift x i 0 = x := by
  funext j
  simp [shift]

theorem shift_deriv (x : V d) (i j : Fin d) :
    HasDerivAt (fun t => shift x i t j) (if i=j then (1:ℝ) else 0) 0 := by
  simpa only [shift, one_mul] using!
    (((hasDerivAt_id' (0:ℝ)).mul_const (if i=j then (1:ℝ) else 0)).const_add (x j))

inductive Poly : (V d → ℝ) → Prop
  | scalar (c : ℝ) : Poly (fun _ => c)
  | coord (i : Fin d) : Poly (fun x => x i)
  | add {f g} : Poly f → Poly g → Poly (fun x => f x+g x)
  | mul {f g} : Poly f → Poly g → Poly (fun x => f x*g x)

namespace Poly
variable {f g : V d → ℝ}

theorem sub (p : Poly f) (q : Poly g) : Poly (fun x => f x-g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using! p.add ((scalar (-1)).mul q)

theorem sum {ι : Type*} (s : Finset ι) (a : ι → V d → ℝ) (ha : ∀ i, Poly (a i)) :
    Poly (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using! (scalar (d:=d) 0)
  | @insert i s hi h =>
    simp only [sum_insert hi]
    exact (ha i).add h

theorem sqLen : Poly (len (d:=d)) :=
  sum univ (fun i x => x i * x i) fun i => (coord i).mul (coord i)

theorem exists_pd (p : Poly f) (i : Fin d) :
    ∃ a, Poly a ∧ ∀ x, HasDerivAt (fun t => f (shift x i t)) (a x) 0 := by
  induction p with
  | scalar c => exact ⟨_, scalar 0, fun _ => hasDerivAt_const _ _⟩
  | coord j => exact ⟨_, scalar _, fun x => shift_deriv x i j⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨_, ha.add hb, fun x => (ea x).add (eb x)⟩
  | mul p q ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    refine ⟨_, (ha.mul q).add (p.mul hb), fun x => ?_⟩
    simpa only [shift_zero] using! (ea x).mul (eb x)

end Poly

/-- A two-point expression, its partial derivatives in the first and
second arguments and the mixed diagonal of the second derivative. -/
structure Jet (d : ℕ) where
  v : K d
  l : Fin d → K d
  r : Fin d → K d
  m : Fin d → K d

structure Valid (A : Jet d) : Prop where
  left : ∀ i x y, HasDerivAt (fun t => A.v (shift x i t) y) (A.l i x y) 0
  right : ∀ i x y, HasDerivAt (fun t => A.v x (shift y i t)) (A.r i x y) 0
  mixed : ∀ i x y, HasDerivAt (fun t => A.l i x (shift y i t)) (A.m i x y) 0

namespace Jet

def scalar (c : ℝ) : Jet d := ⟨fun _ _ => c,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩

def bil : Jet d := ⟨xy,fun i _ y => y i, fun i x _ => x i, fun _ _ _ => 1⟩

def lens : Jet d := ⟨fun x y => len x * len y, fun i x y => 2*x i*len y,
  fun i x y => 2*y i*len x, fun i x y => 4*x i*y i⟩

def product (A B : Jet d) : Jet d :=
  ⟨fun x y => A.v x y * B.v x y,
    fun i x y => A.l i x y * B.v x y + A.v x y * B.l i x y,
    fun i x y => A.r i x y * B.v x y + A.v x y * B.r i x y,
    fun i x y => (A.m i x y * B.v x y + A.l i x y * B.r i x y) +
      (A.r i x y * B.l i x y + A.v x y * B.m i x y)⟩

def lin (a b : ℝ) (A B : Jet d) : Jet d :=
  ⟨fun x y => a*A.v x y - b*B.v x y, fun i x y => a*A.l i x y - b*B.l i x y,
    fun i x y => a*A.r i x y - b*B.r i x y, fun i x y => a*A.m i x y - b*B.m i x y⟩

theorem scalar_valid (c : ℝ) : Valid (scalar (d:=d) c) :=
  ⟨fun _ _ _ => hasDerivAt_const _ _,fun _ _ _ => hasDerivAt_const _ _,
    fun _ _ _ => hasDerivAt_const _ _⟩

theorem xy_left (i : Fin d) (x y : V d) :
    HasDerivAt (fun t => xy (shift x i t) y) (y i) 0 := by
  simpa only [xy, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    using! (HasDerivAt.fun_sum (u:=univ) fun j _ => (shift_deriv x i j).mul_const (y j))

theorem xy_right (i : Fin d) (x y : V d) :
    HasDerivAt (fun t => xy x (shift y i t)) (x i) 0 := by
  simpa only [xy, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    using! (HasDerivAt.fun_sum (u:=univ) fun j _ => (shift_deriv y i j).const_mul (x j))

theorem len_deriv (i : Fin d) (x : V d) :
    HasDerivAt (fun t => len (shift x i t)) (2*x i) 0 := by
  simpa only [len, xy, shift_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    sum_add_distrib, sum_ite_eq, mem_univ, if_true, two_mul]
    using! (HasDerivAt.fun_sum (u:=univ) fun j _ => (shift_deriv x i j).mul (shift_deriv x i j))

theorem bil_valid : Valid (bil (d:=d)) :=
  ⟨xy_left, xy_right,fun i _ y => by simpa only [if_true] using! shift_deriv y i i⟩

theorem lens_valid : Valid (lens (d:=d)) := by
  refine ⟨fun i x y => (len_deriv i x).mul_const (len y), fun i x y => ?_, fun i x y => ?_⟩
  · change HasDerivAt _ (2*y i*len x) 0
    rw [mul_comm (2*y i)]
    exact (len_deriv i y).const_mul (len x)
  · change HasDerivAt _ (4*x i*y i) 0
    rw [show 4*x i*y i = 2*x i*(2*y i) by ring]
    exact (len_deriv i y).const_mul (2*x i)

end Jet

namespace Valid
variable {A B : Jet d}

theorem product (a : Valid A) (b : Valid B) : Valid (A.product B) := by
  constructor
  · intro i x y
    simpa only [Jet.product, shift_zero] using! (a.left i x y).mul (b.left i x y)
  · intro i x y
    simpa only [Jet.product, shift_zero] using! (a.right i x y).mul (b.right i x y)
  · intro i x y
    simpa only [Jet.product, shift_zero] using!
      ((a.mixed i x y).mul (b.right i x y)).add ((a.right i x y).mul (b.mixed i x y))

theorem lin (a b : ℝ) (ha : Valid A) (hb : Valid B) : Valid (Jet.lin a b A B) :=
  ⟨fun i x y => ((ha.left i x y).const_mul a).sub ((hb.left i x y).const_mul b),
   fun i x y => ((ha.right i x y).const_mul a).sub ((hb.right i x y).const_mul b),
   fun i x y => ((ha.mixed i x y).const_mul a).sub ((hb.mixed i x y).const_mul b)⟩

end Valid
end Zonal
end D4
