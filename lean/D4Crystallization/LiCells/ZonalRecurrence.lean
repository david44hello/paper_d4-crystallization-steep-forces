-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ZonalGram
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Homogeneous zonal kernels

H₀ = 1, H₁ = x∙y and
(d+n-2) Hₙ₊₁ = (d+2n-2) (x∙y) Hₙ - n |x|² |y|² Hₙ₋₁.
The five contracted derivative identities below identify this recurrence
with the Gram operation of ZonalGram.
-/

noncomputable section
namespace D4
namespace Zonal
open Finset
variable {d : ℕ}

def alpha (d n : ℕ) : ℝ := (d + 2*(n:ℝ)-2) / (d + (n:ℝ)-2)
def beta (d n : ℕ) : ℝ := (n:ℝ) / (d+(n:ℝ)-2)

def step (n : ℕ) (A B : Jet d) : Jet d :=
  Jet.lin (alpha d n) (beta d n) (Jet.bil.product A) (Jet.lens.product B)

def H (d : ℕ) : ℕ → Jet d
  | 0 => Jet.scalar 1
  | 1 => Jet.bil
  | n+2 => step (n+1) (H d (n+1)) (H d n)

theorem H_valid (d : ℕ) (n : ℕ) : Valid (H d n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Jet.scalar_valid 1
  | one => exact Jet.bil_valid
  | more n ha hb =>
    exact Valid.lin _ _ (Jet.bil_valid.product hb) (Jet.lens_valid.product ha)

theorem xy_comm (x y : V d) : xy x y = xy y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem combine_iff {n : ℕ} (hd : 3 ≤ d) (x y z : ℝ) :
    alpha d n * x - beta d n * y = z ↔
      (d+2*(n:ℝ)-2)*x - n*y = (d+(n:ℝ)-2)*z := by
  have e : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hn : (0:ℝ) ≤ n := by positivity
  unfold alpha beta
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff (by linarith),
    mul_comm z]

theorem H_recur (hd : 3 ≤ d) (n : ℕ) (x y : V d) :
    (d+2*(n:ℝ)-2)*(xy x y*(H d n).v x y) -
      n*(len x*len y*(H d (n-1)).v x y) = (d+(n:ℝ)-2)*(H d (n+1)).v x y := by
  cases n with
  | zero => simp [H, Jet.bil,Jet.scalar]
  | succ n => exact (combine_iff hd _ _ _).mp rfl

structure Law (n : ℕ) (A B : Jet d) : Prop where
  lr : ∀ x y, A.leftRad x y = n*A.v x y
  rr : ∀ x y, A.rightRad x y = n*A.v x y
  lc : ∀ x y, A.leftCross x y = n*len y*B.v x y
  rc : ∀ x y, A.rightCross x y = n*len x*B.v x y
  tr : ∀ x y, A.trace x y = (d+2*(n:ℝ)-2)*n*B.v x y

lemma weighted (p q z r w : V d) (f g s t v a b : ℝ) :
    (∑ i, p i * (a * (q i*f + s*r i) - b*(2*z i*v*g + t*w i))) =
    a*(xy p q*f + s*(∑ i, p i*r i)) - b*(2*xy p z*v*g+t*(∑ i,p i*w i)) := by
  unfold xy
  simp only [mul_sum,sum_mul,← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma leftFormula (p x y : V d) (n : ℕ) (A B : Jet d) :
    (∑ i, p i * (step n A B).l i x y) =
    alpha d n * (xy p y*A.v x y + xy x y*(∑ i, p i*A.l i x y)) -
    beta d n * (2*xy p x*len y*B.v x y + len x*len y*(∑ i, p i*B.l i x y)) :=
  weighted p y x (fun i => A.l i x y) (fun i => B.l i x y) _ _ _ _ _ _ _

lemma rightFormula (p x y : V d) (n : ℕ) (A B : Jet d) :
    (∑ i, p i * (step n A B).r i x y) =
    alpha d n * (xy p x*A.v x y + xy x y*(∑ i, p i*A.r i x y)) -
    beta d n * (2*xy p y*len x*B.v x y + len x*len y*(∑ i, p i*B.r i x y)) :=
  weighted p x y (fun i => A.r i x y) (fun i => B.r i x y) _ _ _ _ _ _ _

lemma traceFormula (x y : V d) (n : ℕ) (A B : Jet d) :
    (step n A B).trace x y =
    alpha d n * (d*A.v x y + A.rightRad x y + (A.leftRad x y + xy x y*A.trace x y)) -
    beta d n * (4*xy x y*B.v x y + 2*len y*B.rightCross x y +
      (2*len x*B.leftCross x y + len x*len y*B.trace x y)) := by
  have c : (d:ℝ)*A.v x y = ∑ _i : Fin d, A.v x y := by simp
  rw [c]
  unfold Jet.trace Jet.rightRad Jet.leftRad Jet.rightCross Jet.leftCross step Jet.lin
    Jet.product Jet.bil Jet.lens xy
  simp only [mul_sum,sum_mul,← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

namespace Law
theorem zero (d : ℕ) : Law 0 (H d 0) (H d 0) := by
  constructor <;> intro x y <;> simp [H, Jet.scalar, Jet.leftRad, Jet.rightRad,
    Jet.leftCross, Jet.rightCross, Jet.trace]

theorem one (d : ℕ) : Law 1 (H d 1) (H d 0) := by
  constructor <;> intro x y <;> simp [H, Jet.bil, Jet.scalar, Jet.leftRad, Jet.rightRad,
    Jet.leftCross, Jet.rightCross, Jet.trace, len, xy]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem next (hd : 3 ≤ d) {n : ℕ} {A B C : Jet d}
    (ha : Law (n+1) A B) (hb : Law n B C)
    (rel : ∀ x y, (d+2*(n:ℝ)-2)*(xy x y*B.v x y) -
      n*(len x*len y*C.v x y) = (d+(n:ℝ)-2)*A.v x y) :
    Law (n+2) (step (n+1) A B) A := by
  constructor
  · intro x y
    unfold Jet.leftRad
    rw [leftFormula]
    change alpha d (n+1) * (xy x y*A.v x y + xy x y*A.leftRad x y) -
      beta d (n+1)*(2*len x*len y*B.v x y + len x*len y*B.leftRad x y) =
      _ * (alpha d (n+1)*(xy x y*A.v x y) - beta d (n+1)*(len x*len y*B.v x y))
    rw [ha.lr, hb.lr]
    push_cast
    ring
  · intro x y
    unfold Jet.rightRad
    rw [rightFormula,xy_comm y x]
    change alpha d (n+1) * (xy x y*A.v x y + xy x y*A.rightRad x y) -
      beta d (n+1)*(2*len y*len x*B.v x y + len x*len y*B.rightRad x y) =
      _ * (alpha d (n+1)*(xy x y*A.v x y) - beta d (n+1)*(len x*len y*B.v x y))
    rw [ha.rr,hb.rr]
    push_cast
    ring
  · intro x y
    unfold Jet.leftCross
    rw [leftFormula, xy_comm y x]
    change alpha d (n+1) * (len y*A.v x y + xy x y*A.leftCross x y) -
      beta d (n+1)*(2*xy x y*len y*B.v x y + len x*len y*B.leftCross x y) = _
    rw [ha.lc,hb.lc,combine_iff hd]
    push_cast
    linear_combination ((n:ℝ)+1)*len y * rel x y
  · intro x y
    unfold Jet.rightCross
    rw [rightFormula]
    change alpha d (n+1) * (len x*A.v x y + xy x y*A.rightCross x y) -
      beta d (n+1)*(2*xy x y*len x*B.v x y + len x*len y*B.rightCross x y) = _
    rw [ha.rc,hb.rc,combine_iff hd]
    push_cast
    linear_combination ((n:ℝ)+1)*len x * rel x y
  · intro x y
    rw [traceFormula, ha.rr,ha.lr,ha.tr,hb.rc,hb.lc,hb.tr,combine_iff hd]
    push_cast
    linear_combination ((n:ℝ)+1)*((d:ℝ)+2*n+2) * rel x y

end Law

theorem H_law (hd : 3 ≤ d) (n : ℕ) : Law n (H d n) (H d (n-1)) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Law.zero d
  | one => exact Law.one d
  | more n ha hb =>
    exact Law.next hd hb ha (H_recur hd n)

theorem H_gram (hd : 3 ≤ d) (n : ℕ) : Gram (H d n).v := by
  induction n with
  | zero => exact Gram.one
  | succ n ih =>
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hn : (0:ℝ) ≤ n := by positivity
    have a : 0 < (d:ℝ)+2*n-2 := by linarith
    have b : 0 < (d:ℝ)+n-2 := by linarith
    let c : ℝ := ((d:ℝ)+2*n-2)⁻¹
    have e : (H d (n+1)).v = (H d n).raise (alpha d n) c := by
      funext x y
      obtain ⟨_,_,lc,rc,tr⟩ := H_law hd n
      unfold Jet.raise
      rw [lc,rc,tr,← (combine_iff hd _ _ _).mpr (H_recur hd n x y)]
      unfold c alpha beta
      field_simp
      ring
    rw [e]
    exact ih.raise (H_valid d n) (div_pos a b).le c

end Zonal
end D4
