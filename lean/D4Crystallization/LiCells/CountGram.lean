-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FourZonal

@[expose] public section

/-! Positive sums of three families of scalar coefficients. This version
    avoids introducing an implicit feature space or a matrix oracle. -/
noncomputable section
namespace D4
namespace Short
open Finset
variable {ι : Type*} {S : Finset ι} {t : ι → ι → ℝ}

structure Bundle where
  μ : ℝ → ℝ
  l : ℝ → ℝ
  m : ℝ → ℝ
  p : ℝ → ℝ
  r : ℝ → ℝ
  s : ℝ → ℝ

namespace Bundle

def plus (B C : Bundle) : Bundle :=
  ⟨B.μ + C.μ, B.l + C.l, B.m + C.m, B.p + C.p, B.r + C.r, B.s + C.s⟩

def term (n : ℕ) (μ l m p r s : ℝ) : Bundle :=
  let z := zonal n
  ⟨fun x => μ*z x, fun x => l*z x, fun x => m*z x,
   fun x => p*z x, fun x => r*z x, fun x => s*z x⟩

def form (B : Bundle) (x u v w a b c : ℝ) :=
  B.μ x*u*a + B.l x*(u*b+v*a) + B.m x*(u*c+w*a) +
  B.p x*v*b + B.r x*(v*c+w*b) + B.s x*w*c

def Good (B : Bundle) (S : Finset ι) (t : ι → ι → ℝ) : Prop :=
  ∀ u v w : ι → ℝ,
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, B.form (t i j) (u i) (v i) (w i) (u j) (v j) (w j)

theorem plusForm (B C : Bundle) (x u v w a b c : ℝ) :
    (B.plus C).form x u v w a b c = B.form x u v w a b c + C.form x u v w a b c := by
  simp only [form,plus,Pi.add_apply]
  ring

theorem Good.add {B C : Bundle} (a : B.Good S t) (b : C.Good S t) :
    (B.plus C).Good S t := by
  intro u v w
  simp only [plusForm,sum_add_distrib]
  exact add_nonneg (a u v w) (b u v w)

theorem good₃ (pos : Positive S t) (n : ℕ) (μ l m p r s : ℝ)
    (leading : 0 < μ) (pivot : 0 < μ*p-l^2)
    (det : 0 ≤ (μ*p-l^2)*(μ*s-m^2) - (μ*r-l*m)^2) :
    (term n μ l m p r s).Good S t := by
  intro u v w
  let A := μ*p-l^2
  let B := μ*r-l*m
  let D := A*(μ*s-m^2)-B^2
  let z (i : ι) := μ*u i+l*v i+m*w i
  let y (i : ι) := A*v i+B*w i
  have low := add_nonneg (add_nonneg (mul_nonneg pivot.le (pos n z)) (pos n y))
    (mul_nonneg det (pos n w))
  apply nonneg_of_mul_nonneg_right _ (mul_pos leading pivot)
  refine le_trans low (le_of_eq ?_)
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [form,term,z,y,A,B]
  ring

theorem good₂ (pos : Positive S t) (n : ℕ) (p r s : ℝ)
    (pivot : 0 < p) (det : 0 ≤ p*s - r^2) :
    (term n 0 0 0 p r s).Good S t := by
  intro u v w
  let y (i : ι) := p*v i+r*w i
  have low := add_nonneg (pos n y) (mul_nonneg det (pos n w))
  apply nonneg_of_mul_nonneg_right _ pivot
  refine le_trans low (le_of_eq ?_)
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [form,term,y]
  ring

theorem Good.subset {B : Bundle} (a : B.Good S t) {T : Finset ι} (sub : T ⊆ S) :
    B.Good T t := by
  classical
  intro u v w
  let ext (g : ι → ℝ) (i : ι) := if i ∈ T then g i else 0
  have h := a (ext u) (ext v) (ext w)
  refine le_trans h (le_of_eq ?_)
  rw [← sum_subset sub (f:=fun i => ∑ j ∈ S, B.form (t i j)
      (ext u i) (ext v i) (ext w i) (ext u j) (ext v j) (ext w j))
    (by intro i _ hi; simp [ext,hi,form])]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_subset sub (f:=fun j => B.form (t i j)
      (ext u i) (ext v i) (ext w i) (ext u j) (ext v j) (ext w j))
    (by intro j _ hj; simp [ext,hj,form])]
  exact sum_congr rfl fun j hj => by simp only [ext,if_pos hi,if_pos hj]

def link (B : Bundle) (t x y : ℝ) : ℝ :=
  B.p t + (x+y)*B.r t + x*y*B.s t

theorem diag {B : Bundle} {x b : ℝ}
    (corner₀ : B.p 1 ≤ b) (corner₂ : B.p 1 + 2*B.r 1 + B.s 1 ≤ b)
    (curv : 0 ≤ B.s 1) (xp : 0 ≤ x) (xu : x ≤ 1) :
    B.link 1 x x ≤ b := by
  have xx := sub_nonneg.mpr xu
  have s₀ := mul_le_mul_of_nonneg_left corner₀ xx
  have s₂ := mul_le_mul_of_nonneg_left corner₂ xp
  have t := mul_nonneg (mul_nonneg xp xx) curv
  unfold link
  linarith only [s₀,s₂,t]


end Bundle
end Short
end D4
