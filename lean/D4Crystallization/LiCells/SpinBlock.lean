-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinReflection

@[expose] public section

/-!
# Finite sums of weighted pair blocks

The observation set may include both singletons and unordered pairs.
To represent a repeated singleton e use `cols e e`. Independent row
weights encode within-pair powers, amplitudes, and zero rows. Neither
the weights nor the inner products need be nonnegative.
-/

noncomputable section
namespace D4.Spin
open Finset Physical Zonal
open scoped RealInnerProductSpace

variable {s m : ℕ} {ι α β : Type*}

theorem mirror_cols (x y : E) : mirror (cols x y) = cols (reflect e₄ x) (reflect e₄ y) := by
  simp only [mirror,onFrame,cols,reflect_add,reflect_sub]

theorem pair_swap_left {i j : Fin (s+1)} (even : Even (m+i.val)) (x y : E) (W : Frame) :
    pairScore m i j (cols y x) W = pairScore m i j (cols x y) W := by
  simp only [pairScore,rawScore,mirror_cols,feature_swap even x y,
    feature_swap even (reflect e₄ x) (reflect e₄ y)]

theorem pair_swap_right {i j : Fin (s+1)} (even : Even (m+j.val)) (V : Frame) (x y : E) :
    pairScore m i j V (cols y x) = pairScore m i j V (cols x y) := by
  rw [pair_symm,pair_swap_left even,pair_symm]

def block (m : ℕ) (J : Finset α) (M : α → α → ℝ) (k : ι → α → Fin (s+1))
    (V : ι → Frame) (w : ι → α → ℝ) (x y : ι) : ℝ :=
  ∑ i ∈ J, ∑ j ∈ J, M i j * (w x i * w y j * pairScore m (k x i) (k y j) (V x) (V y))

theorem block_pos (m : ℕ) {J : Finset α} {M : α → α → ℝ}
    (h : PSD J M) (k : ι → α → Fin (s+1)) (V : ι → Frame) (w : ι → α → ℝ)
    (S : Finset ι) : PSD S (block m J M k V w) := by
  let f (X : ι → Frame) (x : ι) (i : α) : Coef s (2*m+s) :=
    fun r => (w x i : ℂ)*feature m (k x i) (X x) r
  intro a
  refine (positive_average h S (f V) (f (mirror ∘ V)) a).trans (le_of_eq ?_)
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  congr 1
  unfold block
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [f,Function.comp_apply,pairScore,rawScore,score_scale]
  ring

structure Block (ι α : Type*) where
  m : ℕ
  s : ℕ
  J : Finset α
  M : α → α → ℝ
  k : ι → α → Fin (s+1)
  w : ι → α → ℝ

end D4.Spin
