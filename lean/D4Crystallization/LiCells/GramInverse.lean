-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Dihedral
public import D4Crystallization.LiCells.DistanceShape
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import D4Crystallization.LiCells.PyramidFrame

@[expose] public section

/-!
# Barycentric dual vectors from squared edge lengths

Use none as the marked vertex. The Gram matrix of the four remaining
rays comes directly from the squared distances. Border its inverse with
row and column sums to obtain the five inward derivatives' Gram matrix.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/
noncomputable section
namespace D4.Cell.Gram
open SphereGram Deformation
open scoped Classical RealInnerProductSpace

variable {I : Type*} [Fintype I] (B : AffineBasis (Option I) ℝ E)

def rayGram (D : Option I → Option I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => (D none (some i) + D none (some j) - D (some i) (some j)) / 2

def border (A : Matrix I I ℝ) : Option I → Option I → ℝ
  | some i, some j => A i j
  | none, some j => -(∑ i, A i j)
  | some i, none => -(∑ j, A i j)
  | none, none => ∑ i, ∑ j, A i j

def dualSub : Matrix I I ℝ := Matrix.of fun i j => dual B (some i) (some j)

theorem expansion (v : E) : ∑ i, coefficient B i v • B i = v := by
  simp_rw [coeff_eq,sub_smul,Finset.sum_sub_distrib,
    AffineBasis.linear_combination_coord_eq_self,sub_zero]

theorem rays (v : E) :
    ∑ i : I, ⟪v,inward B (some i)⟫ • (B (some i) - B none) = v := by
  have s := sum_zero B v
  have h := expansion B v
  rw [Fintype.sum_option] at s h
  have e : (∑ i : I, coefficient B (some i) v) = -coefficient B none v := by linarith
  simp only [real_inner_comm (inward B (some _)) v,inward_eq,smul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_smul,e,neg_smul,sub_neg_eq_add]
  rw [add_comm]
  exact h

omit [Fintype I] in
theorem gram_entry (i j : I) :
    rayGram (squareData B) i j = ⟪B (some i) - B none,B (some j) - B none⟫ := by
  simp only [rayGram, Matrix.of_apply, squareData]
  linarith only [dist_inner (B none) (B (some i)) (B (some j))]

theorem inverse_identity : dualSub B * rayGram (squareData B) = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have s := congrArg (fun v : E => ⟪v,B (some j) - B none⟫) (rays B (inward B (some i)))
  simp only [sum_inner,real_inner_smul_left,inward_diff, Option.some.injEq,
    reduceCtorEq, if_false,sub_zero] at s
  simp only [dualSub,Matrix.of_apply,dual,gram_entry]
  exact s

theorem inverse_eq : (rayGram (squareData B))⁻¹ = dualSub B :=
  Matrix.inv_eq_left_inv (inverse_identity B)

theorem at_none (i : Option I) : dual B none i = -(∑ j : I, dual B (some j) i) := by
  have h := sum_zero B (inward B i)
  rw [Fintype.sum_option] at h
  simp only [dual,inward_eq]
  exact eq_neg_of_add_eq_zero_left h

theorem dual_eq : dual B = border (rayGram (squareData B))⁻¹ := by
  rw [inverse_eq]
  funext i j
  cases i <;> cases j
  · rw [at_none]
    simp only [dual_symm B (some _) none,at_none B (some _),Finset.sum_neg_distrib,neg_neg]
    rw [Finset.sum_comm]
    rfl
  · rw [at_none]; rfl
  · rw [dual_symm B _ none,at_none]
    simp only [border,dualSub,Matrix.of_apply,dual_symm B]
  · rfl

theorem pyramid_matrix {v : I → E} {z : E} (hz : z ∈ normal (points v)) :
    rayGram (squareData (adjoin v z)) = SphereGram.cap (squareData v) := by
  ext i j
  simp only [rayGram, Matrix.of_apply, squareData, SphereGram.cap, adjoin,
    hz _ (mem_points.mpr ⟨i,rfl⟩), hz _ (mem_points.mpr ⟨j,rfl⟩),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end D4.Cell.Gram
