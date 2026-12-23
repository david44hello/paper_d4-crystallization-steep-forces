-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.GramAngles
public import D4Crystallization.LiCells.WedgeAngle
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# The normalized dual Gram matrix and dihedral angles

The dual vectors are inward derivatives of the barycentric coordinates.
For distinct i,j the halfspace pair has opening equal to the arccosine
of the negative normalized inner product of these vectors.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/
noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Set Real Deformation
open scoped Classical RealInnerProductSpace

variable {I : Type*} (B : AffineBasis I ℝ E)

def inward (i : I) : E := (InnerProductSpace.toDual ℝ E).symm (coefficient B i)

def dual (i j : I) : ℝ := ⟪inward B i,inward B j⟫

def angleOf (g : I → I → ℝ) (i j : I) : ℝ :=
  arccos (-(g i j) / √(g i i * g j j))

def twoAngle (g : I → I → ℝ) (K : Finset I) : ℝ :=
  (∑ i ∈ K, ∑ j ∈ K.erase i, angleOf g i j) / 2

def theta (g : I → I → ℝ) (J : Finset I) : ℝ :=
  ∑ K ∈ J.powersetCard 2, twoAngle g K

theorem inward_eq (i : I) (v : E) :
    ⟪inward B i,v⟫ = coefficient B i v :=
  InnerProductSpace.toDual_symm_apply

theorem inward_diff (i j k : I) :
    ⟪inward B i,B j - B k⟫ = (if i=j then (1:ℝ) else 0) - (if i=k then (1:ℝ) else 0) := by
  rw [inward_eq,map_sub,coeff_eq,coeff_eq,B.coord_apply,B.coord_apply]
  ring

theorem inward_ne [Nontrivial I] (i : I) : inward B i ≠ 0 := by
  obtain ⟨j,ne⟩ := exists_ne i
  intro h
  have e := inward_diff B i i j
  simp [h,ne.symm] at e

theorem dual_symm (i j : I) : dual B i j = dual B j i := real_inner_comm _ _

theorem angle_symm (i j : I) : angleOf (dual B) i j = angleOf (dual B) j i := by
  rw [angleOf,angleOf,dual_symm B i j,mul_comm]

theorem twoAngle_pair {i j : I} (ne : i ≠ j) :
    twoAngle (dual B) {i,j} = angleOf (dual B) i j := by
  simp [twoAngle,ne,ne.symm,angle_symm B j i]

theorem pair_fraction [Nontrivial I] (i j : I) :
    fraction (region B {i,j}) = angleOf (dual B) i j / (2*π) := by
  let u := inward B i
  let v := inward B j
  let a := ‖u‖⁻¹ • u
  let b := ‖v‖⁻¹ • v
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (inward_ne B i)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (inward_ne B j)
  have ha : ‖a‖ = 1 := by
    rw [show a = _ from rfl,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hu,inv_mul_cancel₀ hu.ne']
  have hb : ‖-b‖ = 1 := by
    rw [norm_neg,show b = _ from rfl,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hv,
      inv_mul_cancel₀ hv.ne']
  have e : region B {i,j} = wedge a (-b) := by
    ext x
    change (∀ k ∈ ({i,j} : Finset I), 0 < coefficient B k x) ↔ (0 < ⟪a,x⟫ ∧ ⟪-b,x⟫ < 0)
    rw [inner_neg_left,neg_lt_zero,show a = _ from rfl,show b = _ from rfl,
      real_inner_smul_left, real_inner_smul_left,
      mul_pos_iff_of_pos_left (inv_pos.mpr hu),mul_pos_iff_of_pos_left (inv_pos.mpr hv)]
    simp [u,v,inward_eq]
  have p : ⟪a,-b⟫ = -dual B i j / √(dual B i i * dual B j j) := by
    change ⟪‖u‖⁻¹ • u,-(‖v‖⁻¹ • v)⟫ = -⟪u,v⟫ / √(⟪u,u⟫ * ⟪v,v⟫)
    rw [inner_neg_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← mul_pow,
      sqrt_sq (mul_nonneg hu.le hv.le),div_eq_mul_inv,mul_inv]
    ring
  rw [e,← show turn a (-b) = fraction (wedge a (-b)) from rfl,turn_angle ha hb,p]
  rfl

theorem total_pair [Nontrivial I] (J : Finset I) :
    total B J 2 = theta (dual B) J / (2*π) := by
  rw [total,theta,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro K hK
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hK).2
  rw [twoAngle_pair B ne,pair_fraction]

theorem gram_vertex [Fintype I] (n : Fintype.card I = 5) :
    (∑ i, angleAt (openSimplex B) (B i)) = theta (dual B) Finset.univ / (4*π) - 1 := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [vertex_sum B n,total_pair]
  ring

theorem gram_edge [Fintype I] (n : Fintype.card I = 5) {i j : I} (ne : i ≠ j) :
    angleAt (openSimplex B) (midpoint ℝ (B i) (B j)) =
      (theta (dual B) ((Finset.univ.erase i).erase j) - π) / (4*π) := by
  have : Nontrivial I := ⟨⟨i,j,ne⟩⟩
  rw [edge_sum B n ne,total_pair]
  field_simp
  ring

end D4.Cell.Gram
