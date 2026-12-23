-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import D4Crystallization.LiCells.CellLabel

@[expose] public section

/-! A positive definite matrix of the form 2 - D/2, with zero diagonal
in D, gives an equidistant realization of D with radius strictly below
√2 in R4. The auxiliary vectors on the cutoff sphere form a linear
basis. Their common height is strictly positive.
Paper: simplex facts used for the score `eq:score` and the splits of `signs:split`.
-/
noncomputable section
namespace D4.Cell.SphereGram
open Matrix Module
open scoped MatrixOrder RealInnerProductSpace Classical

variable {I : Type*} [Fintype I]

abbrev Space (I : Type*) [Fintype I] := EuclideanSpace ℝ I

theorem realization {A : Matrix I I ℝ} (h : A.PosDef) :
    ∃ v : I → Space I, A = gram ℝ v ∧ LinearIndependent ℝ v := by
  obtain ⟨L,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  let v : I → Space I := fun i => WithLp.toLp 2 (fun j => L j i)
  have hv : A = gram ℝ v := by
    rw [e,star_eq_conjTranspose]
    ext i j
    rw [mul_apply,gram_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    change star (L k i) * L k j = L k j * star (L k i)
    exact mul_comm _ _
  exact ⟨v,hv,linearIndependent_of_posDef_gram (hv ▸ h)⟩

theorem dual_normal [Nonempty I] (v : I → Space I) (hv : LinearIndependent ℝ v) :
    ∃ u : Space I, u ≠ 0 ∧ ∀ i, ⟪u,v i⟫ = 1 := by
  let B := basisOfLinearIndependentOfCardEqFinrank hv (by simp [Space])
  let u := (InnerProductSpace.toDual ℝ (Space I)).symm B.sumCoords.toContinuousLinearMap
  have he (i : I) : ⟪u,v i⟫ = 1 := by
    unfold u
    rw [InnerProductSpace.toDual_symm_apply]
    have eq : B i = v i := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
    exact eq ▸ B.sumCoords_self_apply i
  refine ⟨u,?_,he⟩
  intro hu
  obtain ⟨i⟩ := ‹Nonempty I›
  have a := he i
  simp [hu] at a

theorem embed (m : Fintype.card I = 4 ∨ Fintype.card I = 5)
    {u : Space I} (hu : u ≠ 0) :
    ∃ f : (ℝ ∙ u)ᗮ → E, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x y, dist (f x) (f y) = dist x y := by
  rcases m with m|m
  · let B := (stdOrthonormalBasis ℝ (Space I)).reindex
      (finCongr (show finrank ℝ (Space I) = 4 by simp [Space,m]))
    let f := B.repr.toLinearIsometry.comp (ℝ ∙ u)ᗮ.subtypeₗᵢ
    exact ⟨f,f.norm_map,f.dist_map⟩
  · have : Fact (finrank ℝ (Space I) = 4 + 1) := ⟨by simp [Space,m]⟩
    let f := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4 hu).repr
    exact ⟨f,f.norm_map,f.dist_map⟩

theorem lower (m : Fintype.card I = 4 ∨ Fintype.card I = 5)
    (v : I → Space I) (hv : LinearIndependent ℝ v) (size : ∀ i, ‖v i‖^2 = 2) :
    ∃ (w : I → E) (r : ℝ), r < Real.sqrt 2 ∧ (∀ i, ‖w i‖ = r) ∧
      ∀ i j, dist (w i) (w j) = dist (v i) (v j) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u,hu,ht⟩ := dual_normal v hv
  let a := (‖u‖^2)⁻¹
  have pos : 0 < ‖u‖^2 := pow_pos (norm_pos_iff.mpr hu) _
  have mul : a * ‖u‖^2 = 1 := inv_mul_cancel₀ pos.ne'
  have ha : 0 < a := inv_pos.mpr pos
  have mem (i : I) : v i - a • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,ht,
      real_inner_smul_right,real_inner_self_eq_norm_sq,mul,sub_self]
  let p (i : I) : (ℝ ∙ u)ᗮ := ⟨_,mem i⟩
  obtain ⟨f,hn,hd⟩ := embed m hu
  have norm (i : I) : ‖v i - a • u‖ ^ 2 = 2 - a := by
    rw [norm_sub_sq_real,size,real_inner_smul_right,real_inner_comm u,ht,
      norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
    nlinarith [congrArg (a * ·) mul]
  refine ⟨fun i => f (p i),Real.sqrt (2-a),?_,?_,?_⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact Real.sqrt_lt_sqrt ((sq_nonneg _).trans_eq (norm i)) (by linarith)
  · intro i
    rw [hn,← Submodule.norm_coe,← norm i,Real.sqrt_sq (norm_nonneg _)]
  · intro i j
    rw [hd]
    change dist (v i - a • u) (v j - a • u) = _
    exact dist_sub_right _ _ _

def cap (D : I → I → ℝ) : Matrix I I ℝ := Matrix.of fun i j => 2 - D i j / 2

theorem realize (m : Fintype.card I = 4 ∨ Fintype.card I = 5)
    {D : I → I → ℝ} (diag : ∀ i, D i i = 0) (h : (cap D).PosDef) :
    ∃ (w : I → E) (r : ℝ), r < Real.sqrt 2 ∧ (∀ i, ‖w i‖ = r) ∧
      ∀ i j, dist (w i) (w j) ^ 2 = D i j := by
  obtain ⟨v,eq,hv⟩ := realization h
  have a (i j : I) : ⟪v i,v j⟫ = 2 - D i j / 2 := congrArg (fun M => M i j) eq.symm
  have norm (i : I) : ‖v i‖^2 = 2 := by
    rw [← real_inner_self_eq_norm_sq,a,diag,zero_div,sub_zero]
  obtain ⟨w,r,hr,hw,hd⟩ := lower m v hv norm
  refine ⟨w,r,hr,hw,fun i j => ?_⟩
  rw [hd,dist_eq_norm,norm_sub_sq_real,norm,norm,a]
  ring

end D4.Cell.SphereGram
