-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.GramScore
public import D4Crystallization.LiCells.PyramidFrame

@[expose] public section

/-!
# Apex cones are orthants for the inverse ray Gram

A finite set of homogeneous halfspaces has a volume fraction determined
by its normal Gram. No sign assumptions on the off-diagonals are needed.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/
noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Deformation SphereGram Real
open scoped Classical RealInnerProductSpace
variable {I : Type*} [Fintype I]

def orthant (v : I → E) (J : Finset I) : Set E :=
  {x | ∀ i ∈ J, 0 < ⟪v i,x⟫}

def phi (R : Matrix I I ℝ) : ℝ :=
  if h : ∃ v : I → E, Matrix.gram ℝ v = R then
    fraction (orthant h.choose Finset.univ)
  else 0

omit [Fintype I] in
theorem orthant_preimage (v : I → E) (f : E ≃ₗᵢ[ℝ] E) (J : Finset I) :
    f ⁻¹' orthant (f ∘ v) J = orthant v J := by
  ext x
  simp only [orthant,Set.mem_preimage,Set.mem_ofPred_eq,Function.comp_apply,f.inner_map_map]

theorem gram_identification {v w : I → E} (h : Matrix.gram ℝ v = Matrix.gram ℝ w) :
    ∃ f : E ≃ₗᵢ[ℝ] E, f ∘ v = w := by
  have inn (i j : I) : ⟪v i,v j⟫ = ⟪w i,w j⟫ := by
    simpa only [Matrix.gram_apply] using congrArg (fun M => M i j) h
  have size (i : I) : ‖v i‖^2 = ‖w i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inn]
  have dst (i j : Option I) : dist (adjoin v 0 i) (adjoin v 0 j) =
      dist (adjoin w 0 i) (adjoin w 0 j) := by
    suffices e : dist (adjoin v 0 i) (adjoin v 0 j)^2 =
        dist (adjoin w 0 i) (adjoin w 0 j)^2 by
      simpa only [sqrt_sq dist_nonneg] using congrArg sqrt e
    cases i <;> cases j <;> simp [adjoin,dist_eq_norm,norm_sub_sq_real,inn,size]
  obtain ⟨f,hf⟩ := extend_sites _ _ dst Finset.univ
  have e : f 0 = 0 := hf none (Finset.mem_univ _)
  refine ⟨f.linearIsometryEquiv, funext fun i => ?_⟩
  have a : f (v i) = w i := hf (some i) (Finset.mem_univ _)
  simpa only [Function.comp_apply,vsub_eq_sub,e,a,sub_zero] using f.map_vsub (v i) 0

theorem phi_gram {v : I → E} {R : Matrix I I ℝ} (h : Matrix.gram ℝ v = R) :
    phi R = fraction (orthant v Finset.univ) := by
  have hv : ∃ w : I → E, Matrix.gram ℝ w = R := ⟨_,h⟩
  obtain ⟨f,hf⟩ := gram_identification (h.trans hv.choose_spec.symm)
  rw [phi,dif_pos hv,← hf,← fraction_preimage f,orthant_preimage]

def normalizeGram (R : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => R i j / √(R i i * R j j)

theorem phi_normalize {v : I → E} {R : Matrix I I ℝ} (h : Matrix.gram ℝ v = R)
    (hv : ∀ i, v i ≠ 0) : phi (normalizeGram R) = phi R := by
  let w (i : I) := ‖v i‖⁻¹ • v i
  have g : Matrix.gram ℝ w = normalizeGram R := by
    ext i j
    rw [← h,normalizeGram,Matrix.of_apply]
    simp only [w,Matrix.gram_apply,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,← mul_pow,
      sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)),div_eq_mul_inv,mul_inv]
    ring
  have e : orthant w Finset.univ = orthant v Finset.univ := by
    ext x
    simp only [orthant,Set.mem_ofPred_eq,w,real_inner_smul_left,
      mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (hv _)))]
  rw [phi_gram h,phi_gram g,e]

theorem apex_orthant (B : AffineBasis (Option I) ℝ E) :
    angleAt (openSimplex B) (B none) = phi (rayGram (squareData B))⁻¹ := by
  let v (i : I) := inward B (some i)
  have h : Matrix.gram ℝ v = (rayGram (squareData B))⁻¹ := by
    rw [inverse_eq]
    ext i j
    rw [Matrix.gram_apply]
    rfl
  let _ : DecidableEq (Option I) := fun a b => Classical.propDecidable (a = b)
  have e : region B (Finset.univ.erase none) = orthant v Finset.univ := by
    ext x
    constructor
    · intro hp i _
      rw [show v i = _ from rfl,inward_eq]
      exact hp (some i) (by simp)
    · rintro hp (_|i) hi
      · exact False.elim (Finset.notMem_erase _ _ hi)
      · rw [← inward_eq]
        exact hp i (Finset.mem_univ _)
  rw [vertex,phi_gram h]
  exact congrArg fraction e

theorem apex_normalized [Nonempty I] (B : AffineBasis (Option I) ℝ E) :
    angleAt (openSimplex B) (B none) = phi (normalizeGram (rayGram (squareData B))⁻¹) := by
  rw [apex_orthant, inverse_eq]
  exact (phi_normalize (v := fun i => inward B (some i)) (R := dualSub B)
    (by ext i j; rw [Matrix.gram_apply];rfl) (fun i => inward_ne B (some i))).symm

end D4.Cell.Gram
