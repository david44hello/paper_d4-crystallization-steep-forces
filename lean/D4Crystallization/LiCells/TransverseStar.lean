-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ZonalSphere
public import D4Crystallization.LiCells.CountInterval
public import D4Crystallization.LiCells.CountExpansion

@[expose] public section

/-!
# Genuine projected neighbours

For a unit pivot take the unit orthogonal projections to its complement.
An orthonormal basis identifies this complement with ℝ³ and preserves all
inner products. Its existence and the addition formula are proved internally.
-/

noncomputable section
namespace D4
namespace Physical

open Finset
open scoped RealInnerProductSpace Classical

def residual (e x : E) : E := x - ⟪e,x⟫ • e

theorem residual_perp {e : E} (he : ‖e‖ = 1) (x : E) :
    ⟪e,residual e x⟫ = 0 := by
  rw [residual,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      he,one_pow,mul_one,sub_self]

theorem residual_inner {e : E} (he : ‖e‖ = 1) (x y : E) :
    ⟪residual e x,residual e y⟫ = ⟪x,y⟫ - ⟪e,x⟫ * ⟪e,y⟫ := by
  calc
    _ = ⟪x,residual e y⟫ := by
      change ⟪x - ⟪e,x⟫ • e, residual e y⟫ = _
      rw [inner_sub_left,real_inner_smul_left,residual_perp he,mul_zero,sub_zero]
    _ = _ := by
      rw [residual,inner_sub_right,real_inner_smul_right,real_inner_comm e x,mul_comm]

theorem residual_length {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    ‖residual e x‖^2 = 1 - ⟪e,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq, residual_inner he, real_inner_self_eq_norm_sq, hx,
      one_pow, pow_two]

theorem residual_positive {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1)
    (h : 1/2 < ⟪e,x⟫) (k : ⟪e,x⟫ ≤ maxCap) :
    0 < ‖residual e x‖ := by
  have s := residual_length he hx
  unfold maxCap at k
  nlinarith [norm_nonneg (residual e x)]

theorem projection {e : E} (he : ‖e‖ = 1) :
    ∃ v : E → Zonal.Euc 3, ∀ x y,
      ⟪v x,v y⟫ = ⟪x,y⟫ - ⟪e,x⟫*⟪e,y⟫ := by
  let _ : Fact (Module.finrank ℝ E = 3+1) := ⟨finrank_euclideanSpace_fin⟩
  have nz : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) 3 nz
  let w : E → (Submodule.span ℝ ({e} : Set E))ᗮ := fun x =>
    ⟨residual e x,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (residual_perp he x)⟩
  refine ⟨fun x => b.repr (w x), fun x y => ?_⟩
  rw [LinearIsometryEquiv.inner_map_map,Submodule.coe_inner]
  exact residual_inner he x y

/-- The projected unit vectors witness all clauses of Transverse. -/
theorem transverse {ι : Type*} [DecidableEq ι] (P : Finset ι) (u : ι → E)
    (unit : ∀ j ∈ P, ‖u j‖ = 1)
    (cap : between P (fun j k => ⟪u j, u k⟫) maxCap) :
    Transverse P (fun j k => ⟪u j,u k⟫) := by
  intro i hi
  let N := near P (fun j k => ⟪u j,u k⟫) i
  let e := u i
  have he : ‖e‖ = 1 := unit i hi
  have hiN (j) (hj : j ∈ N) := (mem_filter.mp hj).1
  obtain ⟨v,formula⟩ := projection he
  let h (j : ι) := ‖residual e (u j)‖
  have pos (j) (hj : j ∈ N) : 0 < h j := by
    obtain ⟨m,d,z⟩ := mem_filter.mp hj
    exact residual_positive he (unit j m) z (cap i hi j m d)
  have sq (j) (hj : j ∈ N) : (h j)^2 = 1-⟪e,u j⟫^2 :=
    residual_length he (unit j (hiN j hj))
  let w (j : ι) := (h j)⁻¹ • v (u j)
  have innerW (j k) (hj : j ∈ N) (hk : k ∈ N) :
      h j * h k * ⟪w j,w k⟫ = ⟪u j,u k⟫ - ⟪e,u j⟫ * ⟪e,u k⟫ := by
    have p := pos j hj
    have q := pos k hk
    unfold w
    rw [real_inner_smul_left,real_inner_smul_right,formula]
    field_simp
  have diag (j) (hj : j ∈ N) : ⟪w j,w j⟫ = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (pos j hj).ne')
    conv_lhs => rw [pow_two, innerW j j hj hj]
    rw [real_inner_self_eq_norm_sq, unit j (hiN j hj), one_pow, mul_one, sq j hj, pow_two]
  have one (j) (hj : j ∈ N) : ‖w j‖ = 1 := by
    have z := diag j hj
    rw [real_inner_self_eq_norm_sq] at z
    nlinarith [norm_nonneg (w j)]
  refine ⟨fun j k => ⟪w j,w k⟫,diag,?_,Zonal.transverse_harm N w one⟩
  intro j hj k hk _
  exact ⟨neg_one_le_real_inner_of_norm_eq_one (one j hj) (one k hk),
    h j * h k, mul_pos (pos j hj) (pos k hk),
    by rw [mul_pow, sq j hj,sq k hk], innerW j k hj hk⟩

variable {s : Finset E} {o : E}

theorem support_projected (s : Finset E) (o : E) :
    ∀ P ⊆ support s o, between P (cosine o) maxCap → Transverse P (cosine o) :=
  fun P h => transverse P (direction o) fun _ hx => all_unit s o _ (h hx)

theorem support_positive (s : Finset E) (o : E) :
    Short.Positive (support s o) (cosine o) :=
  zonal_pos _ _ (all_unit s o)

theorem support_diag (s : Finset E) (o : E) :
    ∀ x ∈ support s o, cosine o x x = 1 := by
  intro x hx
  rw [cosine,real_inner_self_eq_norm_sq,all_unit s o x hx,one_pow]

theorem support_lower (s : Finset E) (o : E) :
    ∀ x ∈ support s o, ∀ y ∈ support s o, -1 ≤ cosine o x y :=
  fun x hx y hy => neg_one_le_real_inner_of_norm_eq_one (all_unit s o x hx) (all_unit s o y hy)

end Physical
end D4
