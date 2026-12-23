-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.LatticeSum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.FieldSimp

/-! # The exact Epstein zeta normalization at packing scale -/

public section
noncomputable section
namespace D4Crystallization

open Real

private theorem matrix_isometry {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (x : E4) :
    ‖Matrix.toEuclideanLin Q x‖ = ‖x‖ := by
  have hstar : Q.conjTranspose * Q = 1 := hQ.1
  have hcomp : (Matrix.toEuclideanLin Q).adjoint ∘ₗ Matrix.toEuclideanLin Q = LinearMap.id := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (Matrix.toLpLin_mul 2 2 2 Q.conjTranspose Q).symm.trans
      (by rw [hstar, Matrix.toLpLin_one])
  have hsq : ‖Matrix.toEuclideanLin Q x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← LinearMap.comp_apply, hcomp, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem normalize_rpow (s : ℝ) :
    (8:ℝ)^(s / 4) * 2^(-s/2) = 2^(s/4) := by
  rw [show (8:ℝ) = (2:ℝ)^(3:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  norm_num
  ring

theorem zeta_scale_of_image
    (hQ : Q0 ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (fun x : E4 => Matrix.toEuclideanLin Q0 ((√2 : ℝ) • x)) '' D4 = H) (s : ℝ) (hs : 4 < s) :
    Summable (fun v : {v : E4 // v ∈ D4 ∧ v ≠ 0} => ‖(v : E4)‖ ^ (-s)) ∧
      Estar (fun r => r ^ (-s)) = 2 ^ (-s / 2) * zetaD4 s ∧
        (8 : ℝ) ^ (s / 4) * Estar (fun r => r ^ (-s)) = 2 ^ (s / 4) * zetaD4 s := by
  let f : E4 → E4 := fun x => Matrix.toEuclideanLin Q0 ((√2 : ℝ) • x)
  have hnorm (x : E4) : ‖f x‖ = √2 * ‖x‖ := by
    unfold f
    rw [matrix_isometry hQ.1, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _)]
  have hinj : Function.Injective f := by
    intro x y h
    have h0 : f (x-y) = 0 := by
      unfold f at h ⊢
      rw [smul_sub, map_sub, h, sub_self]
    have hx := hnorm (x-y)
    rw [h0, norm_zero] at hx
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (mul_eq_zero.mp hx.symm |>.resolve_left (by positivity)))
  have f0 : f 0 = 0 := by simp [f]
  let S : Set E4 := {v | v ∈ D4 ∧ v ≠ 0}
  have him : f '' D4 = H := hQ.2
  have hb : Set.BijOn f S Hnz := by
    refine ⟨?_, hinj.injOn, ?_⟩
    · exact fun x hx => ⟨him ▸ Set.mem_image_of_mem f hx.1, fun he => hx.2 (hinj (he.trans f0.symm))⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (show y ∈ f '' D4 by rw [him]; exact hy.1)
      exact ⟨x, ⟨hx, fun he => hy.2 (he ▸ f0)⟩, rfl⟩
  let e : S ≃ Hnz := hb.equiv f
  let c := (2 : ℝ)^(-s/2)
  have he (x : S) : ‖(e x : E4)‖^(-s) = c * ‖(x : E4)‖^(-s) := by
    change ‖f x‖^(-s) = _
    rw [hnorm, Real.mul_rpow (sqrt_nonneg _) (norm_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), show 1/2*(-s) = -s/2 by ring]
  have hsum : Summable (fun v : Hnz => ‖(v : E4)‖^(-s)) :=
    summable_H_subset (S := Hnz) (fun _ hv => hv.1) hs
  have hscaled : Summable (fun x : S => c * ‖(x : E4)‖^(-s)) :=
    (e.summable_iff.mpr hsum).congr he
  have hE : Estar (fun r => r ^ (-s)) = c * zetaD4 s := by
    unfold Estar
    rw [← e.tsum_eq]
    simp_rw [he]
    rw [tsum_mul_left]
    rfl
  refine ⟨?_, hE, ?_⟩
  · have hc : c ≠ 0 := by unfold c; positivity
    exact (hscaled.mul_left c⁻¹).congr (fun x => inv_mul_cancel_left₀ hc _)
  · rw [hE, ← mul_assoc, normalize_rpow]

end D4Crystallization

