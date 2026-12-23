-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Dilation
public import Mathlib.Tactic.FieldSimp

/-! # The low-density Gaussian deduction from the pressure bound -/

public section
noncomputable section
namespace D4Crystallization
open Real

private theorem scale_threshold {ρ a0 t : ℝ} (ha0 : 0 < a0)
    (hρ : 0 < ρ ∧ ρ ≤ (π / a0) ^ 2 / 8) (ht : t^4 = (8*ρ)⁻¹) :
    a0 ≤ π * t^2 := by
  have hp : 0 < 8*ρ := by linarith [hρ.1]
  have h : 8*ρ ≤ π^2 / a0^2 := by rw [← div_pow]; linarith [hρ.2]
  rw [le_div_iff₀ (by positivity)] at h
  rw [← sq_le_sq₀ ha0.le (by positivity),mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by rfl,
    ht, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  exact h

private theorem scale_density {ρ t : ℝ} {X : Set E4} (ht : 0 < t)
    (hρ : 0 < ρ) (ht4 : t^4 = (8*ρ)⁻¹)
    (hd : ENNReal.ofReal ρ ≤ lowerDensity ((fun x : E4 => t • x) '' X)) :
    1/8 ≤ lowerDensity X := by
  rw [← density_dilate ht X]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (show 0 ≤ ENNReal.ofReal (t^4) from bot_le))
  rw [← ENNReal.ofReal_mul (by positivity), ht4, show (8*ρ)⁻¹ * ρ = 1/8 by field_simp,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

private theorem gaussian_scale {t : ℝ} (ht : 0 < t) (X : Set E4) :
    lowerEnergy (fun r => exp (-π * r ^ 2)) ((fun x : E4 => t • x) '' X) =
      lowerEnergy (fun r => exp (-(π * t^2) * r^2)) X := by
  rw [lowerEnergy_dilate ht]
  congr 1
  funext r
  congr 1
  ring

theorem theorem_1_3_1_gaussian_of_weakPressure_proof (η u0 K δ0 a0 : ℝ) (ha0 : 0 < a0)
    (hV : ∀ a : ℝ, a0 ≤ a → SteepClass η u0 K δ0 (fun r => Real.exp (-a * r ^ 2)) ∧
      WeakPressure fun r => Real.exp (-a * r ^ 2))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ ≤ (π / a0) ^ 2 / 8) (Λ : Set E4) (hΛ : LocallyFiniteSet Λ)
    (hdens : ENNReal.ofReal ρ ≤ lowerDensity Λ) :
    lowerEnergy (fun r => Real.exp (-π * r ^ 2))
          ((fun x : E4 => (8 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' H) =
        ENNReal.ofReal
          (Estar fun r => Real.exp (-(π * ((8 * ρ) ^ (-(1 / 4 : ℝ))) ^ 2) * r ^ 2)) ∧
      lowerEnergy (fun r => Real.exp (-π * r ^ 2))
          ((fun x : E4 => (8 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' H) ≤
        lowerEnergy (fun r => Real.exp (-π * r ^ 2)) Λ := by
  let t := (8 * ρ) ^ (-(1 / 4 : ℝ))
  have hρ' := hρ.1
  have ht : 0 < t := by unfold t; positivity
  have ht4 : t ^ 4 = (8*ρ)⁻¹ := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity),
      show (-(1/4:ℝ))*((4:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]
  let V : ℝ → ℝ := fun r => exp (-(π*t^2)*r^2)
  obtain ⟨hS,hP⟩ := hV (π * t^2) (scale_threshold ha0 hρ ht4)
  have hH : lowerEnergy V H = ENNReal.ofReal (Estar V) := by
    have h := (theorem_1_3_1_H_attains_proof η u0 K δ0 V hS hP (IsometryEquiv.refl E4)).1
    change lowerEnergy V (id '' H) = _ at h
    rwa [Set.image_id] at h
  have hscaled := (gaussian_scale ht H).trans hH
  refine ⟨hscaled, hscaled.le.trans ?_⟩
  let X := (fun x : E4 => t⁻¹ • x) '' Λ
  have hX : LocallyFiniteSet X := locallyFinite_dilate (inv_pos.mpr ht) hΛ
  have him : (fun x : E4 => t • x) '' X = Λ := by
    unfold X
    rw [Set.image_image]
    simp [smul_inv_smul₀ ht.ne']
  have hden : 1/8 ≤ lowerDensity X := scale_density ht hρ' ht4 (by rw [him]; exact hdens)
  have hlow := (theorem_1_3_1_of_weakPressure_proof η u0 K δ0 V hS hP X hX).1 hden
  have heq := gaussian_scale ht X
  rw [him] at heq
  exact hlow.trans heq.ge

end D4Crystallization

