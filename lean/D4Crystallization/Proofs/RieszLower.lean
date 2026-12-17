-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.CubeVolume
public import D4Crystallization.Proofs.Riesz
public import D4Crystallization.Proofs.Steep

/-! # Lower bound on the cube from the weak pressure inequality -/

public section
noncomputable section
namespace D4Crystallization
open Real Finset
open scoped Classical

private theorem pressure_nonnegative {s : ℝ} (hs : 4 < s) :
    0 ≤ Ppress (fun r => r ^ (-s)) := by
  apply mul_nonneg_of_nonpos_of_nonpos (by norm_num : -(1/32:ℝ) ≤ 0)
  apply tsum_nonpos
  intro v
  have hr : 0 < ‖(v:E4)‖ := norm_pos_iff.mpr v.property.2
  rw [(D4Steep.riesz_deriv s _ hr).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos hr.le
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

private theorem cube_pair_lower (s : ℝ) (hs : 4 < s)
    (hP : WeakPressure fun r => r ^ (-s)) (N : ℕ) (hN : 2 ≤ N)
    (ω : Finset E4) (hω : (ω : Set E4) ⊆ unitCube) (hc : ω.card = N) :
    cubeSide N ^ s * (N * Estar (fun r => r ^ (-s)) -
      Ppress (fun r => r ^ (-s)) * (1280 * N * (N:ℝ)^(-(1/4:ℝ)))) ≤
      pairEnergy (fun r => r ^ (-s)) ω := by
  have hL : 0 < cubeSide N := by linarith [cubeSide_ge hN]
  let X := ω.image (fun x => cubeSide N • x)
  have him : X.card = N :=
    (card_image_of_injective ω (fun _ _ => (smul_right_inj hL.ne').mp)).trans hc
  have hx : ∀ y ∈ X, ∀ i, 0 ≤ y i ∧ y i ≤ cubeSide N := by
    intro y hy i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h0,h1⟩ := hω hx i
    change 0 ≤ cubeSide N * x i ∧ cubeSide N * x i ≤ cubeSide N
    exact ⟨by positivity,mul_le_of_le_one_right hL.le h1⟩
  have hv := mul_le_mul_of_nonneg_left (cube_excess hN hx) (pressure_nonnegative hs)
  have h := hP X
  rw [pressureLHS, him] at h
  have heq : (cubeSide N)^s * pairEnergy (fun r => r ^ (-s)) X =
      pairEnergy (fun r => r ^ (-s)) ω := by
    unfold X
    rw [riesz_dilate s hL, Real.rpow_neg hL.le,
      mul_inv_cancel_left₀ (by positivity)]
  apply le_trans _ heq.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sub_le_iff_le_add]
  exact h.trans (add_le_add le_rfl hv)

theorem theorem_1_4_1_lower_of_weakPressure_proof (s : ℝ) (hs : 4 < s)
    (hP : WeakPressure fun r => r ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      -C * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s := by
  let V : ℝ → ℝ := fun r => r ^ (-s)
  have hp : 0 ≤ Ppress V := pressure_nonnegative hs
  let C := 1280 * (8:ℝ)^(s/4) * Ppress V + 1
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro N hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < cubeSide N := by linarith [cubeSide_ge hN]
  have hden : 0 < (N:ℝ)^(1+s/4) := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ hden]
  apply le_csInf
  · obtain ⟨S, hc, _, hbox⟩ := cube_selection N hL.le (cubeSide_pow N)
    have hinj : Function.Injective (fun x : E4 => (cubeSide N)⁻¹ • x) :=
      fun _ _ => (smul_right_inj (inv_pos.mpr hL).ne').mp
    exact ⟨_, _, scaled_cube_mem hL hbox, (card_image_of_injective S hinj).trans hc, rfl⟩
  rintro _ ⟨ω,hω,hc,rfl⟩
  apply le_trans _ (cube_pair_lower s hs hP N hN ω hω hc)
  rw [← le_div_iff₀ hden, scaled_energy s hn, ← (eq_6_12_zeta_scale_proof s hs).2.2]
  unfold C V
  rw [le_div_iff₀ hn]
  linarith only [show 0 ≤ (N:ℝ)^(-(1/4:ℝ)) * N by positivity]

end D4Crystallization

