-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.CubeGrid
public import D4Crystallization.Proofs.CubeBoundary
public import Mathlib.Tactic.FieldSimp

/-! # Scaling the cube comparison and retaining the signed deficit -/

public section
noncomputable section
namespace D4Crystallization
open Real Finset
open scoped Classical


theorem riesz_dilate (s : ℝ) {t : ℝ} (ht : 0 < t) (S : Finset E4) :
    pairEnergy (fun r => r^(-s)) (S.image (fun x => t • x)) =
      t^(-s) * pairEnergy (fun r => r^(-s)) S := by
  have hinj : Function.Injective (fun x : E4 => t • x) := fun _ _ => (smul_right_inj ht.ne').mp
  unfold pairEnergy
  rw [sum_image hinj.injOn, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← image_erase hinj S x, sum_image hinj.injOn, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact Real.mul_rpow ht.le (norm_nonneg _)

def cubeSide (N : ℕ) := (8*(N:ℝ))^(1/4:ℝ)

theorem cubeSide_pow (N : ℕ) : cubeSide N ^ 4 = 8 * (N:ℝ) := by
  unfold cubeSide
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem cubeSide_ge {N : ℕ} (hN : 2 ≤ N) : 2 ≤ cubeSide N := by
  have hvol := cubeSide_pow N
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ cubeSide N := by unfold cubeSide; positivity
  by_contra! hlt
  have hlt' := pow_lt_pow_left₀ hlt h0 (by decide : (4 : ℕ) ≠ 0)
  linarith

theorem scaled_energy (s : ℝ) {N : ℕ} (hN : 0 < (N:ℝ)) (E : ℝ) :
    cubeSide N ^ s * E / (N:ℝ) ^ (1 + s/4) = (8:ℝ)^(s/4) * E / N := by
  unfold cubeSide
  rw [← Real.rpow_mul (by positivity), show 1/4 * s = s/4 by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hN.le, Real.rpow_add hN, Real.rpow_one]
  have hpos : 0 < (N:ℝ)^(s/4) := by positivity
  field_simp

private theorem deficit_const (s : ℝ) {N : ℕ} (hN : 0 < (N:ℝ)) :
    (8:ℝ)^(s/4) * (2:ℝ)^(-s) / cubeSide N =
      (2:ℝ)^(-(s+3)/4) * (N:ℝ)^(-(1/4:ℝ)) := by
  unfold cubeSide
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hN.le, ← div_div,
    Real.rpow_neg hN.le]
  rw [show (8:ℝ) = (2:ℝ)^(3:ℕ) by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), div_eq_mul_inv]
  congr 2
  norm_num
  ring

theorem scaled_cube_mem {L : ℝ} (hL : 0 < L) {S : Finset E4}
    (hbox : ∀ v ∈ S, ∀ i, 0 ≤ v i ∧ v i ≤ L) :
    (↑(S.image (fun x => L⁻¹ • x)) : Set E4) ⊆ unitCube := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
  intro i
  obtain ⟨hi, hi'⟩ := hbox u hu i
  change 0 ≤ L⁻¹ * u i ∧ L⁻¹ * u i ≤ 1
  exact ⟨by positivity, by rwa [inv_mul_le_iff₀ hL, mul_one]⟩

private theorem minRiesz_le_cluster (s : ℝ) {N : ℕ} {S : Finset E4} (hcard : S.card = N)
    (hbox : ∀ v ∈ S, ∀ i, 0 ≤ v i ∧ v i ≤ cubeSide N) (hL : 0 < cubeSide N) :
    minRiesz s unitCube N ≤ cubeSide N ^ s * pairEnergy (fun r => r^(-s)) S := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨ω, _, _, rfl⟩
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  · have hinj : Function.Injective (fun x : E4 => (cubeSide N)⁻¹ • x) :=
      fun _ _ => (smul_right_inj (inv_pos.mpr hL).ne').mp
    refine ⟨_, scaled_cube_mem hL hbox, (card_image_of_injective S hinj).trans hcard, ?_⟩
    rw [riesz_dilate s (inv_pos.mpr hL), Real.inv_rpow hL.le, Real.rpow_neg hL.le, inv_inv]

theorem cube_upper_of_scale (hsub : ∀ v ∈ H, ∀ w ∈ H, v - w ∈ H)
    (s : ℝ) (hz : (8 : ℝ) ^ (s / 4) * Estar (fun r => r ^ (-s)) = 2 ^ (s / 4) * zetaD4 s)
    (hs : 4 < s) (N : ℕ) (hN : 2 ≤ N) :
    minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ≤
      -(2 : ℝ) ^ (-(s + 3) / 4) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hL := cubeSide_ge hN
  have hL0 : 0 < cubeSide N := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨S,hc,hS,hbox⟩ := cube_selection N hL0.le (cubeSide_pow N)
  have hu := minRiesz_le_cluster s hc hbox hL0
  have he := cluster_deficit hsub hs hL0.le hS hbox
  rw [hc] at he
  have hb : (N:ℝ) / cubeSide N ≤ (N:ℝ) / (1+cubeSide N/2) :=
    div_le_div_of_nonneg_left hn.le (by positivity) (by linarith)
  have he' := he.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (2:ℝ)^(-s) by positivity)) _)
  refine le_trans (sub_le_sub (div_le_div_of_nonneg_right hu (by positivity)) le_rfl) ?_
  rw [scaled_energy s hn, ← hz]
  refine le_trans (sub_le_sub (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by positivity)) hn.le) le_rfl) ?_
  rw [neg_mul, ← deficit_const s hn]
  exact le_of_eq (by field_simp; ring)

end D4Crystallization

