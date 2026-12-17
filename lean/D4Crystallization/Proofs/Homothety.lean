-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.DefsStep2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory
open scoped Pointwise

/-! # (3.19): the homothety return to `Z = (1+η)⁻¹ Y` -/

/-- Scaling by `c > 0` maps Voronoi cells to Voronoi cells. -/
private lemma voronoiCell_smul (Y : Set E4) (p : E4) {c : ℝ} (hc : 0 < c) :
    voronoiCell ((fun x => c • x) '' Y) (c • p) = c • voronoiCell Y p := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  have key : ∀ z : E4, ‖x - c • z‖ = c * ‖c⁻¹ • x - z‖ := by
    intro z
    have hz : x - c • z = c • (c⁻¹ • x - z) := by rw [smul_sub, smul_inv_smul₀ hc.ne']
    rw [hz, norm_smul, Real.norm_of_nonneg hc.le]
  simp only [voronoiCell, Set.mem_ofPred_eq, Set.forall_mem_image, key]
  exact forall₂_congr fun y _ =>
    ⟨fun h => le_of_mul_le_mul_left h hc, fun h => mul_le_mul_of_nonneg_left h hc.le⟩

/-- The rescaled local window is the image of the enlarged window. -/
private lemma window_smul (Y : Set E4) (η : ℝ) (hη : 0 < η) (p : E4) :
    voronoiCell ((fun x => (1 + η)⁻¹ • x) '' Y) ((1 + η)⁻¹ • p) ∩
        Metric.ball ((1 + η)⁻¹ • p) (√2) =
      (1 + η)⁻¹ • (voronoiCell Y p ∩ Metric.ball p ((1 + η) * √2)) := by
  have h1 : (0 : ℝ) < 1 + η := by linarith
  have hc : (0 : ℝ) < (1 + η)⁻¹ := inv_pos.mpr h1
  rw [Set.smul_set_inter₀ hc.ne', _root_.smul_ball hc.ne', voronoiCell_smul Y p hc,
    Real.norm_of_nonneg hc.le, ← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul]

private lemma finrank_E4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin

/-- The first equality of (3.19). -/
private lemma homothety_eq (Y : Set E4) (η : ℝ) (hη : 0 < η) (p : E4) :
    localVolume ((fun x => (1 + η)⁻¹ • x) '' Y) ((1 + η)⁻¹ • p) =
      (1 + η) ^ (-4 : ℤ) *
        (volume (voronoiCell Y p ∩ Metric.ball p ((1 + η) * √2))).toReal := by
  have h1 : (0 : ℝ) < 1 + η := by linarith
  have hc : (0 : ℝ) ≤ (1 + η)⁻¹ := (inv_pos.mpr h1).le
  rw [localVolume, window_smul Y η hη p, Measure.addHaar_smul_of_nonneg volume hc,
    finrank_E4, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc 4), inv_pow,
    zpow_neg, zpow_ofNat]

/-- `(1+η)⁻⁴ ≥ 1 - 4η` for `η ≥ 0`. -/
private lemma bernoulli_inv_four (η : ℝ) (hη : 0 ≤ η) : 1 - 4 * η ≤ (1 + η) ^ (-4 : ℤ) := by
  have h1 : (0 : ℝ) < (1 + η) ^ 4 := by positivity
  rw [zpow_neg, zpow_ofNat, ← one_div, le_div_iff₀ h1]
  have hpoly : 1 - (1 - 4 * η) * (1 + η) ^ 4 =
      η ^ 2 * (10 + 20 * η + 15 * η ^ 2 + 4 * η ^ 3) := by ring
  have hnn : 0 ≤ η ^ 2 * (10 + 20 * η + 15 * η ^ 2 + 4 * η ^ 3) := by positivity
  linarith

/-- The volume of the 4-ball of radius `√2` is `2π²`. -/
private lemma volume_ball_sqrt_two (p : E4) :
    volume (Metric.ball p (√2)) = ENNReal.ofReal (2 * π ^ 2) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by rw [finrank_E4]) p, finrank_E4,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs : (√2 : ℝ) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hs, Nat.factorial_two]
  push_cast
  ring

/-- `U_p(Y) ≤ 2π²`. -/
private lemma localVolume_le (Y : Set E4) (p : E4) : localVolume Y p ≤ 2 * π ^ 2 := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [← volume_ball_sqrt_two p]
  exact measure_mono Set.inter_subset_right

theorem eq_3_19_homothety_return_proof (Y : Set E4) (η : ℝ) (hη : 0 < η) (p : E4) :
    localVolume ((fun x => (1 + η)⁻¹ • x) '' Y) ((1 + η)⁻¹ • p) =
        (1 + η) ^ (-4 : ℤ) *
          (volume (voronoiCell Y p ∩ Metric.ball p ((1 + η) * √2))).toReal ∧
      localVolume Y p - 8 * π ^ 2 * η ≤
        localVolume ((fun x => (1 + η)⁻¹ • x) '' Y) ((1 + η)⁻¹ • p) := by
  refine ⟨homothety_eq Y η hη p, ?_⟩
  rw [homothety_eq Y η hη p]
  set c4 : ℝ := (1 + η) ^ (-4 : ℤ) with hc4
  set V2 : ℝ := (volume (voronoiCell Y p ∩ Metric.ball p ((1 + η) * √2))).toReal with hV2
  set L : ℝ := localVolume Y p with hL
  have hc4nn : 0 ≤ c4 := by rw [hc4]; positivity
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hL2 : L ≤ 2 * π ^ 2 := localVolume_le Y p
  have hLV : L ≤ V2 := by
    have hsub : voronoiCell Y p ∩ Metric.ball p (√2) ⊆
        voronoiCell Y p ∩ Metric.ball p ((1 + η) * √2) :=
      Set.inter_subset_inter_right _
        (Metric.ball_subset_ball (by nlinarith [Real.sqrt_nonneg 2]))
    exact ENNReal.toReal_mono
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
      (measure_mono hsub)
  have hb : 1 - 4 * η ≤ c4 := bernoulli_inv_four η hη.le
  have h1 : c4 * L ≤ c4 * V2 := mul_le_mul_of_nonneg_left hLV hc4nn
  have h2 : (1 - 4 * η) * L ≤ c4 * L := mul_le_mul_of_nonneg_right hb hL0
  have h3 : η * L ≤ η * (2 * π ^ 2) := mul_le_mul_of_nonneg_left hL2 hη.le
  nlinarith [h1, h2, h3]

end D4Crystallization
