-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.CubeScale
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Surface-order volume excess of the enlarged cube -/

public section
noncomputable section
namespace D4Crystallization
open Real Finset
open scoped Classical

open MeasureTheory

private theorem box_volume {L : ℝ} (hL : 0 ≤ L) {X : Finset E4}
    (hx : ∀ x ∈ X, ∀ i, 0 ≤ x i ∧ x i ≤ L) : unionVolume X ≤ (L + 4)^4 := by
  let a : Fin 4 → ℝ := fun _ => -2
  let b : Fin 4 → ℝ := fun _ => L + 2
  have hab : a ≤ b := by intro i; dsimp [a,b]; linarith
  have hsub : (⋃ x ∈ X, Metric.ball x (√2)) ⊆
      (@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹' (Set.Icc a b) := by
    intro y hy
    obtain ⟨x,hx',hy⟩ := Set.mem_iUnion₂.mp hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hdiff (i : Fin 4) : |y i - x i| < 2 := by
      have h := (PiLp.norm_apply_le (y-x) i).trans_lt hy
      rw [Real.norm_eq_abs] at h
      exact h.trans (by norm_num [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)])
    constructor
    · intro i
      change -2 ≤ y i
      linarith [(abs_lt.mp (hdiff i)).1, (hx x hx' i).1]
    · intro i
      change y i ≤ L + 2
      linarith [(abs_lt.mp (hdiff i)).2, (hx x hx' i).2]
  have hv := measure_mono (μ := volume) hsub
  rw [(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    measurableSet_Icc.nullMeasurableSet] at hv
  have hm := ENNReal.toReal_mono measure_Icc_lt_top.ne hv
  rw [Real.volume_Icc_pi_toReal hab] at hm
  apply hm.trans_eq
  simp [a,b]
  ring

private theorem quartic_excess {L : ℝ} (hL : 2 ≤ L) : (L+4)^4 - L^4 ≤ 160*L^3 := by
  have h1 : 2 * L ≤ L^2 := by nlinarith
  have h2 : 2 * L^2 ≤ L^3 := by nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  linarith only [hL,h1,h2]

theorem cube_excess {N : ℕ} (hN : 2 ≤ N) {X : Finset E4}
    (hx : ∀ x ∈ X, ∀ i, 0 ≤ x i ∧ x i ≤ cubeSide N) :
    unionVolume X - 8 * N ≤ 1280 * N * (N:ℝ)^(-(1/4:ℝ)) := by
  have h := cubeSide_ge hN
  have hvol := cubeSide_pow N
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < (N:ℝ)^(1/4:ℝ) := by positivity
  have hp : (N:ℝ)^(1/4:ℝ) ≤ cubeSide N := by
    by_contra! hlt
    have h4 := pow_lt_pow_left₀ hlt (by linarith : 0 ≤ cubeSide N) (by decide : (4:ℕ) ≠ 0)
    rw [← Real.rpow_mul_natCast hN'.le] at h4
    norm_num at h4
    linarith
  calc
    _ ≤ (cubeSide N + 4)^4 - cubeSide N^4 := by
      rw [hvol]
      exact sub_le_sub (box_volume (by linarith) hx) le_rfl
    _ ≤ 160 * cubeSide N^3 := quartic_excess h
    _ ≤ _ := by
      rw [Real.rpow_neg hN'.le, ← div_eq_mul_inv, le_div_iff₀ hr]
      have hc : 0 < cubeSide N := by linarith
      nlinarith only [hvol, mul_le_mul_of_nonneg_left hp (pow_nonneg hc.le 3)]

end D4Crystallization

