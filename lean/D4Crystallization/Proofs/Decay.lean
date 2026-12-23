-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Steep
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.GCongr

/-! # A common summable majorant for Gaussian and Riesz forces

After dividing by the force at two, both kernels are bounded by inverse
powers. The weight below covers the twelfth moment and the extra radial
factor in the Gaussian derivative. -/

public section
noncomputable section
namespace D4Steep

open Filter Real Topology

@[expose] def weight (t r : ℝ) : ℝ := r ^ 13 * (2 / r) ^ t

theorem weight_nonneg (t : ℝ) {r : ℝ} (hr : 2 ≤ r) : 0 ≤ weight t r := by
  have : 0 < r := by linarith
  unfold weight
  positivity

theorem weight_le {t r : ℝ} (ht : 18 ≤ t) (hr : 2 ≤ r) :
    weight t r ≤ (2:ℝ)^18 * r^(-5:ℝ) := by
  have hr' : 0 < r := by linarith
  calc
    _ ≤ r^13 * (2/r)^((18:ℕ):ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hr').mpr hr)
        (by norm_num; exact ht)) (by positivity)
    _ = _ := by
      rw [Real.rpow_natCast, Real.rpow_neg hr'.le,
        show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      field_simp

theorem weight_tendsto {r : ℝ} (hr : 2 < r) :
    Tendsto (fun t : ℝ => weight t r) atTop (𝓝 0) := by
  have hr' : 0 < r := by linarith
  simpa [weight] using (tendsto_rpow_atTop_of_base_lt_one (2/r)
    (by linarith [show 0 < 2/r by positivity]) ((div_lt_one hr').mpr hr)).const_mul (r^13)

theorem weights_summable {ι : Type*} {R : ι → ℝ} (hR : ∀ i, 2 ≤ R i)
    (hS : Summable fun i => R i ^ (-5:ℝ)) {t : ℝ} (ht : 18 ≤ t) :
    Summable fun i => weight t (R i) :=
  Summable.of_nonneg_of_le (fun i => weight_nonneg t (hR i)) (fun i => weight_le ht (hR i))
    (hS.mul_left ((2:ℝ)^18))

theorem far_zero {ι : Type*} {R : ι → ℝ} (hR : ∀ i, 2 < R i)
    (hS : Summable fun i => R i ^ (-5:ℝ)) :
    Tendsto (fun t : ℝ => ∑' i, weight t (R i)) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun t i => weight t (R i)) (g := fun _ => 0)
    (hS.mul_left ((2:ℝ)^18)) (fun i => weight_tendsto (hR i))
  simp only [tsum_zero] at h
  apply h
  filter_upwards [eventually_ge_atTop (18 : ℝ)] with t ht i
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg t (hR i).le)]
  exact weight_le ht (hR i).le

theorem gauss_ratio {a r : ℝ} (ha : 0 ≤ a) (hr : 2 ≤ r) :
    exp (-a * r^2) ≤ exp (-4*a) * (2/r)^a := by
  have hr' : 0 < r := by linarith
  rw [Real.rpow_def_of_pos (by positivity), ← exp_add, Real.exp_le_exp,
    show 2/r = (r/2)⁻¹ by field_simp, Real.log_inv]
  have h := log_le_sub_one_of_pos (by positivity : 0 < r/2)
  nlinarith only [mul_le_mul_of_nonneg_right (show log (r/2) ≤ r^2 - 4 by nlinarith) ha]

theorem riesz_ratio {s r : ℝ} (hr : 0 < r) :
    r^(-s) = (2:ℝ)^(-s) * (2/r)^s := by
  rw [div_rpow (by norm_num) hr.le, Real.rpow_neg hr.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have h : 0 < (2:ℝ)^s := by positivity
  field_simp

theorem gaussian_prune_limit {η : ℝ} (hη : 0 < η) :
    Tendsto (fun a : ℝ => exp (-a * (2 / (1 + η))^2) / (4*a*exp (-4*a))) atTop atTop := by
  let x := 2 / (1 + η)
  have hx : x < 2 := (div_lt_iff₀ (by positivity : 0 < 1+η)).mpr (by linarith)
  have hx' : 0 < x := by unfold x; positivity
  have h := (tendsto_exp_mul_div_rpow_atTop 1 (4-x^2) (by nlinarith)).const_mul_atTop
    (by norm_num : (0:ℝ) < 1/4)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  change 1/4 * (exp ((4-x^2)*a) / a^(1:ℝ)) = exp (-a*x^2) / (4*a*exp (-4*a))
  rw [Real.rpow_one, show (4-x^2)*a = -a*x^2 - (-4*a) by ring, exp_sub]
  field_simp

theorem riesz_prune_limit {η : ℝ} (hη : 0 < η) :
    Tendsto (fun s : ℝ => (2 / (1 + η))^(-s) / (s*(2:ℝ)^(-s-1))) atTop atTop := by
  have hlog : 0 < log (1+η) := Real.log_pos (by linarith)
  have h := (tendsto_exp_mul_div_rpow_atTop 1 _ hlog).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.rpow_one, ← Real.rpow_def_of_pos (by positivity : 0 < 1+η),
    div_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity : 0 ≤ 1+η),
    Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  have h2 : 0 < (2:ℝ)^(-s) := by positivity
  field_simp

end D4Steep

