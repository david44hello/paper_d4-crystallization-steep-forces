-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Exponential

/-! # Yukawa potentials -/

public section
noncomputable section
namespace D4Crystallization
open Real Set Filter Topology

theorem yukawa_deriv (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => exp (-a*x)/x)
      (-((a+1/r)*(exp (-a*r)/r))) r := by
  convert (((hasDerivAt_id' r).const_mul (-a)).exp.div (hasDerivAt_id' r) hr.ne') using 1
  field_simp
  ring

theorem yukawa_force (a : ℝ) :
    Dforce (fun x : ℝ => exp (-a*x)/x) = (a+1/2)*(exp (-a*2)/2) := by
  rw [Dforce,(yukawa_deriv a (by norm_num : (0:ℝ) < 2)).deriv, neg_neg]

private theorem yukawa_decay {x y a : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y) :
    exp (-a*y)/y ≤ exp (-a*x)/x * exp (-(a/2)*(y-x)) := by
  rw [div_mul_eq_mul_div, ← exp_add]
  refine le_trans (div_le_div_of_nonneg_left (exp_pos _).le hx hy)
    (div_le_div_of_nonneg_right ?_ hx.le)
  rw [exp_le_exp]
  linarith only [mul_nonneg ha.le (sub_nonneg.mpr hy)]

theorem yukawa_bounds {a : ℝ} (ha : 1 ≤ a) :
    ExponentialKernel (fun x : ℝ => exp (-a*x)/x) a := by
  have ha' : 0 < a := by linarith
  refine ⟨?_, fun r hr => by positivity, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_const.mul contDiffOn_id).exp.div contDiffOn_id
      (fun r hr => (show 0 < r from hr).ne')
  · intro r hr
    rw [(yukawa_deriv a hr).deriv]
    exact neg_neg_of_pos (by positivity)
  · rw [yukawa_force, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ ha']
    linarith
  · exact fun r hr => yukawa_decay ha' (by norm_num) hr
  · intro x y hx hy
    have hx' : 0 < x := by linarith
    have hy' : 0 < y := by linarith
    rw [(yukawa_deriv a hy').deriv,(yukawa_deriv a hx').deriv,neg_neg,neg_neg,mul_assoc]
    exact mul_le_mul (add_le_add le_rfl (one_div_le_one_div_of_le hx' hy))
      (yukawa_decay ha' hx' hy) (by positivity) (by positivity)

theorem yukawa_prune {η : ℝ} (hη : 0 < η) :
    Tendsto (fun a : ℝ => (exp (-a*(2/(1+η))) / (2/(1+η))) /
      Dforce (fun r => exp (-a*r)/r)) atTop atTop := by
  let x := 2/(1+η)
  have hx : 0 < x := by unfold x; positivity
  have h2 : x < 2 := (div_lt_iff₀ (by positivity : 0 < 1+η)).mpr (by linarith)
  have h := (tendsto_exp_mul_div_rpow_atTop 1 _ (sub_pos.mpr h2)).const_mul_atTop
    (by positivity : 0 < x⁻¹)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
  have ha' : 0 < a := by linarith
  rw [yukawa_force, Real.rpow_one, show (2-x)*a = -a*x - (-a*2) by ring, exp_sub]
  change _ ≤ (exp (-a*x)/x) / ((a+1/2) * (exp (-a*2)/2))
  calc
    _ = (exp (-a*x)/x) / (a * exp (-a*2)) := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right ha (exp_pos (-a*2)).le, (exp_pos (-a*2)).le]

end D4Crystallization

