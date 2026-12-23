-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Exponential

/-! # Stretched exponentials with any real exponent at least one -/

public section
noncomputable section
namespace D4Crystallization
open Real Set Filter Topology

private theorem power_gap {β x y : ℝ} (hb : 1 ≤ β) (hx : 1 ≤ x) (hy : x ≤ y) :
    y - x ≤ y^β - x^β := by
  have hd (z : ℝ) (hz : z ∈ Ici (1:ℝ)) :
      HasDerivAt (fun r : ℝ => r^β - r) (β * z^(β-1) - 1) z := by
    have h : 0 < z := by linarith [show 1 ≤ z from hz]
    exact (Real.hasDerivAt_rpow_const (.inl h.ne')).sub (hasDerivAt_id' z)
  have hm : MonotoneOn (fun r : ℝ => r^β - r) (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun z => β * z^(β-1) - 1)
    · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt
    · intro z hz
      exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hb
        (Real.one_le_rpow (show 1 ≤ z from interior_subset hz) (sub_nonneg.mpr hb)))
  linarith only [hm hx (hx.trans hy) hy]

private theorem log_gap {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    log y - log x ≤ y - x := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  rw [← Real.log_div hy'.ne' hx'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hy' hx')).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hx']
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)]

theorem stretched_deriv (a β : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => exp (-a*x^β))
      (-(a*β*r^(β-1)*exp (-a*r^β))) r := by
  convert ((Real.hasDerivAt_rpow_const (p := β) (.inl hr.ne')).const_mul (-a)).exp using 1
  ring

theorem stretched_force (a β : ℝ) :
    Dforce (fun x : ℝ => exp (-a * x^β)) =
      a*β*(2:ℝ)^(β-1)*exp (-a*2^β) := by
  rw [Dforce,(stretched_deriv a β (by norm_num : (0:ℝ) < 2)).deriv, neg_neg]

theorem stretched_bounds {β a : ℝ} (hb : 1 ≤ β) (ha : 2*β ≤ a) :
    ExponentialKernel (fun x : ℝ => exp (-a*x^β)) a := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < β := by linarith
  refine ⟨?_, fun _ _ => exp_pos _, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_const.mul
      (contDiffOn_id.rpow_const_of_ne fun r h => (show 0 < r from h).ne')).exp
  · intro r hr
    rw [(stretched_deriv a β hr).deriv]
    exact neg_neg_of_pos (by positivity)
  · rw [stretched_force]
    have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (sub_nonneg.mpr hb)
    have h' := one_le_mul_of_one_le_of_one_le hb h
    rw [show 2/a * (a*β*(2:ℝ)^(β-1)*exp (-a*2^β)) =
        (2*(β*(2:ℝ)^(β-1))) * exp (-a*2^β) by field_simp]
    exact le_mul_of_one_le_left (exp_pos _).le (by linarith)
  · intro r hr
    rw [← exp_add, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (power_gap hb (by norm_num) hr) ha'.le,
      mul_nonneg ha'.le (sub_nonneg.mpr hr)]
  · intro x y hx hy
    have hx' : 0 < x := by linarith
    have hy' : 0 < y := by linarith
    rw [(stretched_deriv a β hy').deriv, (stretched_deriv a β hx').deriv, neg_neg, neg_neg,
      Real.rpow_def_of_pos hy' (β-1), Real.rpow_def_of_pos hx' (β-1)]
    simp only [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hb'.le
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (power_gap hb hx hy) ha'.le,
      mul_le_mul_of_nonneg_right (log_gap hx hy) (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_right (show β-1 ≤ a/2 by linarith) (sub_nonneg.mpr hy)]

theorem stretched_prune {η β : ℝ} (hη : 0 < η ∧ η < 1/10) (hb : 1 ≤ β) :
    Tendsto (fun a : ℝ => exp (-a*(2/(1+η))^β) /
      Dforce (fun r => exp (-a*r^β))) atTop atTop := by
  let x := 2/(1+η)
  have hη' : 0 < 1+η := by linarith [hη.1]
  have h1 : 1 ≤ x := (le_div_iff₀ hη').mpr (by linarith [hη.2])
  have h2 : x < 2 := (div_lt_iff₀ hη').mpr (by linarith [hη.1])
  have hgap : 0 < (2:ℝ)^β - x^β := by linarith [power_gap hb h1 h2.le]
  have hb' : 0 < β := by linarith
  have h := (tendsto_exp_mul_div_rpow_atTop 1 _ hgap).const_mul_atTop
    (show 0 < (β * (2:ℝ)^(β-1))⁻¹ by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [stretched_force, Real.rpow_one,
    show ((2:ℝ)^β - x^β)*a = -a*x^β - (-a*2^β) by ring, exp_sub]
  unfold x
  field_simp

end D4Crystallization

