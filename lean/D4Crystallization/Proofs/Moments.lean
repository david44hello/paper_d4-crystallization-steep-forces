-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Kernel
public import D4Crystallization.Proofs.LatticeSum

/-! # Bounds for the energy, pressure and weighted tail -/

public section
noncomputable section
namespace D4Crystallization
open Real D4Steep Filter Topology

private theorem moments {V : ℝ → ℝ} {t r : ℝ} (hk : KernelBounds V t)
    (ht : 18 ≤ t) (hr : 2 ≤ r) :
    V r ≤ 2/t * Dforce V * weight t r ∧
    r * |deriv V r| ≤ Dforce V * weight t r ∧
    r^12 * (V r + |deriv V r|) ≤ 2 * Dforce V * weight t r := by
  have hr' : 0 < r := by linarith
  have ht' : 0 < t := by linarith
  have hD : 0 < Dforce V := neg_pos.mpr (hk.neg _ (by norm_num))
  have hv : V r ≤ r * Dforce V * (2/r)^t := by
    apply le_trans (hk.value r hr)
    have h : 2/t ≤ r := (div_le_iff₀ ht').mpr (by nlinarith)
    gcongr
  have hw := hk.force r hr
  unfold weight
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (hk.value r hr) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · apply le_trans (mul_le_mul_of_nonneg_left hw hr'.le)
    calc
      _ = Dforce V * (r^2 * (2/r)^t) := by ring
      _ ≤ _ := by gcongr <;> linarith
  · apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hv hw) (show 0 ≤ r^12 by positivity))
    exact le_of_eq (by ring)

private def major (v : Hnz) := (2:ℝ)^18 * ‖(v:E4)‖^(-5:ℝ)

private theorem major_summable : Summable major :=
  (summable_H_subset (S := Hnz) (fun _ hv => hv.1) (s := 5) (by norm_num)).mul_left _

private theorem major_nonneg (v : Hnz) : 0 ≤ major v := by unfold major; positivity

private theorem major_total_nonneg : 0 ≤ ∑' v, major v := tsum_nonneg major_nonneg

private theorem base_sums (hmin : ∀ v ∈ H, v ≠ 0 → 2 ≤ ‖v‖)
    {V : ℝ → ℝ} {t : ℝ} (hk : KernelBounds V t) (ht : 18 ≤ t) :
    (Summable fun v : Hnz => V ‖(v:E4)‖ + ‖(v:E4)‖ * |deriv V ‖(v:E4)‖|) ∧
      Estar V ≤ 2/t * Dforce V * ∑' v, major v ∧
      8 * Ppress V ≤ Dforce V * ∑' v, major v := by
  have hD : 0 < Dforce V := neg_pos.mpr (hk.neg _ (by norm_num))
  have ht' : 0 < t := by linarith
  have hr (v : Hnz) : 2 ≤ ‖(v:E4)‖ := hmin _ v.property.1 v.property.2
  have hv (v : Hnz) : V ‖(v:E4)‖ ≤ 2/t * Dforce V * major v :=
    (moments hk ht (hr v)).1.trans
      (mul_le_mul_of_nonneg_left (weight_le ht (hr v)) (by positivity))
  have hw (v : Hnz) : ‖(v:E4)‖ * |deriv V ‖(v:E4)‖| ≤ Dforce V * major v :=
    (moments hk ht (hr v)).2.1.trans
      (mul_le_mul_of_nonneg_left (weight_le ht (hr v)) hD.le)
  have hsumV := Summable.of_nonneg_of_le
    (fun v : Hnz => (hk.pos _ (by linarith [hr v] : 0 < ‖(v:E4)‖)).le)
    hv (major_summable.mul_left (2/t * Dforce V))
  have hsumW := Summable.of_nonneg_of_le (fun v : Hnz =>
    (show 0 ≤ ‖(v:E4)‖ * |deriv V ‖(v:E4)‖| by positivity)) hw
    (major_summable.mul_left (Dforce V))
  refine ⟨hsumV.add hsumW, ?_, ?_⟩
  · rw [← tsum_mul_left]
    exact hsumV.tsum_le_tsum hv (major_summable.mul_left _)
  · have hp := hsumW.tsum_le_tsum hw (major_summable.mul_left _)
    have heq (v : Hnz) : ‖(v:E4)‖ * |deriv V ‖(v:E4)‖| = -(‖(v:E4)‖ * deriv V ‖(v:E4)‖) := by
      rw [abs_of_neg (hk.neg _ (by linarith [hr v])), mul_neg]
    simp_rw [heq] at hp
    rw [tsum_neg, tsum_mul_left] at hp
    unfold Ppress
    linarith only [hp, mul_nonneg hD.le major_total_nonneg]

private theorem far_min (v : Hfar) : 2 < ‖(v:E4)‖ := by
  nlinarith [v.property.2, norm_nonneg (v:E4)]

private theorem far_summable : Summable fun v : Hfar => ‖(v:E4)‖ ^ (-5:ℝ) :=
  summable_H_subset (S := Hfar) (fun _ hv => hv.1) (by norm_num)

private theorem far_sum {V : ℝ → ℝ} {t : ℝ} (hk : KernelBounds V t) (ht : 18 ≤ t) :
    (Summable fun v : Hfar => ‖(v:E4)‖ ^ 12 * (V ‖(v:E4)‖ + |deriv V ‖(v:E4)‖|)) ∧
      Xi V ≤ 2 * ∑' v : Hfar, weight t ‖(v:E4)‖ := by
  have hD : 0 < Dforce V := neg_pos.mpr (hk.neg _ (by norm_num))
  have hw := (weights_summable (fun v => (far_min v).le) far_summable ht).mul_left (2 * Dforce V)
  have hbound := fun v : Hfar => (moments hk ht (far_min v).le).2.2
  have hpos (v : Hfar) := hk.pos _ (show 0 < ‖(v:E4)‖ by linarith [far_min v])
  have hsum := Summable.of_nonneg_of_le (fun v : Hfar => mul_nonneg
    (show 0 ≤ ‖(v:E4)‖ ^ 12 by positivity) (add_nonneg (hpos v).le (abs_nonneg _))) hbound hw
  have hi := hsum.tsum_le_tsum hbound hw
  rw [tsum_mul_left] at hi
  refine ⟨hsum, ?_⟩
  rw [Xi, inv_mul_le_iff₀ hD, ← mul_assoc, mul_comm (Dforce V)]
  exact hi

/-- Sufficient conditions for admission of an entire parameterized family.
Only the short-range estimate and the force-normalized pruning limit
are specific to the family, beyond the uniform kernel bounds. -/
theorem eventually_steep (hmin : ∀ v ∈ H, v ≠ 0 → 2 ≤ ‖v‖)
    {η K δ0 : ℝ} (hδ : 0 < δ0 ∧ δ0 < 1/10) (V : ℝ → ℝ → ℝ)
    (hkernel : ∀ᶠ t in atTop, KernelBounds (V t) t)
    (hquad : ∀ᶠ t in atTop, ∀ u : ℝ, |u| ≤ 1/(4*K) →
      V t 2 - Dforce (V t) * u + K * Dforce (V t) * u^2 ≤ V t (2+u))
    (hprune : Tendsto (fun t => V t (2 / (1+η)) / Dforce (V t)) atTop atTop) :
    ∀ᶠ t in atTop, SteepClass η (1/(4*K)) K δ0 (V t) := by
  let M := ∑' v, major v
  have hcore : Tendsto (fun t : ℝ => 2/t * M) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop
      (tendsto_id (α := ℝ))).mul_const M
  have htail : Tendsto (fun t : ℝ => 2 * ∑' v : Hfar, weight t ‖(v:E4)‖) atTop (𝓝 0) := by
    simpa using (far_zero far_min far_summable).const_mul 2
  filter_upwards [eventually_ge_atTop (18:ℝ), hkernel, hquad,
    hcore.eventually (gt_mem_nhds hδ.1), htail.eventually (gt_mem_nhds hδ.1),
    hprune.eventually (eventually_ge_atTop (M+2))] with t ht hk hq hc hξ hp
  have hD : 0 < Dforce (V t) := neg_pos.mpr (hk.neg _ (by norm_num))
  obtain ⟨hsum, he, hP⟩ := base_sums hmin hk ht
  obtain ⟨hfar, hXi⟩ := far_sum hk ht
  have hE : Estar (V t) ≤ δ0 * Dforce (V t) := by
    apply he.trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hc) hD.le
  refine ⟨hk.smooth, hk.pos, hk.neg, hk.convex, hsum, hfar, ?_, hq, hE, hXi.trans (le_of_lt hξ)⟩
  have hp' := (le_div_iff₀ hD).mp hp
  change 8 * Ppress (V t) ≤ Dforce (V t) * M at hP
  have hδD := mul_le_mul_of_nonneg_right (show δ0 ≤ 1 by linarith [hδ.2]) hD.le
  have hM : 0 ≤ M := major_total_nonneg
  nlinarith only [hp',hP,hE,hδD,hD,mul_nonneg hM hD.le]

end D4Crystallization


