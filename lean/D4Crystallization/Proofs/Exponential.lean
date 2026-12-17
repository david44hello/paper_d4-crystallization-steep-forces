-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Moments

/-! # Admission from uniform exponential decay of the force

A single decay bound on the half-line starting at one controls the two
sides of the first shell as well as all farther shells. -/

public section
noncomputable section
namespace D4Crystallization
open Real D4Steep Set Filter Topology

structure ExponentialKernel (V : ℝ → ℝ) (a : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 V (Ioi 0)
  pos : ∀ r, 0 < r → 0 < V r
  neg : ∀ r, 0 < r → deriv V r < 0
  scale : V 2 ≤ 2/a * Dforce V
  decay : ∀ r, 2 ≤ r → V r ≤ V 2 * exp (-(a/2)*(r-2))
  force : ∀ x y, 1 ≤ x → x ≤ y → -deriv V y ≤ -deriv V x * exp (-(a/2)*(y-x))

private theorem exp_power_decay {a r : ℝ} (ha : 0 ≤ a) (hr : 2 ≤ r) :
    exp (-(a/2)*(r-2)) ≤ (2/r)^a := by
  have h : 0 < r/2 := by linarith
  have hr' : 0 < r := by linarith
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp,
    show 2/r = (r/2)⁻¹ by field_simp, Real.log_inv]
  linarith only [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos h) ha]

theorem ExponentialKernel.bounds {V : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ExponentialKernel V a) : KernelBounds V a := by
  have hD : 0 < Dforce V := neg_pos.mpr (h.neg _ (by norm_num))
  refine ⟨h.smooth, h.pos, h.neg, ?_, ?_, ?_⟩
  · have hd := h.smooth.differentiableOn (by norm_num)
    apply MonotoneOn.convexOn_of_deriv (convex_Ici _)
    · exact h.smooth.continuousOn.mono (Ici_subset_Ioi.mpr (by norm_num))
    · exact hd.mono (interior_subset.trans (Ici_subset_Ioi.mpr (by norm_num)))
    · rw [interior_Ici]
      intro x hx y _ hxy
      have hx' : 2 < x := hx
      have hf := h.force x y (by linarith) hxy
      have he : exp (-(a/2)*(y-x)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hxy))
      linarith only [hf, mul_le_of_le_one_right
        (neg_nonneg.mpr (h.neg x (by linarith)).le) he]
  · intro r hr
    exact (h.decay r hr).trans (mul_le_mul h.scale (exp_power_decay ha.le hr)
      (exp_pos _).le (by positivity))
  · intro r hr
    rw [abs_of_neg (h.neg r (by linarith))]
    refine (h.force 2 r (by norm_num) hr).trans ?_
    exact mul_le_mul (show Dforce V ≤ r * Dforce V from le_mul_of_one_le_left hD.le (by linarith))
      (exp_power_decay ha.le hr) (exp_pos _).le (by positivity)

private theorem exp_contact {a K t : ℝ} (hK : 2 ≤ K) (ha : 8*K ≤ a) (ht : 0 ≤ t)
    (ht' : t ≤ (4*K)⁻¹) : exp (-(a/2)*t) ≤ 1 - 2*K*t := by
  have h := (contact_range hK ht').2
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he : 1 + 4*K*t ≤ exp (a/2*t) :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_right ha ht]) (add_one_le_exp _)
  have hkt : 0 ≤ 4*K*t := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right h hkt, mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1 - 2*K*t by linarith)]

theorem ExponentialKernel.quad {V : ℝ → ℝ} {a K : ℝ} (hK : 2 ≤ K) (ha : 8*K ≤ a)
    (h : ExponentialKernel V a) (u : ℝ) (hu : |u| ≤ 1/(4*K)) :
    V 2 - Dforce V * u + K * Dforce V * u ^ 2 ≤ V (2+u) := by
  have hD : 0 < Dforce V := neg_pos.mpr (h.neg _ (by norm_num))
  rw [one_div] at hu
  apply support_of_force (force := fun t => -deriv V (2+t) / Dforce V) hK hD hu
  · intro t ht
    have hr : 0 < 2 + t := by linarith [(contact_range hK ht).1, neg_le_abs t]
    have hd := (h.smooth.differentiableOn (by norm_num) (2+t) hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr)
    convert hd.hasDerivAt.comp t ((hasDerivAt_id' t).const_add 2) using 1
    · rfl
    · field_simp
  · intro t ht ht'
    rw [div_le_iff₀ hD, mul_comm]
    have hf := h.force 2 (2+t) (by norm_num) (by linarith)
    rw [add_sub_cancel_left] at hf
    exact hf.trans (mul_le_mul_of_nonneg_left (exp_contact hK ha ht ht') hD.le)
  · intro t ht ht'
    rw [le_div_iff₀ hD]
    have hh : 1 ≤ 2 + -t := by linarith [(contact_range hK ht').1]
    have hf := h.force (2 + -t) 2 hh (by linarith)
    rw [show 2-(2 + -t) = t by ring, neg_mul (a/2) t, exp_neg, ← div_eq_mul_inv] at hf
    have hf' : Dforce V * exp (a/2*t) ≤ -deriv V (2 + -t) :=
      (le_div_iff₀ (exp_pos _)).mp hf
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans
      (by nlinarith [mul_le_mul_of_nonneg_right ha ht,
        mul_nonneg (show 0 ≤ K by linarith) ht] : 1+2*K*t ≤ a/2*t+1)
      (add_one_le_exp _)) hD.le) hf'

end D4Crystallization

