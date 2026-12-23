-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Decay

/-! # Signs, regularity and normalized estimates for the two kernels -/

public section
noncomputable section
namespace D4Crystallization
open Set Real D4Steep

structure KernelBounds (V : ℝ → ℝ) (t : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 V (Ioi 0)
  pos : ∀ r, 0 < r → 0 < V r
  neg : ∀ r, 0 < r → deriv V r < 0
  convex : ConvexOn ℝ (Ici 2) V
  value : ∀ r, 2 ≤ r → V r ≤ 2/t * Dforce V * (2/r)^t
  force : ∀ r, 2 ≤ r → |deriv V r| ≤ r * Dforce V * (2/r)^t

theorem force_gauss (a : ℝ) :
    Dforce (fun r : ℝ => exp (-a*r^2)) = 4*a*exp (-4*a) := by
  rw [Dforce, (gaussian_deriv a 2).deriv]
  ring_nf

theorem force_riesz (s : ℝ) :
    Dforce (fun r : ℝ => r ^ (-s)) = s * (2:ℝ)^(-s-1) := by
  rw [Dforce, (riesz_deriv s 2 (by norm_num)).deriv]
  ring

theorem gaussian_kernel {a : ℝ} (ha : 1 ≤ a) :
    KernelBounds (fun r => exp (-a*r^2)) a := by
  have ha' : 0 < a := by linarith
  refine ⟨?_, fun _ _ => exp_pos _, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_const.mul (contDiffOn_id.pow 2)).exp
  · intro r hr
    rw [(gaussian_deriv a r).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hr) (exp_pos _)
  · apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
      (f' := fun r => -2 * a * r * exp (-a * r^2))
      (f'' := fun r => (-2*a)*exp (-a*r^2) + (-2*a*r)*(-2*a*r*exp (-a*r^2)))
    · exact fun r _ => (gaussian_deriv a r).continuousAt.continuousWithinAt
    · exact fun r _ => (gaussian_deriv a r).hasDerivWithinAt
    · intro r _
      simpa only [mul_one] using! (((hasDerivAt_id' r).const_mul (-2*a)).mul
        (gaussian_deriv a r)).hasDerivWithinAt (s := interior (Ici 2))
    · intro r hr
      rw [interior_Ici] at hr
      have hr' : 2 < r := hr
      have h : 0 ≤ 2*a*r^2 - 1 := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg r)]
      convert mul_nonneg (mul_nonneg (show 0 ≤ 2*a by positivity) h)
        (exp_pos (-a*r^2)).le using 1
      ring
  · intro r hr
    rw [force_gauss]
    have hr' : 0 < r := by linarith
    calc
      _ ≤ exp (-4*a) * (2/r)^a := gauss_ratio ha'.le hr
      _ ≤ _ := by
        rw [show 2/a * (4*a*exp (-4*a)) = 8 * exp (-4*a) by field_simp; ring]
        gcongr
        linarith [exp_pos (-4*a)]
  · intro r hr
    have hr' : 0 < r := by linarith
    rw [force_gauss, (gaussian_deriv a r).deriv, abs_of_neg (by
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hr') (exp_pos _))]
    calc
      _ = 2*a*r*exp (-a*r^2) := by ring
      _ ≤ 2*a*r*(exp (-4*a) * (2/r)^a) :=
        mul_le_mul_of_nonneg_left (gauss_ratio ha'.le hr) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ a*r*exp (-4*a)*(2/r)^a by positivity]

theorem riesz_kernel {s : ℝ} (hs : 0 < s) :
    KernelBounds (fun r => r^(-s)) s := by
  refine ⟨?_, fun r hr => Real.rpow_pos_of_pos hr _, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_id.rpow_const_of_ne (fun r hr => (show 0 < r from hr).ne')
  · intro r hr
    rw [(riesz_deriv s r hr).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (Real.rpow_pos_of_pos hr _)
  · apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
      (f' := fun r => -s*r^(-s-1))
      (f'' := fun r => -s*((-s-1)*r^(-s-1-1)))
    · intro r hr
      exact (riesz_deriv s r (by linarith [show 2 ≤ r from hr])).continuousAt.continuousWithinAt
    · intro r hr
      exact (riesz_deriv s r (by linarith [show 2 ≤ r from interior_subset hr])).hasDerivWithinAt
    · intro r hr
      have h : 0 < r := by linarith [show 2 ≤ r from interior_subset hr]
      exact ((Real.hasDerivAt_rpow_const (p := -s-1) (.inl h.ne')).const_mul (-s)).hasDerivWithinAt
    · intro r hr
      have h : 0 < r := by linarith [show 2 ≤ r from interior_subset hr]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  · intro r hr
    have hr' : 0 < r := by linarith
    rw [force_riesz, riesz_ratio hr', Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
    exact le_of_eq (by field_simp)
  · intro r hr
    have hr' : 0 < r := by linarith
    rw [force_riesz, (riesz_deriv s r hr').deriv, abs_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (Real.rpow_pos_of_pos hr' _)),
      Real.rpow_sub_one hr'.ne', Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0), riesz_ratio hr']
    calc
      _ = (2/r) * (s * ((2:ℝ)^(-s) / 2) * (2/r)^s) := by field_simp
      _ ≤ r * (s * ((2:ℝ)^(-s) / 2) * (2/r)^s) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ hr']
        nlinarith
      _ = _ := by ring

theorem lemma_4_3_quad_steep_proof (K : ℝ) (hK : 2 ≤ K) :
    (∀ a : ℝ, K + 1 ≤ a →
        0 < Dforce (fun r => Real.exp (-a * r ^ 2)) ∧ ∀ u : ℝ, |u| ≤ 1 / (4 * K) →
          Real.exp (-a * 2 ^ 2) - Dforce (fun r => Real.exp (-a * r ^ 2)) * u +
              K * Dforce (fun r => Real.exp (-a * r ^ 2)) * u ^ 2 ≤
            Real.exp (-a * (2 + u) ^ 2)) ∧
      ∀ s : ℝ, 12 * K ≤ s →
        0 < Dforce (fun r => r ^ (-s)) ∧ ∀ u : ℝ, |u| ≤ 1 / (4 * K) →
          (2 : ℝ) ^ (-s) - Dforce (fun r => r ^ (-s)) * u + K * Dforce (fun r => r ^ (-s)) * u ^ 2 ≤
            (2 + u) ^ (-s) := by
  constructor
  · intro a ha
    simp only [force_gauss, one_div]
    have ha' : 0 < a := by linarith
    exact ⟨by positivity, fun _ hu => gaussian_quad hK ha hu⟩
  · intro s hs
    simp only [force_riesz, one_div]
    have hs' : 0 < s := by linarith
    exact ⟨by positivity, fun _ hu => riesz_quad hK hs hu⟩

end D4Crystallization

