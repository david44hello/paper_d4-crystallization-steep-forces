-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # First-shell quadratic steepness

Subtract the quadratic support and compare the force on either side of radius two.
On the outward side a reciprocal tangent bound suffices throughout the interval.
-/

open Set Real

public section
noncomputable section

namespace D4Steep

theorem gaussian_deriv (a r : ℝ) :
    HasDerivAt (fun x : ℝ => exp (-a * x ^ 2)) (-2 * a * r * exp (-a * r ^ 2)) r := by
  convert (((hasDerivAt_id' r).pow 2).const_mul (-a)).exp using 1
  simp only [Pi.pow_apply]
  ring

theorem riesz_deriv (s r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => x ^ (-s)) (-s * r ^ (-s - 1)) r :=
  Real.hasDerivAt_rpow_const (.inl hr.ne')

theorem support_of_force {V force : ℝ → ℝ} {D K u : ℝ}
    (_hK : 2 ≤ K) (hD : 0 < D) (hu : |u| ≤ (4 * K)⁻¹)
    (hd : ∀ t : ℝ, |t| ≤ (4 * K)⁻¹ →
      HasDerivAt (fun z => V (2 + z)) (-D * force t) t)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ (4 * K)⁻¹ → force t ≤ 1 - 2 * K * t)
    (hm : ∀ t : ℝ, 0 ≤ t → t ≤ (4 * K)⁻¹ → 1 + 2 * K * t ≤ force (-t)) :
    V 2 - D * u + K * D * u ^ 2 ≤ V (2 + u) := by
  let R := (4 * K)⁻¹
  let f := fun t : ℝ => V (2 + t) + D * t - K * D * t ^ 2
  let g := fun t : ℝ => D * (1 - 2 * K * t - force t)
  have df : ∀ t ∈ Icc (-R) R, HasDerivAt f (g t) t := by
    intro t ht
    have idt := hasDerivAt_id' t
    convert ((hd t (abs_le.mpr ht)).add (idt.const_mul D)).sub
      ((idt.pow 2).const_mul (K * D)) using 1
    dsimp [g]
    ring
  have hR : 0 ≤ R := le_trans (abs_nonneg _) hu
  have hmin : f 0 ≤ f u := by
    rcases le_total 0 u with hu' | hu'
    · have hsub : Icc 0 R ⊆ Icc (-R) R := Icc_subset_Icc (neg_nonpos.mpr hR) le_rfl
      have hmono : MonotoneOn f (Icc 0 R) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc ..)
        · exact fun t ht => (df t (hsub ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (df t (hsub (interior_subset ht))).hasDerivWithinAt
        · intro t ht
          obtain ⟨ht₀, htR⟩ := interior_subset ht
          exact mul_nonneg hD.le (sub_nonneg.mpr (hp t ht₀ htR))
      exact hmono ⟨le_rfl, hR⟩ ⟨hu', (abs_le.mp hu).2⟩ hu'
    · have hsub : Icc (-R) 0 ⊆ Icc (-R) R := Icc_subset_Icc le_rfl hR
      have hanti : AntitoneOn f (Icc (-R) 0) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc ..)
        · exact fun t ht => (df t (hsub ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (df t (hsub (interior_subset ht))).hasDerivWithinAt
        · intro t ht
          obtain ⟨htR, ht₀⟩ := interior_subset ht
          apply mul_nonpos_of_nonneg_of_nonpos hD.le
          have h := hm (-t) (neg_nonneg.mpr ht₀) (neg_le.mp htR)
          rw [neg_neg] at h
          linarith
      exact hanti ⟨(abs_le.mp hu).1, hu'⟩ ⟨neg_nonpos.mpr hR, le_rfl⟩ hu'
  simp only [f, add_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hmin
  linarith

theorem contact_range {K t : ℝ} (hK : 2 ≤ K) (ht : t ≤ (4 * K)⁻¹) :
    t ≤ 1/8 ∧ 2 * K * t ≤ 1/2 := by
  have hK' : 0 < K := by linarith
  rw [← one_div, le_div_iff₀ (by positivity : 0 < 4*K)] at ht
  constructor
  · by_contra! h
    nlinarith
  · linarith

private theorem gauss_out {K a t : ℝ} (hK : 2 ≤ K) (ha : K + 1 ≤ a)
    (ht : 0 ≤ t) (ht' : t ≤ (4 * K)⁻¹) :
    (1 + t / 2) * exp (-a * (4*t + t^2)) ≤ 1 - 2*K*t := by
  obtain ⟨_, hb⟩ := contact_range hK ht'
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h : 1 + 4*a*t ≤ exp (a * (4*t + t^2)) :=
    le_trans (by nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg t)])
      (add_one_le_exp _)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 - 2*K*t))
  have ha' : 0 ≤ a := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ 4*a*t by positivity),
    mul_le_mul_of_nonneg_right ha ht, ht]

private theorem gauss_in {K a t : ℝ} (hK : 2 ≤ K) (ha : K + 1 ≤ a)
    (ht : 0 ≤ t) (ht' : t ≤ (4 * K)⁻¹) :
    1 + 2*K*t ≤ (1 + -t / 2) * exp (-a * (4 * -t + (-t)^2)) := by
  obtain ⟨hb, _⟩ := contact_range hK ht'
  have ha' : 0 ≤ a := by linarith
  have h : 1 + 3*a*t ≤ exp (-a * (4 * -t + (-t)^2)) :=
    le_trans (by nlinarith only [mul_nonneg ha' (show 0 ≤ t - t^2 by nlinarith)])
      (add_one_le_exp _)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + -t / 2 by linarith))
  nlinarith only [mul_le_mul_of_nonneg_right (show t ≤ 2/3 by linarith)
    (show 0 ≤ 3*a*t by positivity), mul_le_mul_of_nonneg_right ha ht, ht]

/-- The quadratic lower support at the first shell for the Gaussian family. -/
theorem gaussian_quad {K a u : ℝ} (hK : 2 ≤ K) (ha : K + 1 ≤ a)
    (hu : |u| ≤ (4 * K)⁻¹) :
    exp (-a * (2:ℝ)^2) - 4*a*exp (-4*a)*u + K*(4*a*exp (-4*a))*u^2 ≤
      exp (-a * (2+u)^2) := by
  have ha' : 0 < a := by linarith
  apply support_of_force (V := fun x : ℝ => exp (-a * x ^ 2))
    (force := fun t => (1 + t/2) * exp (-a * (4*t + t^2))) hK (by positivity) hu
  · intro t _
    convert (gaussian_deriv a (2+t)).comp t ((hasDerivAt_id' t).const_add 2) using 1
    · rfl
    change _ = -2 * a * (2+t) * exp (-a * (2+t)^2) * 1
    rw [show -a * (2+t)^2 = -4*a + -a * (4*t+t^2) by ring, exp_add]
    ring
  · exact fun _ => gauss_out hK ha
  · exact fun _ => gauss_in hK ha

private theorem riesz_out {K s t : ℝ} (hK : 2 ≤ K) (hs : 12*K ≤ s)
    (ht : 0 ≤ t) (ht' : t ≤ (4 * K)⁻¹) :
    (1 + t/2) ^ (-s-1) ≤ 1 - 2*K*t := by
  obtain ⟨_, hb⟩ := contact_range hK ht'
  have h : 1 + (s+1)*(t/2) ≤ (1+t/2) ^ (s+1) :=
    one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
  rw [show -s-1 = -(s+1) by ring, Real.rpow_neg (by positivity),
    inv_le_iff_one_le_mul₀ (by positivity)]
  have hs' : 0 ≤ s := by linarith
  have hp : 0 ≤ 1 - 2*K*t := by linarith
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ (s+1)*(t/2) by positivity)
  nlinarith only [hb', mul_le_mul_of_nonneg_left h hp,
    mul_le_mul_of_nonneg_right (show 8*K ≤ s+1 by linarith) ht]

private theorem riesz_in {K s t : ℝ} (hK : 2 ≤ K) (hs : 12*K ≤ s)
    (ht : 0 ≤ t) (ht' : t ≤ (4 * K)⁻¹) :
    1 + 2*K*t ≤ (1 + -t/2) ^ (-s-1) := by
  have hb := (contact_range hK ht').1
  have hv : 0 < 1 + -t/2 := by linarith
  have h : 1 + t/2 ≤ (1 + -t/2)⁻¹ := by
    rw [← one_div, le_div_iff₀ hv]
    nlinarith [sq_nonneg t]
  rw [show -s-1 = -(s+1) by ring, Real.rpow_neg hv.le, ← Real.inv_rpow hv.le]
  calc
    _ ≤ 1 + (s+1)*(t/2) := by
      nlinarith [mul_le_mul_of_nonneg_right (show 4*K ≤ s+1 by linarith) ht]
    _ ≤ (1 + t/2) ^ (s+1) := one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by linarith)

/-- The quadratic lower support at the first shell for inverse powers. -/
theorem riesz_quad {K s u : ℝ} (hK : 2 ≤ K) (hs : 12*K ≤ s)
    (hu : |u| ≤ (4 * K)⁻¹) :
    (2 : ℝ) ^ (-s) - s * (2 : ℝ) ^ (-s-1) * u + K * (s * (2 : ℝ) ^ (-s-1)) * u^2 ≤
      (2+u) ^ (-s) := by
  have hs' : 0 < s := by linarith
  apply support_of_force (V := fun x : ℝ => x ^ (-s))
    (force := fun t => (1 + t/2) ^ (-s-1)) hK (by positivity) hu
  · intro t ht
    have hb := (contact_range hK ht).1
    have ht' := neg_le_abs t
    have h : 0 < 2+t := by linarith
    convert (riesz_deriv s (2+t) h).comp t ((hasDerivAt_id' t).const_add 2) using 1
    · rfl
    change _ = -s * (2+t) ^ (-s-1) * 1
    rw [show 2+t = 2*(1+t/2) by ring,
      Real.mul_rpow (by norm_num) (by linarith : 0 ≤ 1 + t/2)]
    ring
  · exact fun _ => riesz_out hK hs
  · exact fun _ => riesz_in hK hs

end D4Steep


