-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Thermo
public import Mathlib.Order.Filter.ENNReal

/-! # Exact dilation laws for ball statistics

All counts and energies stay in the extended nonnegative reals. No
boundedness of the limiting density or limiting energy is required. -/

public section
noncomputable section
namespace D4Crystallization
open Real MeasureTheory Filter

private theorem scaled_ball {t : ℝ} (ht : 0 < t) (Λ : Set E4) (r : ℝ) :
    (fun x : E4 => t • x) '' Λ ∩ Metric.ball 0 (t*r) =
      (fun x : E4 => t • x) '' (Λ ∩ Metric.ball 0 r) := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at hy ⊢
    exact (mul_lt_mul_iff_right₀ ht).mp hy
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at hy ⊢
    exact mul_lt_mul_of_pos_left hy ht

theorem locallyFinite_dilate {t : ℝ} (ht : 0 < t) {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) :
    LocallyFiniteSet ((fun x : E4 => t • x) '' Λ) := by
  intro r
  have he := scaled_ball ht Λ (r/t)
  rw [mul_div_cancel₀ _ ht.ne'] at he
  rw [he]
  exact (hΛ _).image _

private theorem scaled_count {t : ℝ} (ht : 0 < t) (Λ : Set E4) (r : ℝ) :
    ballCount ((fun x : E4 => t • x) '' Λ) (t*r) = ballCount Λ r := by
  have hinj : Function.Injective (fun x : E4 => t • x) := fun _ _ => (smul_right_inj ht.ne').mp
  rw [ballCount, scaled_ball ht, hinj.encard_image, ballCount]

private theorem liminf_dilate {t : ℝ} (ht : 0 < t) (f : ℝ → ENNReal) :
    liminf (fun r : ℝ => f (t*r)) atTop = liminf f atTop := by
  change liminf (f ∘ (OrderIso.mulLeft₀ t ht)) atTop = _
  rw [liminf_comp, OrderIso.map_atTop]

theorem density_dilate {t : ℝ} (ht : 0 < t) (Λ : Set E4) :
    ENNReal.ofReal (t^4) * lowerDensity ((fun x : E4 => t • x) '' Λ) = lowerDensity Λ := by
  let X := (fun x : E4 => t • x) '' Λ
  let f := fun r : ℝ => ballCount X r / volume (Metric.ball (0 : E4) r)
  change ENNReal.ofReal (t^4) * liminf f atTop = _
  rw [← liminf_dilate ht f, ← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  apply liminf_congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have h0 : ENNReal.ofReal (t^4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hv : volume (Metric.ball (0 : E4) (t*r)) =
      ENNReal.ofReal (t^4) * volume (Metric.ball (0 : E4) r) := by
    rw [Measure.addHaar_ball volume _ (mul_pos ht hr).le,
      Measure.addHaar_ball volume _ hr.le, finrank_euclideanSpace_fin,
      mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  dsimp only [f,X]
  rw [scaled_count ht, hv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (.inl h0) (.inl ENNReal.ofReal_ne_top), mul_left_comm,
    ENNReal.mul_inv_cancel_left h0 ENNReal.ofReal_ne_top]

private def orderedPairs (A : Set E4) : Set (E4 × E4) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2}

private theorem pair_dilate {t : ℝ} (ht : 0 < t) (A : Set E4) :
    Set.BijOn (fun p : E4 × E4 => (t • p.1, t • p.2)) (orderedPairs A)
      (orderedPairs ((fun x : E4 => t • x) '' A)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
    exact ⟨⟨x,hx,rfl⟩, ⟨y,hy,rfl⟩, fun h => hxy ((smul_right_inj ht.ne').mp h)⟩
  · intro p _ q _ h
    exact Prod.ext ((smul_right_inj ht.ne').mp (congrArg Prod.fst h))
      ((smul_right_inj ht.ne').mp (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ ⟨⟨u,hu,hx⟩,⟨v,hv,hy⟩,hxy⟩
    change t • u = x at hx
    change t • v = y at hy
    subst x y
    exact ⟨(u,v), ⟨hu,hv, fun he => hxy (congrArg (fun z : E4 => t • z) he)⟩, rfl⟩

private theorem energy_ball_dilate {t : ℝ} (ht : 0 < t) (V : ℝ → ℝ) (Λ : Set E4) (r : ℝ) :
    ballEnergy V ((fun x : E4 => t • x) '' Λ) (t*r) = ballEnergy (fun d => V (t*d)) Λ r := by
  unfold ballEnergy
  rw [scaled_count ht]
  congr 1
  let A := Λ ∩ Metric.ball 0 r
  let B := (fun x : E4 => t • x) '' Λ ∩ Metric.ball 0 (t*r)
  have hb : Set.BijOn (fun p : E4 × E4 => (t • p.1,t • p.2)) (orderedPairs A)
      (orderedPairs B) := by
    unfold B
    rw [scaled_ball ht]
    exact pair_dilate ht A
  let e := hb.equiv _
  change (∑' p : orderedPairs B, ENNReal.ofReal (V ‖p.val.1-p.val.2‖)) =
    ∑' p : orderedPairs A, ENNReal.ofReal (V (t*‖p.val.1-p.val.2‖))
  rw [← e.tsum_eq]
  apply tsum_congr
  intro p
  change ENNReal.ofReal (V ‖t • p.val.1 - t • p.val.2‖) = _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]

theorem lowerEnergy_dilate {t : ℝ} (ht : 0 < t) (V : ℝ → ℝ) (Λ : Set E4) :
    lowerEnergy V ((fun x : E4 => t • x) '' Λ) = lowerEnergy (fun d => V (t*d)) Λ := by
  unfold lowerEnergy
  rw [← liminf_dilate ht (ballEnergy V _)]
  exact liminf_congr (Eventually.of_forall (energy_ball_dilate ht V Λ))

end D4Crystallization

