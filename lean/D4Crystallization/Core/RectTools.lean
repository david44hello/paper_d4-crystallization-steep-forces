-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Tactic
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Rectifiable sets: measures of Lipschitz images, and a packing count
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem lipschitzOn_of_norm {n m : ℕ} {f : En n → En m} {S : Set (En n)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x - y‖) : LipschitzOnWith C.toNNReal f S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC]
  exact h x hx y hy

theorem hausdorff_eq_volume : (μHE[4] : Measure E4) = volume := EuclideanSpace.euclideanHausdorffMeasure_eq_volume 4

/-- A Lipschitz map with constant `C` multiplies the 4-dimensional measure by at most `C⁴`. -/
theorem hausdorff_image_le {n m : ℕ} {f : En n → En m} {S : Set (En n)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x - y‖) :
    (μHE[4] : Measure (En m)) (f '' S) ≤ ENNReal.ofReal (C ^ 4) * (μHE[4] : Measure (En n)) S := by
  have h1 := (lipschitzOn_of_norm hC h).hausdorffMeasure_image_le (d := ((4 : ℕ) : ℝ)) (by positivity)
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
  gcongr
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow hC]
  rfl

/-- Linear equivalences multiply the volume by the determinant. -/
theorem volume_linear_image (M : E4 ≃L[ℝ] E4) (S : Set E4) :
    volume (M '' S) = ENNReal.ofReal |LinearMap.det (M : E4 →ₗ[ℝ] E4)| * volume S :=
  Measure.addHaar_image_continuousLinearEquiv volume M S

/-- Disjoint balls of radius `a` about finitely many points in a set of finite volume. -/
theorem packing_count {ι : Type*} (X : Finset ι) (p : ι → E4) (a : ℝ) (ha : 0 < a) (U : Set E4) (hU : volume U ≠ ⊤)
    (hsep : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 * a ≤ ‖p i - p j‖) (hsub : ∀ i ∈ X, Metric.ball (p i) a ⊆ U) :
    X.card * (a ^ 4 * (volume (Metric.ball (0 : E4) 1)).toReal) ≤ (volume U).toReal := by
  have hball (i : ι) : volume (Metric.ball (p i) a) = ENNReal.ofReal (a ^ 4) * volume (Metric.ball (0 : E4) 1) := by
    rw [Measure.addHaar_ball volume _ ha.le, finrank_euclideanSpace_fin]
  have hdisj : (X : Set ι).PairwiseDisjoint fun i => Metric.ball (p i) a := by
    intro i hi j hj hij
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [hsep i hi j hj hij]
  have h1 : volume (⋃ i ∈ X, Metric.ball (p i) a) ≤ volume U := measure_mono (Set.iUnion₂_subset hsub)
  rw [measure_biUnion_finset hdisj fun i _ => measurableSet_ball, Finset.sum_congr rfl fun i _ => hball i,
    Finset.sum_const, nsmul_eq_mul] at h1
  have h2 := ENNReal.toReal_mono hU h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h2

end D4Crystallization
