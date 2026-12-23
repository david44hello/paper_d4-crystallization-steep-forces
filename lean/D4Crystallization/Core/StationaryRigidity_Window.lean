-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.StationaryRigidity_Sites
public import D4Crystallization.Core.StationaryRigidity_Cells

/-!
# The window inequality for the points of a locally finite set in a cube
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical

theorem box_subset_ball (n : ℕ) : box n ⊆ Metric.ball 0 (2 * n + 1) := by
  intro x hx
  rw [mem_ball_zero_iff]
  have h := norm_le_two_mul x n (by positivity) fun i => abs_le.2 ⟨(hx i).1, (hx i).2.le⟩
  linarith

theorem mem_box_add {n : ℕ} {x y : E4} (hx : x ∈ box n) (h : ‖y - x‖ < 5 / 2) : y ∈ box (n + 3) := by
  intro i
  have h1 := (coord_abs_le (y - x) i).trans h.le
  rw [PiLp.sub_apply, abs_le] at h1
  have h2 := hx i
  push_cast
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The points of a cube that are far from its boundary see the same near points in the cube. -/
theorem defectCost_window {Λ : Set E4} {n : ℕ} {X : Finset E4} (hX : ∀ x, x ∈ X ↔ x ∈ Λ ∩ box (n + 3)) {x : E4}
    (hx : x ∈ box n) : defectCost (X : Set E4) x = defectCost Λ x := by
  have h : nearPoints (X : Set E4) x = nearPoints Λ x := by
    ext y
    simp only [nearPoints, Set.mem_setOf_eq, Finset.mem_coe, hX, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, mem_box_add hx h3⟩, h2, h3⟩
  unfold defectCost
  rw [h]

theorem unionVolume_le {n : ℕ} {X : Finset E4} (hX : ∀ x ∈ X, x ∈ box (n + 3)) : unionVolume X ≤ (2 * n + 9) ^ 4 := by
  have hs : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : (⋃ x ∈ X, Metric.ball x (√2)) ⊆ {x : E4 | ∀ i, -((n : ℝ) + 9 / 2) ≤ x i ∧ x i < (n : ℝ) + 9 / 2} := by
    refine Set.iUnion₂_subset fun x hx y hy i => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h2 := (coord_abs_le (y - x) i).trans hy.le
    rw [PiLp.sub_apply, abs_le] at h2
    have h3 := hX x hx i
    push_cast at h3
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h2 := measure_mono (μ := volume) h1
  rw [volume_cube_symm _ (by positivity)] at h2
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact le_of_eq (by ring)

theorem window_real {W : ℝ → ℝ} {P e κ : ℝ} (hκ : 0 < κ) (hP : 0 ≤ P) (hW : WindowCoercive W P e κ) {Λ : Set E4} {n : ℕ}
    {X Y : Finset E4} (hX : ∀ x, x ∈ X ↔ x ∈ Λ ∩ box (n + 3)) (hY : ∀ x, x ∈ Y ↔ x ∈ Λ ∩ box n) :
    (e + 8 * P) * X.card + κ * ∑ x ∈ Y, defectCost Λ x ≤ pairEnergy W X + P * (2 * n + 9) ^ 4 := by
  have h1 := hW X
  have hYX : Y ⊆ X := by
    intro x hx
    have h2 := (hY x).1 hx
    exact (hX x).2 ⟨h2.1, mem_box_add h2.2 (by simp)⟩
  have h2 : ∑ x ∈ Y, defectCost Λ x ≤ ∑ x ∈ X, defectCost (X : Set E4) x := by
    calc ∑ x ∈ Y, defectCost Λ x = ∑ x ∈ Y, defectCost (X : Set E4) x :=
          Finset.sum_congr rfl fun x hx => (defectCost_window hX ((hY x).1 hx).2).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hYX fun x _ _ => siteDefect_nonneg _ x
  have h3 := mul_le_mul_of_nonneg_left h2 hκ.le
  have h4 := mul_le_mul_of_nonneg_left (unionVolume_le fun x hx => ((hX x).1 hx).2) hP
  linarith

/-- The energy of the points in the cube with each other is at most their energy with all points. -/
theorem ofReal_pairEnergy_le {W : ℝ → ℝ} (hpos : ∀ r, 0 < r → 0 ≤ W r) {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) {X : Finset E4}
    (hX : ∀ x ∈ X, x ∈ Λ) : ENNReal.ofReal (pairEnergy W X) ≤ ∑ x ∈ X, energyAt W (countOn Λ, x) := by
  have h0 : ∀ x ∈ X, ∀ y ∈ X.erase x, 0 ≤ W ‖x - y‖ := fun x _ y hy =>
    hpos _ (norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hy).symm))
  rw [pairEnergy, ENNReal.ofReal_sum_of_nonneg fun x hx => Finset.sum_nonneg (h0 x hx)]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (h0 x hx), energyAt, siteSumOf_countOn _ hΛ,
    tsum_subtype Λ fun y => pairWeight W (y - x)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y hy => ?_)) (ENNReal.sum_le_tsum (X.erase x))
  rw [Set.indicator_of_mem (hX y (Finset.mem_of_mem_erase hy)), pairWeight,
    if_neg (sub_ne_zero.2 (Finset.ne_of_mem_erase hy)), norm_sub_rev]

/-- The window inequality in the form in which its expectation is taken. -/
theorem window_total {W : ℝ → ℝ} {P e κ : ℝ} (hκ : 0 < κ) (hP : 0 ≤ P) (he : 0 ≤ e) (hW : WindowCoercive W P e κ)
    (hpos : ∀ r, 0 < r → 0 ≤ W r) {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) (n : ℕ) :
    ENNReal.ofReal (e + 8 * P) * siteTotal (fun _ => 1) (box (n + 3)) Λ + ENNReal.ofReal κ * siteTotal defectAt (box n) Λ ≤
      siteTotal (energyAt W) (box (n + 3)) Λ + ENNReal.ofReal (P * (2 * n + 9) ^ 4) := by
  have hfX := hΛ.finite_inter (box_subset_ball (n + 3))
  have hfY := hΛ.finite_inter (box_subset_ball n)
  rw [siteTotal_eq_sum _ hΛ (measurableSet_box _) hfX, siteTotal_eq_sum _ hΛ (measurableSet_box _) hfY,
    siteTotal_eq_sum _ hΛ (measurableSet_box _) hfX]
  have h1 := window_real hκ hP hW (Λ := Λ) (n := n) (fun x => hfX.mem_toFinset) fun x => hfY.mem_toFinset
  have h2 := ofReal_pairEnergy_le hpos hΛ (X := hfX.toFinset) fun x hx => (hfX.mem_toFinset.1 hx).1
  have hd : ∑ x ∈ hfY.toFinset, defectAt (countOn Λ, x) = ENNReal.ofReal (∑ x ∈ hfY.toFinset, defectCost Λ x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => siteDefect_nonneg Λ x]
    exact Finset.sum_congr rfl fun x _ => defectAt_countOn hΛ x
  have hc : ∑ x ∈ hfX.toFinset, (1 : ℝ≥0∞) = ENNReal.ofReal (hfX.toFinset.card : ℝ) := by
    simp
  rw [hd, hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ.le,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hκ.le (Finset.sum_nonneg fun x _ => siteDefect_nonneg Λ x))]
  exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans (add_le_add_left h2 _))

end D4Crystallization
