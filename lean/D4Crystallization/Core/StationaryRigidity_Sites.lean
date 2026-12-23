-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.StationaryRigidity_Law
public import D4Crystallization.Core.DefectCost

/-!
# The energy and the defect cost of a site as measurable functions

Sums over the other points of a configuration are integrals against its counting measure. So the energy and the defect cost
of a point are measurable functions of the configuration and the point, and they do not change under translations.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Classical

/-- The sum of `q (y - x)` over the points `y` of a configuration. -/
def siteSumOf (q : E4 → ℝ≥0∞) (p : Measure E4 × E4) : ℝ≥0∞ := ∫⁻ y, q (y - p.2) ∂gridKernel p.1

theorem measurable_siteSumOf {q : E4 → ℝ≥0∞} (hq : Measurable q) : Measurable (siteSumOf q) := by
  have h1 : Measurable fun r : (Measure E4 × E4) × E4 => q (r.2 - r.1.2) :=
    hq.comp (measurable_snd.sub (measurable_snd.comp measurable_fst))
  have h2 := h1.lintegral_kernel_prod_right' (κ := Kernel.prodMkRight E4 gridKernel)
  exact h2

theorem siteSumOf_countOn (q : E4 → ℝ≥0∞) {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) (x : E4) :
    siteSumOf q (countOn Λ, x) = ∑' y : Λ, q ((y : E4) - x) := by
  rw [siteSumOf, gridKernel_eq hΛ.gridFinite, lintegral_countOn _ hΛ.measurableSet]

theorem equivariant_siteSumOf (q : E4 → ℝ≥0∞) : Equivariant (siteSumOf q) := by
  intro Λ hΛ t x
  have hinj : Function.Injective fun x : E4 => x + t := add_left_injective t
  rw [siteSumOf_countOn q (hΛ.image_add t), siteSumOf_countOn q hΛ,
    ← (Equiv.Set.image _ Λ hinj).tsum_eq]
  refine tsum_congr fun y => ?_
  simp [Equiv.Set.image_apply]

theorem siteTotal_eq_sum (g : Measure E4 × E4 → ℝ≥0∞) {Λ B : Set E4} (hΛ : LocallyFiniteSet Λ) (hB : MeasurableSet B)
    (hf : (Λ ∩ B).Finite) : siteTotal g B Λ = ∑ x ∈ hf.toFinset, g (countOn Λ, x) := by
  rw [siteTotal, setLIntegral_countOn Λ hΛ.measurableSet hB, tsum_subtype (Λ ∩ B) fun x => g (countOn Λ, x),
    tsum_eq_sum (s := hf.toFinset)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.indicator_of_mem (hf.mem_toFinset.1 hx)]
  · intro x hx
    rw [Set.indicator_of_notMem fun h => hx (hf.mem_toFinset.2 h)]

/-! ## The energy of a site -/

/-- The energy of a displacement. -/
def pairWeight (W : ℝ → ℝ) (v : E4) : ℝ≥0∞ := if v = 0 then 0 else ENNReal.ofReal (W ‖v‖)

theorem measurable_pairWeight {W : ℝ → ℝ} (hW : ContinuousOn W (Set.Ioi 0)) : Measurable (pairWeight W) := by
  have h1 : Measurable fun r : ℝ => if r ∈ Set.Ioi (0 : ℝ) then W r else 0 :=
    ContinuousOn.measurable_piecewise hW continuousOn_const measurableSet_Ioi
  have h2 : pairWeight W = fun v => if v = 0 then 0 else ENNReal.ofReal ((fun r : ℝ => if r ∈ Set.Ioi (0 : ℝ) then W r else 0) ‖v‖) := by
    funext v
    by_cases hv : v = 0
    · simp [pairWeight, hv]
    · simp [pairWeight, hv]
  rw [h2]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (h1.comp measurable_norm).ennreal_ofReal

/-- The energy of a site. -/
def energyAt (W : ℝ → ℝ) : Measure E4 × E4 → ℝ≥0∞ := siteSumOf (pairWeight W)

theorem energyAt_countOn (W : ℝ → ℝ) {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) (x : E4) :
    energyAt W (countOn Λ, x) = ∑' y : {y : E4 // y ∈ Λ ∧ y ≠ x}, ENNReal.ofReal (W ‖(y : E4) - x‖) := by
  rw [energyAt, siteSumOf_countOn _ hΛ, tsum_subtype Λ fun y => pairWeight W (y - x)]
  have h1 := tsum_subtype {y : E4 | y ∈ Λ ∧ y ≠ x} fun y => ENNReal.ofReal (W ‖y - x‖)
  refine Eq.trans (tsum_congr fun y => ?_) h1.symm
  by_cases hy : y ∈ Λ <;> by_cases hyx : y = x <;> simp [Set.indicator, hy, hyx, pairWeight, sub_eq_zero]

/-! ## The defect cost of a site -/

/-- The displacements that count for the defect cost. -/
def nearDisp : Set E4 := {v | v ≠ 0 ∧ ‖v‖ < 5 / 2}

theorem measurableSet_nearDisp : MeasurableSet nearDisp :=
  (measurableSet_singleton (0 : E4)).compl.inter (measurableSet_lt measurable_norm measurable_const)

theorem nearPoints_finite {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) (x : E4) : (nearPoints Λ x).Finite := by
  refine (hΛ (‖x‖ + 5 / 2)).subset fun y hy => ⟨hy.1, ?_⟩
  rw [mem_ball_zero_iff]
  have h1 := norm_add_le (y - x) x
  rw [sub_add_cancel] at h1
  linarith [hy.2.2]

theorem siteSumOf_near (u : E4 → ℝ≥0∞) {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) (x : E4) :
    siteSumOf (nearDisp.indicator u) (countOn Λ, x) = ∑ y ∈ (nearPoints_finite hΛ x).toFinset, u (y - x) := by
  rw [siteSumOf_countOn _ hΛ, tsum_subtype Λ fun y => nearDisp.indicator u (y - x),
    tsum_eq_sum (s := (nearPoints_finite hΛ x).toFinset)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have h1 := (nearPoints_finite hΛ x).mem_toFinset.1 hy
    rw [Set.indicator_of_mem h1.1, Set.indicator_of_mem (show y - x ∈ nearDisp from ⟨sub_ne_zero.2 h1.2.1, h1.2.2⟩)]
  · intro y hy
    by_cases h1 : y ∈ Λ
    · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem]
      rintro ⟨h2, h3⟩
      exact hy ((nearPoints_finite hΛ x).mem_toFinset.2 ⟨h1, sub_ne_zero.1 h2, h3⟩)
    · rw [Set.indicator_of_notMem h1]

/-- The defect cost as a function on measures and points. -/
def defectAt (p : Measure E4 × E4) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (|(siteSumOf (nearDisp.indicator fun _ => 1) p).toReal - 24| +
    (siteSumOf (nearDisp.indicator fun v => ENNReal.ofReal ((‖v‖ - 2) ^ 2)) p).toReal))

theorem measurable_defectAt : Measurable defectAt := by
  have h1 := (measurable_siteSumOf (measurable_const.indicator (measurableSet_nearDisp) :
    Measurable (nearDisp.indicator fun _ : E4 => (1 : ℝ≥0∞)))).ennreal_toReal
  have h2 : Measurable fun v : E4 => ENNReal.ofReal ((‖v‖ - 2) ^ 2) :=
    ((measurable_norm.sub_const 2).pow_const 2).ennreal_ofReal
  have h3 := (measurable_siteSumOf (h2.indicator measurableSet_nearDisp)).ennreal_toReal
  exact (measurable_const.min ((continuous_abs.measurable.comp (h1.sub_const 24)).add h3)).ennreal_ofReal

theorem equivariant_defectAt : Equivariant defectAt := by
  intro Λ hΛ t x
  rw [defectAt, defectAt, equivariant_siteSumOf _ Λ hΛ t x, equivariant_siteSumOf _ Λ hΛ t x]

theorem defectAt_countOn {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) (x : E4) :
    defectAt (countOn Λ, x) = ENNReal.ofReal (defectCost Λ x) := by
  have hf := nearPoints_finite hΛ x
  rw [defectAt, siteSumOf_near _ hΛ, siteSumOf_near _ hΛ, defectCost]
  congr 3
  · rw [Set.ncard_eq_toFinset_card _ hf]
    simp
  · rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, tsum_subtype (nearPoints Λ x) fun y => (‖y - x‖ - 2) ^ 2,
      tsum_eq_sum (s := hf.toFinset)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Set.indicator_of_mem (hf.mem_toFinset.1 hy), ENNReal.toReal_ofReal (sq_nonneg _)]
    · intro y hy
      rw [Set.indicator_of_notMem fun h => hy (hf.mem_toFinset.2 h)]

theorem siteDefect_nonneg (Λ : Set E4) (x : E4) : 0 ≤ defectCost Λ x :=
  le_min zero_le_one (add_nonneg (abs_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))

/-! ## The constant function one -/

theorem equivariant_one : Equivariant fun _ => 1 := fun _ _ _ _ => rfl

theorem siteTotal_one {Λ B : Set E4} (hΛ : LocallyFiniteSet Λ) (hB : MeasurableSet B) :
    siteTotal (fun _ => 1) B Λ = (pointCount Λ B : ℝ≥0∞) := by
  rw [siteTotal, setLIntegral_one, countOn_apply Λ hB hΛ.measurableSet]

end D4Crystallization
