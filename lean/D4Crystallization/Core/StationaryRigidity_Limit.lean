-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.StationaryRigidity_Window

/-!
# The expected window inequality and its limit for large cubes
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical Topology

/-! ## Two limits -/

theorem tendsto_side (c : ℝ) : Tendsto (fun n : ℕ => (1 + c / (n : ℝ)) ^ 4) atTop (𝓝 1) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat c).const_add 1).pow 4
  simpa using h

theorem side_eq (c : ℝ) {n : ℕ} (hn : 1 ≤ n) : (2 * (n : ℝ) + 2 * c) ^ 4 = (2 * n) ^ 4 * (1 + c / (n : ℝ)) ^ 4 := by
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [← mul_pow]
  congr 1
  field_simp

/-- Division of the expected window inequality by the volume of the cube. -/
theorem limit_window {a κ d E P : ℝ}
    (h : ∀ n : ℕ, a * ((2 * n + 6) ^ 4 * (1 / 8)) + κ * ((2 * n) ^ 4 * d) ≤ (2 * n + 6) ^ 4 * E + P * (2 * n + 9) ^ 4) :
    a / 8 + κ * d ≤ E + P := by
  have h1 : Tendsto (fun n : ℕ => a / 8 * (1 + 3 / (n : ℝ)) ^ 4 + κ * d) atTop (𝓝 (a / 8 * 1 + κ * d)) :=
    ((tendsto_side 3).const_mul _).add_const _
  have h2 : Tendsto (fun n : ℕ => E * (1 + 3 / (n : ℝ)) ^ 4 + P * (1 + 9 / 2 / (n : ℝ)) ^ 4) atTop (𝓝 (E * 1 + P * 1)) :=
    ((tendsto_side 3).const_mul _).add ((tendsto_side (9 / 2)).const_mul _)
  have h3 := le_of_tendsto_of_tendsto h1 h2 ?_
  · linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h4 := h n
    have h5 := side_eq 3 hn
    have h6 := side_eq (9 / 2) hn
    have h7 : (0 : ℝ) < (2 * n) ^ 4 := by positivity
    rw [show (2 : ℝ) * 3 = 6 by norm_num] at h5
    rw [show (2 : ℝ) * (9 / 2) = 9 by norm_num] at h6
    rw [h5, h6] at h4
    refine le_of_mul_le_mul_left ?_ h7
    linarith

theorem limit_count {p : ℝ} (h : ∀ n : ℕ, (2 * (n : ℝ)) ^ 4 * (1 / 8) ≤ (2 * n + 8) ^ 4 / 8 * p) : 1 ≤ p := by
  have h2 : Tendsto (fun n : ℕ => p * (1 + 4 / (n : ℝ)) ^ 4) atTop (𝓝 (p * 1)) := (tendsto_side 4).const_mul _
  have h3 := ge_of_tendsto h2 (b := 1) ?_
  · linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h4 := h n
    have h5 := side_eq 4 hn
    have h7 : (0 : ℝ) < (2 * n) ^ 4 := by positivity
    rw [show (2 : ℝ) * 4 = 8 by norm_num] at h5
    rw [h5] at h4
    refine le_of_mul_le_mul_left ?_ h7
    linarith

/-! ## Expectations -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Ω → Set E4}

theorem measurableSet_unitCell : MeasurableSet unitCell := cell_zero ▸ measurableSet_cell 0

theorem IsStationaryProcess.intensity_eq (h : IsStationaryProcess μ Φ) :
    intensity μ Φ = ∫⁻ ω, siteTotal (fun _ => 1) unitCell (Φ ω) ∂μ :=
  lintegral_congr fun ω => (siteTotal_one (h.locallyFinite ω) measurableSet_unitCell).symm

theorem IsStationaryProcess.palmEnergy_eq (h : IsStationaryProcess μ Φ) (W : ℝ → ℝ) :
    palmEnergy W μ Φ = (∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ) / intensity μ Φ := by
  rw [palmEnergy]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [siteTotal, setLIntegral_countOn _ (h.locallyFinite ω).measurableSet measurableSet_unitCell]
  exact tsum_congr fun x => (energyAt_countOn W (h.locallyFinite ω) x).symm

theorem side_ofReal (n : ℕ) : (2 * (n : ℝ≥0∞)) ^ 4 = ENNReal.ofReal ((2 * n) ^ 4) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
  norm_num

theorem eighth_ofReal : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- The expected number of points in the cube of side `2n`. -/
theorem IsStationaryProcess.count_box [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ) (hi : intensity μ Φ = 1 / 8) (n : ℕ) :
    ∫⁻ ω, siteTotal (fun _ => 1) (box n) (Φ ω) ∂μ = ENNReal.ofReal ((2 * n) ^ 4 * (1 / 8)) := by
  rw [h.lintegral_box measurable_const equivariant_one, ← h.intensity_eq, hi, side_ofReal, eighth_ofReal,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The expectation of the window inequality. -/
theorem IsStationaryProcess.expected_window [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ) (hi : intensity μ Φ = 1 / 8)
    {W : ℝ → ℝ} {P e κ : ℝ} (hκ : 0 < κ) (hP : 0 ≤ P) (he : 0 ≤ e) (hW : WindowCoercive W P e κ)
    (hpos : ∀ r, 0 < r → 0 ≤ W r) (hcont : ContinuousOn W (Set.Ioi 0)) (n : ℕ) :
    ENNReal.ofReal ((e + 8 * P) * ((2 * n + 6) ^ 4 * (1 / 8))) +
        ENNReal.ofReal (κ * (2 * n) ^ 4) * ∫⁻ ω, siteTotal defectAt unitCell (Φ ω) ∂μ ≤
      ENNReal.ofReal ((2 * n + 6) ^ 4) * ∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ +
        ENNReal.ofReal (P * (2 * n + 9) ^ 4) := by
  have hme : Measurable (energyAt W) := measurable_siteSumOf (measurable_pairWeight hcont)
  have h6 : (2 * ((n + 3 : ℕ) : ℝ)) = 2 * n + 6 := by push_cast; ring
  have h1 := lintegral_mono (μ := μ) fun ω => window_total hκ hP he hW hpos (h.locallyFinite ω) n
  rw [lintegral_add_left ((h.measurable_siteTotal measurable_const (measurableSet_box _)).const_mul _),
    lintegral_add_left (h.measurable_siteTotal hme (measurableSet_box _)),
    lintegral_const_mul _ (h.measurable_siteTotal measurable_const (measurableSet_box _)),
    lintegral_const_mul _ (h.measurable_siteTotal measurable_defectAt (measurableSet_box _)),
    h.count_box hi, h.lintegral_box measurable_defectAt equivariant_defectAt,
    h.lintegral_box hme (equivariant_siteSumOf _), side_ofReal, side_ofReal, h6, lintegral_const, measure_univ, mul_one] at h1
  rw [ENNReal.ofReal_mul (show 0 ≤ e + 8 * P by positivity), ENNReal.ofReal_mul hκ.le, mul_assoc (ENNReal.ofReal κ)]
  exact h1

/-- The limit of the expected window inequality: the energy pays for the expected defect cost. -/
theorem IsStationaryProcess.limit_energy [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ) (hi : intensity μ Φ = 1 / 8)
    {W : ℝ → ℝ} {P e κ : ℝ} (hκ : 0 < κ) (hP : 0 ≤ P) (he : 0 ≤ e) (hW : WindowCoercive W P e κ)
    (hpos : ∀ r, 0 < r → 0 ≤ W r) (hcont : ContinuousOn W (Set.Ioi 0))
    (hE : ∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ ≠ ∞) :
    ∫⁻ ω, siteTotal defectAt unitCell (Φ ω) ∂μ ≠ ∞ ∧
      e / 8 + κ * (∫⁻ ω, siteTotal defectAt unitCell (Φ ω) ∂μ).toReal ≤
        (∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ).toReal := by
  have h1 := h.expected_window hi hκ hP he hW hpos hcont
  generalize ∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ = E at *
  generalize ∫⁻ ω, siteTotal defectAt unitCell (Φ ω) ∂μ = D at *
  have hD : D ≠ ∞ := by
    intro hD
    have h2 := h1 1
    rw [hD, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity), add_top, top_le_iff] at h2
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE, ENNReal.ofReal_ne_top⟩ h2
  refine ⟨hD, ?_⟩
  have h3 := limit_window (a := e + 8 * P) (κ := κ) (d := D.toReal) (E := E.toReal) (P := P) fun n => ?_
  · linarith
  · have h2 := h1 n
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith

/-- If the expected defect cost in the unit cube is zero, then almost surely no point has a defect cost. -/
theorem IsStationaryProcess.ae_defectCost [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ)
    (hD : ∫⁻ ω, siteTotal defectAt unitCell (Φ ω) ∂μ = 0) : ∀ᵐ ω ∂μ, ∀ x ∈ Φ ω, defectCost (Φ ω) x = 0 := by
  have h1 : ∀ z, ∀ᵐ ω ∂μ, siteTotal defectAt (cell z) (Φ ω) = 0 := by
    intro z
    have h2 := h.lintegral_cell measurable_defectAt equivariant_defectAt z
    rw [hD, lintegral_eq_zero_iff (h.measurable_siteTotal measurable_defectAt (measurableSet_cell z))] at h2
    exact h2
  filter_upwards [ae_all_iff.2 h1] with ω hω x hx
  obtain ⟨z, hz⟩ : ∃ z, x ∈ cell z := Set.mem_iUnion.1 (iUnion_cell ▸ Set.mem_univ x)
  have h3 := hω z
  rw [siteTotal, setLIntegral_countOn _ (h.locallyFinite ω).measurableSet (measurableSet_cell z), ENNReal.tsum_eq_zero] at h3
  have h4 := h3 ⟨x, hx, hz⟩
  rw [defectAt_countOn (h.locallyFinite ω), ENNReal.ofReal_eq_zero] at h4
  exact le_antisymm h4 (siteDefect_nonneg _ _)

/-- A process of intensity `1/8` that is a rigid motion of `H` where it is not empty is almost surely not empty. -/
theorem IsStationaryProcess.ae_nonempty [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ) (hi : intensity μ Φ = 1 / 8)
    (hr : ∀ᵐ ω ∂μ, (Φ ω).Nonempty → ∃ f : E4 ≃ᵢ E4, Φ ω = f '' H) : ∀ᵐ ω ∂μ, (Φ ω).Nonempty := by
  have hS : MeasurableSet {ω | pointCount (Φ ω) Set.univ ≠ 0} :=
    (h.measurable_count _ MeasurableSet.univ (measurableSet_singleton 0)).compl
  have hmem : ∀ ω, ω ∈ {ω | pointCount (Φ ω) Set.univ ≠ 0} ↔ (Φ ω).Nonempty := fun ω => by
    simp [pointCount, Set.nonempty_iff_ne_empty]
  have h1 : ∀ n : ℕ, ∀ᵐ ω ∂μ, siteTotal (fun _ => 1) (box n) (Φ ω) ≤
      {ω | pointCount (Φ ω) Set.univ ≠ 0}.indicator (fun _ => ENNReal.ofReal ((2 * n + 8) ^ 4 / 8)) ω := by
    intro n
    filter_upwards [hr] with ω hω
    have hf := (h.locallyFinite ω).finite_inter (box_subset_ball n)
    rw [siteTotal_eq_sum _ (h.locallyFinite ω) (measurableSet_box n) hf]
    by_cases hne : (Φ ω).Nonempty
    · rw [Set.indicator_of_mem ((hmem ω).2 hne)]
      obtain ⟨f, hf'⟩ := hω hne
      have h2 := card_motion_le f n hf.toFinset fun p hp => by
        have h3 := hf.mem_toFinset.1 hp
        exact ⟨hf' ▸ h3.1, h3.2⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [Finset.sum_eq_zero]
      · exact zero_le
      · intro x hx
        exact absurd ⟨x, (hf.mem_toFinset.1 hx).1⟩ hne
  have h2 : ∀ n : ℕ, (2 * (n : ℝ)) ^ 4 * (1 / 8) ≤ (2 * n + 8) ^ 4 / 8 * (μ {ω | pointCount (Φ ω) Set.univ ≠ 0}).toReal := by
    intro n
    have h3 := lintegral_mono_ae (h1 n)
    rw [h.count_box hi, lintegral_indicator_const hS, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    exact h3
  have h4 := limit_count h2
  have h5 : μ {ω | pointCount (Φ ω) Set.univ ≠ 0} = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | pointCount (Φ ω) Set.univ ≠ 0}), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h4
  have h6 := (prob_compl_eq_zero_iff hS).2 h5
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h6] with ω hω
  exact (hmem ω).1 (not_not.1 hω)

end Process

end D4Crystallization
