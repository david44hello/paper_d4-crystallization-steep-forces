-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.DefectCost
public import D4Crystallization.Core.StationaryRigidity_Limit

/-!
# Stationary point processes of least energy
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- Theorem 1.3 (3) for every positive potential with a window inequality. -/
theorem stationary_of_windowCoercive (hLi : LiLocalCount) (W : ℝ → ℝ) (P e κ : ℝ) (hκ : 0 < κ) (hP : 0 ≤ P)
    (hW : WindowCoercive W P e κ) (hpos : ∀ r, 0 < r → 0 ≤ W r) (hcont : ContinuousOn W (Set.Ioi 0)) (he : 0 ≤ e) :
    IsStationaryRigid W (1 / 8) (ENNReal.ofReal e) H := by
  intro Ω _ μ _ Φ h hi
  have hpalm : palmEnergy W μ Φ = (∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ) * 8 := by
    rw [h.palmEnergy_eq W, hi, ENNReal.div_eq_inv_mul, one_div, inv_inv, mul_comm]
  rw [hpalm]
  by_cases hE : ∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ = ∞
  · rw [hE, ENNReal.top_mul (by norm_num)]
    exact ⟨le_top, fun h1 => absurd h1.symm ENNReal.ofReal_ne_top⟩
  · obtain ⟨hD, h1⟩ := h.limit_energy hi hκ hP he hW hpos hcont hE
    have h2 : (∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ) * 8 =
        ENNReal.ofReal ((∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ).toReal * 8) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hE]
      norm_num
    have hD0 := mul_nonneg hκ.le (ENNReal.toReal_nonneg (a := ∫⁻ ω, siteTotal defectAt unitCell (Φ ω) ∂μ))
    refine ⟨?_, fun heq => ?_⟩
    · rw [h2]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [h2, ENNReal.ofReal_eq_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (by norm_num)) he] at heq
      have h3 : κ * (∫⁻ ω, siteTotal defectAt unitCell (Φ ω) ∂μ).toReal = 0 := le_antisymm (by linarith) hD0
      have h4 := (ENNReal.toReal_eq_zero_iff _).1 ((mul_eq_zero.1 h3).resolve_left hκ.ne')
      have h5 := h.ae_defectCost (h4.resolve_right hD)
      have h6 : ∀ᵐ ω ∂μ, (Φ ω).Nonempty → ∃ f : E4 ≃ᵢ E4, Φ ω = f '' H :=
        h5.mono fun ω hω hne => rigid_of_no_defect hLi (Φ ω) (h.locallyFinite ω) hne hω
      filter_upwards [h6, h.ae_nonempty hi h6] with ω h7 h8
      exact h7 h8

end D4Crystallization
