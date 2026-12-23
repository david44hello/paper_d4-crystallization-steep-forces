-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.PeriodicDensity

/-!
# Periodic sets of least energy
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- Period average: a periodic set has energy per particle at least `e` if it has density `1/8` or if there is no pressure, and with
equality it is a rigid motion of `H`. -/
theorem periodic_of_windowCoercive (hLi : LiLocalCount) (W : ℝ → ℝ) (P e κ : ℝ) (hκ : 0 < κ) (hP : 0 ≤ P)
    (hW : WindowCoercive W P e κ) (hd : LatticeDecay W) (Λ : Set E4) (b : Module.Basis (Fin 4) ℝ E4) (F : Finset E4)
    (hΛ : IsPeriodicWith Λ b F) (hdens : P = 0 ∨ lowerDensity Λ = 1 / 8) :
    (∀ a ∈ F, Summable fun y : {y : E4 // y ∈ Λ ∧ y ≠ a} => |W ‖(y : E4) - a‖|) ∧ e ≤ periodEnergy W Λ F ∧
      (periodEnergy W Λ F = e → ∃ f : E4 ≃ᵢ E4, Λ = f '' H) := by
  have hN : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 hΛ.nonempty
  have hV := cellVol_pos b
  have hpress : P * (cellVol b - 8 * F.card) = 0 := by
    rcases hdens with h | h
    · rw [h, zero_mul]
    · have h1 := (density_periodic b hΛ).liminf_eq
      rw [lowerDensity] at h
      rw [h] at h1
      have h2 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [h2, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by positivity), div_eq_div_iff (by norm_num) hV.ne'] at h1
      have h3 : cellVol b - 8 * F.card = 0 := by linarith
      rw [h3, mul_zero]
  have hmain := periodic_window b hP hκ.le hW hd hΛ
  change _ ≤ _ + P * (cellVol b - 8 * F.card) at hmain
  rw [hpress, add_zero] at hmain
  have hcost : 0 ≤ ∑ a ∈ F, defectCost Λ a := Finset.sum_nonneg fun a _ => defectCost_nonneg _ _
  refine ⟨fun a _ => (tsum_periodic b hd hΛ a).1, ?_, fun he => ?_⟩
  · have h1 : 0 ≤ κ * ∑ a ∈ F, defectCost Λ a := mul_nonneg hκ.le hcost
    have h2 : e * F.card ≤ periodEnergy W Λ F * F.card := by linarith
    exact le_of_mul_le_mul_right h2 hN
  · have h1 : κ * ∑ a ∈ F, defectCost Λ a ≤ 0 := by
      rw [he] at hmain
      linarith
    have h2 : ∑ a ∈ F, defectCost Λ a = 0 := by
      refine le_antisymm ?_ hcost
      by_contra h
      exact absurd h1 (not_le.2 (mul_pos hκ (not_le.1 h)))
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => defectCost_nonneg Λ a).1 h2
    obtain ⟨a₀, ha₀⟩ := hΛ.nonempty
    refine rigid_of_no_defect hLi Λ (fun ρ => ?_) ⟨a₀, (mem_periodic b hΛ _).2 ⟨a₀, ha₀, 0, by simp [per]⟩⟩ fun x hx => ?_
    · rw [← coe_ballPts b hΛ]
      exact Finset.finite_toSet _
    · obtain ⟨a, ha, n, rfl⟩ := (mem_periodic b hΛ x).1 hx
      rw [← h3 a ha]
      refine defectCost_translate fun d _ => ?_
      constructor
      · intro h
        obtain ⟨a', ha', n', he'⟩ := (mem_periodic b hΛ _).1 h
        refine (mem_periodic b hΛ _).2 ⟨a', ha', n' - n, ?_⟩
        rw [per_sub, ← add_sub_assoc, ← he']
        abel
      · intro h
        obtain ⟨a', ha', n', he'⟩ := (mem_periodic b hΛ _).1 h
        refine (mem_periodic b hΛ _).2 ⟨a', ha', n' + n, ?_⟩
        rw [per_add, ← add_assoc, ← he']
        abel

/-- For a positive potential the lower energy of a periodic set is the average over one period. -/
theorem lowerEnergy_periodic (W : ℝ → ℝ) (hpos : ∀ r, 0 < r → 0 ≤ W r) (hd : LatticeDecay W) (Λ : Set E4)
    (b : Module.Basis (Fin 4) ℝ E4) (F : Finset E4) (hΛ : IsPeriodicWith Λ b F) :
    lowerEnergy W Λ = ENNReal.ofReal (periodEnergy W Λ F) := by
  have h1 := ENNReal.tendsto_ofReal (ballEnergy_limit b hpos hd hΛ)
  have hθ : 0 < F.card * (ballVol / cellVol b) := by
    have hN : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 hΛ.nonempty
    exact mul_pos hN (div_pos ballVol_pos (cellVol_pos b))
  refine Tendsto.liminf_eq (h1.congr' ?_)
  filter_upwards [(card_limit b hΛ).eventually (lt_mem_nhds hθ), Filter.eventually_gt_atTop 0] with ρ hρ hρ0
  have hcard : (0 : ℝ) < (ballPts b F ρ).card := by
    by_contra h
    have : ((ballPts b F ρ).card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, zero_div] at hρ
    exact lt_irrefl _ hρ
  rw [ballEnergy_finite hpos (ballPts b F ρ) (coe_ballPts b hΛ ρ), ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

end D4Crystallization
