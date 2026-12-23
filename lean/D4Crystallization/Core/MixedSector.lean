-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.SectorScore
public import D4Crystallization.Core.IdealSimplex
public import D4Crystallization.Core.SlabStability
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import D4Crystallization.Core.MixedSector_Four
public import D4Crystallization.Core.MixedSector_Five

/-!
# Sectors near a perfect patch of the lattice
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace
open MixedSector

/-- The score of every label, for a positive distance to the lattice. -/
theorem MixedSector.all_labels : ∃ C : ℝ, 0 < C ∧ ∀ (Y S : Finset E4) (p : E4) (O : E4 ≃ₗᵢ[ℝ] E4) (h : ℝ),
    IsPacking (Y : Set E4) → Patch Y p O h → 0 < h → h ≤ 1 / 2000 → _root_.D4.Cell.legal Y S → p ∈ S →
      -(C * h) ≤ siteScore Y S p := by
  obtain ⟨C3, hC3, h3⟩ := three_score
  obtain ⟨C4, hC4, h4⟩ := four_score
  obtain ⟨C5, hC5, h5⟩ := five_score
  refine ⟨C3 + C4 + C5, by positivity, fun Y S p O h hY hP h0 hh hS hp => ?_⟩
  have p3 : 0 ≤ C3 * h := by positivity
  have p4 : 0 ≤ C4 * h := by positivity
  have p5 : 0 ≤ C5 * h := by positivity
  rw [siteScore_eq hY hS]
  have hc : S.card ≤ 5 := hS.card_le hY
  have hcase : S.card ≤ 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases hcase with hc | hc | hc
  · linarith [h3 Y S p O h hY hP h0 hh hS hp hc]
  · linarith [h4 Y S p O h hY hP h0 hh hS hp hc]
  · obtain ⟨c, a, α, β, hα, hβ, hαβ, hab, hF⟩ := five_frame hY hP h0.le (by linarith) hS hp hc
    have he : _root_.D4.Cell.sector Y S = _root_.D4.Cell.stalled S := by
      have hv : _root_.D4.Cell.visible Y S = ∅ :=
        Set.eq_empty_of_subset_empty ((hS.normal_empty hY hc) ▸ fun _ hz => hz.1)
      rw [sector_eq, hv, positive_empty, Set.union_empty]
    have hfin := sector_ne_top hY hS
    rw [he] at hfin ⊢
    linarith [h5 S c p α β a h h0 (by linarith) hc hα hβ hαβ hab hp hF hfin]

/-- Lemma 3.2: if `Y` is within `h` of a rotated copy of `H` in the ball of radius `59/10` around `p`, every sector at `p` has site
score at least `-C h`. -/
theorem mixed_sector : ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 < C ∧ ∀ (Y : Finset E4), IsPacking (Y : Set E4) → ∀ p ∈ Y, ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
    ∀ O : E4 ≃ₗᵢ[ℝ] E4, (∀ v ∈ H, ‖v‖ ≤ 6 → ∃ q ∈ Y, ‖q - p - O v‖ ≤ h) →
      (∀ q ∈ Y, ‖q - p‖ ≤ 59 / 10 → ∃ v ∈ H, ‖q - p - O v‖ ≤ h) →
        ∀ S : Finset E4, _root_.D4.Cell.legal Y S → p ∈ S → -(C * h) ≤ siteScore Y S p := by
  obtain ⟨C, hC, key⟩ := all_labels
  refine ⟨1 / 2000, C, by norm_num, hC, fun Y hY p _ h h0 hh O h1 h2 S hS hp => ?_⟩
  have hP : Patch Y p O h := ⟨h1, h2⟩
  rcases h0.eq_or_lt with rfl | h0
  · by_contra! hn
    rw [mul_zero, neg_zero] at hn
    set x := siteScore Y S p with hx
    let δ : ℝ := min (1 / 2000) (-x / (2 * C))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hPδ : Patch Y p O δ := by
      refine ⟨fun v hv hn => ?_, fun q hq hn => ?_⟩
      · obtain ⟨q, hq, hd⟩ := hP.1 v hv hn
        exact ⟨q, hq, hd.trans hδ.le⟩
      · obtain ⟨v, hv, hd⟩ := hP.2 q hq hn
        exact ⟨v, hv, hd.trans hδ.le⟩
    have k := key Y S p O δ hY hPδ hδ (min_le_left _ _) hS hp
    have k2 : δ * (2 * C) ≤ -x := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    rw [← hx] at k
    linarith
  · exact key Y S p O h hY hP h0 hh hS hp

end D4Crystallization
