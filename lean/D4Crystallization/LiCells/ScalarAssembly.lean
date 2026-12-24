-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarIntegrate

@[expose] public section

/-! Combine the two pointwise comparisons at the same angular parameters.
All cone geometry enters through the four squared flag radii.
Paper: the comparison inequality, `signs:comparison`, proved in `cells:comparison`.
-/
noncomputable section
namespace D4.Cell.Flag
set_option maxHeartbeats 700000

theorem angular_lower (he : EdgeComparison) (hc : ContactComparison)
    {a b c d u v : ℝ} (h : Fits a b c d) (hu : u ∈ unit) (hv : v ∈ unit) :
    angular 1 (4/3) (3/2) 2 u v + correction (a-1) b c d u v ≤ angular a b c d u v := by
  obtain ⟨sq,l,hq⟩ := q_bounds h hu hv
  obtain ⟨_,l₀,hq₀⟩ := q_bounds contact_fits hu hv
  have h₁ := he (a-1) _ (sub_nonneg.mpr h.alo) sq l hq
  have h₂ := hc _ _ l hq l₀ hq₀
  have h₃ := errorMix_bound h hu hv
  unfold refQ at h₃
  unfold angular correction refQ
  rw [sub_self]
  linarith only [h₁,h₂,h₃]

theorem score_lower (he : EdgeComparison) (hc : ContactComparison)
    {a b c d : ℝ} (h : Fits a b c d) :
    contact + estimate (a-1) (M b) (X c) (R d) ≤ score a b c d := by
  have f := reg_angular contact_fits
  have g := reg_correction (a-1) b c d
  have h₀ := mean_mono (f.add g) (reg_angular h) (fun _ hu _ hv => angular_lower he hc h hu hv)
  rw [mean_add f g,← score_mean contact_fits,← score_mean h,mean_correction] at h₀
  exact h₀

theorem comparison_of (he : EdgeComparison) (hc : ContactComparison) : Comparison := by
  refine ⟨lambda,mu,fun _ _ _ => le_max_left _ _,fun _ _ => le_max_left _ _,?_⟩
  intro a b c d h
  rw [add_assoc contact,add_assoc contact]
  exact le_trans (add_le_add le_rfl (main_bound h)) (score_lower he hc h)

end D4.Cell.Flag
