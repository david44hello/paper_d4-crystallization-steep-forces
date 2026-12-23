-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AverageNested
public import D4Crystallization.LiCells.FanScore
public import D4Crystallization.LiCells.LowerSigns

@[expose] public section

/-! Turn the normalized lower bound into a lower bound on the full
five-site score. The fan inequality keeps every vertex charge and all
edge credits incident with each facet.
Paper: the proof for four and five sites, `signs:proof`.
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Finset
open scoped Classical

def PyramidIdentity : Prop := ∀ {F : Finset E} (C : Flag.Chain F) {Z : E} {R : ℝ},
    (∀ p ∈ F, dist Z p = R) → C.r F < R →
      pyramid F Z = volume.real (positive F {Z}) * nested C (R^2)

def VolumeIdentity : Prop := ∀ {S : Finset E} {c : E} {r : ℝ},
    S.card = 5 → Separated S → Centre S c r → ∀ {i : E}, i ∈ S →
      volume.real (positive (S.erase i) {c}) = bary S c i * volume.real (full S)

theorem physical_from (cmp : Comparison) (ct : 0 ≤ contact)
    (pyr : PyramidIdentity) (vol : VolumeIdentity)
    {S : Finset E} {c : E} {r : ℝ} (n : S.card = 5) (pack : Separated S) (h : Centre S c r) :
    0 ≤ fullScore S := by
  obtain ⟨w,fan⟩ := Flag.fan_of n pack h
  have face (i : E) (hi : i ∈ S) :
      bary S c i * compensation (S.erase i) (r^2) * volume.real (full S) ≤
        pyramid (S.erase i) c := by
    have m : S.erase i ∈ S.powersetCard 4 :=
      mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hi,n]⟩
    obtain ⟨sz,sep,legal,dist,rise⟩ := fan.face m
    obtain ⟨C⟩ := Flag.chain_of legal sep sz
    have b := nested_bound C cmp ct (gap_strict h C.whole pack hi)
      (small h).le (gap_bound h C.whole pack hi)
    rw [pyr C dist (rise _ _ C.whole)]
    apply le_trans _ (mul_le_mul_of_nonneg_left b measureReal_nonneg)
    rw [vol n pack h hi]
    exact le_of_eq (by ring)
  refine le_trans ?_ fan.score
  rw [Flag.facets (k:=4) n]
  apply le_trans _ (sum_le_sum face)
  rw [← sum_mul]
  exact mul_nonneg (compensation_nonneg_sum h pack n) measureReal_nonneg

theorem signs_from (cmp : Comparison) (ct : 0 ≤ contact)
    (pyr : PyramidIdentity) (vol : VolumeIdentity) : signsOn 5 := by
  intro S pack legal n
  obtain ⟨c,r,h⟩ := legal.centre pack
  exact physical_from cmp ct pyr vol n pack h

end D4.Cell.Flag
