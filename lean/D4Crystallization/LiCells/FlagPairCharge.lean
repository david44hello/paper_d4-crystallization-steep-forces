-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FlagPairIntegral
public import D4Crystallization.LiCells.ConeRegions

@[expose] public section

/-! The vertex and edge charges of one simplex in normalized coordinates.
Paper: the score of a flag simplex, `cells:flag` and `signs:flag`. -/
noncomputable section
namespace D4.Cell.Flag
open Cone
open MeasureTheory Standard Gram Real Set Metric Deformation
open scoped Classical ENNReal

namespace PairData
variable {B : Frame} {a b c d : ℝ} (h : PairData B a b c d)
include h

theorem vertex_eq (ab : a < b) :
    angleAt (openSimplex B) (B (some 0)) = vol B * (Flag.vertex a b c d / 2) := by
  let A := (rayMap B ∘ fromV) ⁻¹' (region B Jv ∩ ball 0 1)
  have ma : MeasurableSet A := ((rayMap B).continuous.comp continuous_fromV).measurable
    ((region_measurable B _).inter measurableSet_ball)
  obtain ⟨fa,hv⟩ := chart_volume B toV toV_preserving ma Jv (by
    intro y
    simp [A,backV])
  have ct : Continuous (flagV a b c d) := by unfold flagV; fun_prop
  have m := vertex_volume ct (h.vertex_pos ab) ma fa (by
    intro r hr x hx
    obtain ⟨p,q,s,t⟩ := (inV B r x).mp hx.1
    linarith) (by
    intro r hr x
    simp only [A,mem_preimage,Function.comp_apply,mem_inter_iff,onV B hr,unit_iff,h.normV])
  rw [Gram.vertex,same_index_decidable]
  change fraction (region B Jv) = _
  rw [hv,m,← h.vertex_integral ab]
  ring

theorem edge_eq (ab : a < b) :
    angleAt (openSimplex B) (midpoint ℝ (B (some 0)) (B (some 1))) =
      vol B * (Flag.edge a b c d / 2) := by
  let A := (rayMap B ∘ fromE) ⁻¹' (region B Je ∩ ball 0 1)
  have ma : MeasurableSet A := ((rayMap B).continuous.comp continuous_fromE).measurable
    ((region_measurable B _).inter measurableSet_ball)
  obtain ⟨fa,hv⟩ := chart_volume B toE toE_preserving ma Je (by
    intro y
    simp [A,backE])
  have ct : Continuous (flagE a b c d) := by unfold flagE; fun_prop
  have p := h.gaps.1
  have m := edge_volume ct (h.edge_pos ab) (show 0 < 2*√a by positivity) ma fa (by
    intro r hr x t hx
    obtain ⟨p,q,s⟩ := (inE B r t x).mp hx.1
    linarith) (by
    intro r hr x
    refine ⟨r*√a,fun t => ?_⟩
    simp only [A,mem_preimage,Function.comp_apply,mem_inter_iff,onE B hr,unit_iff,h.normE,
      lt_sub_iff_add_lt])
  rw [Gram.edge,same_index_decidable]
  change fraction (region B Je) = _
  rw [hv,m,← h.edge_integral ab]
  field_simp
  ring
end PairData
end D4.Cell.Flag
