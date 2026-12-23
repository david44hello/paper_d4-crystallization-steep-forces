-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerVertexRay

@[expose] public section

/-! Upper bound for the full-cell angle at a site.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower
open scoped Classical

namespace WedgeFrame
variable {S : Finset E} {p q u c : E} {h r : ℝ}
variable (f : WedgeFrame S p q u c h r)

theorem raySub : vertexRay S p q c ∩ closedBall 0 1 ⊆
    f.chart ⁻¹' tipWedge (tilt h r) (slope h r) := by
  rintro v ⟨hv,hb⟩
  obtain ⟨x,y,k,z⟩ := f.rayCoords hv
  have d : f.x v ^ 2 + f.y v ^ 2 + ‖f.z v‖^2 ≤ 1 := by
    rw [← f.norm]
    rw [mem_closedBall,dist_zero_right] at hb
    nlinarith [norm_nonneg v]
  change f.x v ∈ Icc 0 1 ∧ f.y v ∈ Icc 0 (Lower.cap (slope h r) (f.x v)) ∧
    ‖f.z v‖ ^ 2 ≤ radiusSq (tilt h r) (f.x v) (f.y v)
  refine ⟨⟨x,?_⟩,⟨y,le_min k ?_⟩,le_min ?_ ?_⟩
  · nlinarith only [d,sq_nonneg (f.y v),sq_nonneg ‖f.z v‖]
  · exact le_sqrt_of_sq_le (by linarith only [d,sq_nonneg ‖f.z v‖])
  · rw [f.sectionEq]
    exact pow_le_pow_left₀ (norm_nonneg _) z 2
  · linarith only [d]

include f
theorem rayBound : volume.real (vertexRay S p q c ∩ closedBall 0 1) ≤
    wedgeVertex (tilt h r) (slope h r) := by
  have m := tipWedgeMeasurable (tilt h r) (slope h r)
  have e : volume (f.chart ⁻¹' tipWedge (tilt h r) (slope h r)) ≠ ⊤ := by
    rw [f.chartPreserving.measure_preimage m.nullMeasurableSet]
    exact tipWedgeFinite _ _
  have a := measureReal_mono f.raySub e
  rw [transfer f.chartPreserving m,tipWedgeMeasure (k:=slope h r) f.leaning f.upright
    (div_nonneg f.face.le f.e.pos.le)] at a
  exact a

theorem vertexBound {j : ℝ} (g : WedgeFrame S u p q c j r) :
    angle S p ≤ wedgeVertex (tilt h r) (slope h r) / (π^2/2) +
      wedgeVertex (tilt j r) (slope j r) / (π^2/2) := by
  obtain ⟨k⟩ := make g.T.swap ((dist_comm p u).trans g.e.sep)
  have e : volume ((vertexRay S p q c ∪ vertexRay S p u c) ∩ closedBall 0 1) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have a := measureReal_mono (inter_subset_inter_left (closedBall 0 1) f.T.splitRay) e
  rw [union_inter_distrib_right] at a
  rw [angle,unitMeasure,← add_div]
  exact div_le_div_of_nonneg_right
    ((a.trans (measureReal_union_le _ _)).trans (add_le_add f.rayBound k.rayBound)) (by positivity)

end WedgeFrame
end D4.Cell
