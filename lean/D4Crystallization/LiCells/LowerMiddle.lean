-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerWedgeBody

@[expose] public section

/-! The midpoint tangent cone contains both open halves of the model link.
Paper: one and two sites, `cells:pair` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower Filter
open scoped Classical Topology

namespace WedgeFrame
variable {S : Finset E} {p q u c : E} {h r : ℝ}
variable (f : WedgeFrame S p q u c h r)

theorem middleRay {v : E} (hy : 0 < f.y v)
    (hz : ‖f.z v‖ < height r * (f.y v / footHeight h r)) : v ∈ tangent S (mid {p,q}) := by
  let m := mid {p,q}
  let X := fun t : ℝ => h+t*f.x v
  let Y := fun t : ℝ => t*f.y v
  let D := fun t : ℝ => h*(Y t/footHeight h r)
  have hh := f.e.pos
  have hp := f.face
  have hx : Continuous X := by unfold X; fun_prop
  have hy' : Continuous Y := by unfold Y; fun_prop
  have hd : Continuous D := by unfold D; fun_prop
  have c1 : ∀ᶠ t in 𝓝 (0:ℝ), Y t < footHeight h r :=
    hy'.continuousAt.eventually_lt continuousAt_const (by simp [Y,hp])
  have c2 : ∀ᶠ t in 𝓝 (0:ℝ), D t < X t :=
    hd.continuousAt.eventually_lt hx.continuousAt (by simp [X,Y,D,hh])
  have c3 : ∀ᶠ t in 𝓝 (0:ℝ), X t < 2*h-D t :=
    hx.continuousAt.eventually_lt (continuous_const.sub hd).continuousAt
      (by simp [X,Y,D]; linarith)
  have tp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h1,h2,h3⟩ :=
    (tp.and ((c1.and (c2.and c3)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,ht,f.bodyFull ?_⟩
  have mx : f.x (m-p) = h := f.e.midCoord.1
  have my : f.y (m-p) = 0 := by rw [y,show f.e.a.across (m-p) = 0 from f.e.midCoord.2,f.b.axial_zero]
  have mz : f.z (m-p) = 0 := by rw [z,show f.e.a.across (m-p) = 0 from f.e.midCoord.2,f.b.across_zero]
  have j : f.bodyChart (m+t • v) = (Y t,X t,t • f.z v) := by
    rw [bodyChart,show m+t • v-p=m-p+t • v by abel,f.xadd,f.yadd,f.zadd,f.xmul,f.ymul,
      f.zmul,mx,my,mz,zero_add,zero_add]
  change f.bodyChart (m+t • v) ∈ insideWedge h (footHeight h r) r
  rw [j]
  refine ⟨⟨mul_pos ht hy,h1⟩,⟨h2,h3⟩,?_⟩
  change ‖t • f.z v‖ < height r * (t * f.y v / footHeight h r)
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_div_assoc, mul_left_comm]
  exact mul_lt_mul_of_pos_left hz ht

theorem midIncl {v : E} {s : ℝ} (d : s^2 = f.x v ^ 2)
    (hv : (s,f.y v,f.z v) ∈ midWedge (tilt h r)) :
    v ∈ tangent S (mid {p,q}) ∩ closedBall 0 1 := by
  have a : 0 < f.y v := hv.2.1.1
  have b : ‖f.z v‖^2 < min ((f.y v / tilt h r)^2 - f.y v ^ 2) (1-s^2-f.y v^2) := hv.2.2
  obtain ⟨b1,b2⟩ := lt_min_iff.mp b
  rw [f.sectionEq] at b1
  rw [d] at b2
  refine ⟨f.middleRay a (lt_of_pow_lt_pow_left₀ 2
    (mul_nonneg f.rise.le (div_nonneg a.le f.face.le)) b1),mem_closedBall.mpr ?_⟩
  rw [dist_zero_right]
  nlinarith only [f.norm v,b2]

include f
theorem midBound : wedgeMiddle (tilt h r) / (π^2/2) ≤ angle S (mid {p,q}) := by
  let B := midWedge (tilt h r)
  let F := Lower.flip ∘ f.chart
  have m : MeasurableSet B := midWedgeMeasurable _
  have mp : MeasurePreserving F := flipPreserving.comp f.chartPreserving
  let C := tangent S (mid {p,q}) ∩ closedBall 0 1
  have a : f.chart ⁻¹' B ⊆ C := fun _ hv => f.midIncl rfl hv
  have b : F ⁻¹' B ⊆ C := fun v hv => f.midIncl (neg_sq (f.x v)) hv
  have d : Disjoint (f.chart ⁻¹' B) (F ⁻¹' B) := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    have x : 0 < f.x v := hv.1.1
    have y : 0 < -f.x v := hw.1.1
    linarith
  have e : volume C ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have l := measureReal_mono (union_subset a b) e
  rw [measureReal_union d (mp.measurable m) (measure_ne_top_of_subset a e)
      (measure_ne_top_of_subset b e),transfer f.chartPreserving m,transfer mp m,
      ← two_mul,show 2*volume.real B = wedgeMiddle (tilt h r) from
        midWedgeMeasure f.leaning f.upright] at l
  rw [angle,unitMeasure]
  exact div_le_div_of_nonneg_right l (by positivity)

end WedgeFrame
end D4.Cell
