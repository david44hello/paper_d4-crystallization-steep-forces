-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerWedgeNormal

@[expose] public section

/-! A disjoint measurable lower bound for the volume of a three-site cell.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower
open scoped Classical

variable {S : Finset E} {p q u c : E} {h r : ℝ}
namespace WedgeFrame
variable (f : WedgeFrame S p q u c h r)

def body : Set E := f.bodyChart ⁻¹' insideWedge h (footHeight h r) r

theorem bodyMeasurable : MeasurableSet f.body :=
  f.bodyPreserving.measurable (insideMeasurable _ _ _)

theorem bodyVolume : volume.real f.body = wedgeVolume h (footHeight h r) r :=
  (transfer f.bodyPreserving (insideMeasurable ..)).trans
    (insideMeasure f.e.pos f.face f.normalSq.le)

theorem bodyFan : f.body ⊆ fan S p q c := by
  intro v hv
  let Y := f.y (v-p) / footHeight h r
  let X := f.x (v-p)
  let Z := f.z (v-p)
  change f.y (v-p) ∈ Ioo 0 (footHeight h r) ∧
    X ∈ Ioo (h*Y) (2*h-h*Y) ∧ ‖Z‖ < height r*Y at hv
  let t := ‖Z‖ / height r
  let b := (X/h - Y)/2
  have hh := f.e.pos
  have hp := f.rise
  have fq := f.face
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hp.le
  have tk : t < Y := (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact hv.2.2)
  have bl : Y < X/h := (lt_div_iff₀ hh).mpr (by rw [mul_comm]; exact hv.2.1.1)
  have br : X/h < 2-Y := (div_lt_iff₀ hh).mpr (by linarith [hv.2.1.2])
  have hb : 0 < b := by unfold b; linarith
  have ha : 0 < 1-Y-b := by unfold b; linarith
  obtain ⟨w,wx,wy,wz⟩ := f.coordinates 0 0 (t⁻¹ • Z)
  refine ⟨1-Y-b,b,Y-t,t,w+c,ha,hb,sub_pos.mpr tk,ht,by ring,?_,?_⟩
  · intro ht'
    apply f.normalIntro wx wy
    rw [wz,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht),inv_mul_eq_div,
      div_eq_iff ht'.ne',mul_comm]
    exact (div_mul_cancel₀ _ hp.ne').symm
  · have e : v-p = b • (q-p) + Y • (c-p) + t • w := by
      apply f.congr
      · rw [f.xadd,f.xadd,f.xmul,f.xmul,f.xmul,f.edgeX,f.centreX,wx,mul_zero,add_zero]
        change X = b*(2*h) + Y*h
        unfold b
        field_simp
        ring
      · rw [f.yadd,f.yadd,f.ymul,f.ymul,f.ymul,f.edgeY,f.centreY,wy,mul_zero,mul_zero,
          zero_add,add_zero]
        exact (div_mul_cancel₀ _ fq.ne').symm
      · rw [f.zadd,f.zadd,f.zmul,f.zmul,f.zmul,f.edgeZ,f.centreZ,wz,smul_zero,smul_zero,
          zero_add,zero_add]
        change Z = t • t⁻¹ • Z
        rcases ht.eq_or_lt with h0|h0
        · have hz : Z=0 := norm_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hp.ne')
          simp [hz]
        · exact (smul_inv_smul₀ h0.ne' Z).symm
    rw [show v = v-p+p by abel,e]
    module

theorem bodyFull : f.body ⊆ full S := f.bodyFan.trans f.T.fanFull

include f
theorem bodyBound {i j : ℝ} (g : WedgeFrame S q u p c i r) (k : WedgeFrame S u p q c j r)
    (finit : volume (full S) ≠ ⊤) :
    wedgeVolume h (footHeight h r) r + wedgeVolume i (footHeight i r) r +
    wedgeVolume j (footHeight j r) r ≤ volume.real (full S) := by
  have d1 : Disjoint f.body g.body := by
    have hf := f.bodyFan
    rw [fanSwap] at hf
    exact g.T.fanDisjoint.symm.mono hf g.bodyFan
  have d2 : Disjoint g.body k.body := by
    have hg := g.bodyFan
    rw [fanSwap] at hg
    exact k.T.fanDisjoint.symm.mono hg k.bodyFan
  have d3 : Disjoint k.body f.body := by
    have hk := k.bodyFan
    rw [fanSwap] at hk
    exact f.T.fanDisjoint.symm.mono hk f.bodyFan
  have ab := union_subset f.bodyFull g.bodyFull
  have h := measureReal_mono (union_subset ab k.bodyFull) finit
  rw [measureReal_union (disjoint_union_left.mpr ⟨d3.symm,d2⟩) k.bodyMeasurable
      (measure_ne_top_of_subset ab finit) (measure_ne_top_of_subset k.bodyFull finit),
    measureReal_union d1 g.bodyMeasurable (measure_ne_top_of_subset f.bodyFull finit)
      (measure_ne_top_of_subset g.bodyFull finit),f.bodyVolume,g.bodyVolume,k.bodyVolume] at h
  exact h

end WedgeFrame
end D4.Cell
