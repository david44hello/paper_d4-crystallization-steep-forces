-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerFubini

@[expose] public section

/-! Two planar section tests for the angle of an edge wedge.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Lower
open MeasureTheory Metric Set Real
open scoped ENNReal

def radiusSq (b s p : ℝ) := min ((p/b)^2 - p^2) (1-s^2-p^2)

def tipBand (b s k : ℝ) : Set (ℝ × Plane) :=
  {y | y.1 ∈ Icc 0 k ∧ ‖y.2‖^2 ≤ radiusSq b s y.1}

def middleBand (b s : ℝ) : Set (ℝ × Plane) :=
  {y | y.1 ∈ Ioo 0 (rib s) ∧ ‖y.2‖^2 < radiusSq b s y.1}

theorem radiusNonneg {b s p : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hs : s ∈ Icc 0 1)
    (hp : p ∈ Icc 0 (rib s)) : 0 ≤ radiusSq b s p := by
  refine le_min (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)
  · exact pow_le_pow_left₀ hp.1 (le_div_iff₀ hb |>.mpr
      (mul_le_of_le_one_right hp.1 hb')) 2
  · have h := pow_le_pow_left₀ hp.1 hp.2 2
    rw [rib, sq_sqrt (by nlinarith only [hs.1,hs.2])] at h
    exact h

theorem tipBandMeasurable (b s k : ℝ) : MeasurableSet (tipBand b s k) :=
  (measurableSet_Icc.preimage measurable_fst).inter
    (measurableSet_le (show Measurable (fun z : ℝ × Plane => ‖z.2‖^2) by fun_prop)
      (show Measurable (fun z : ℝ × Plane => radiusSq b s z.1) by unfold radiusSq; fun_prop))

theorem middleBandMeasurable (b s : ℝ) : MeasurableSet (middleBand b s) :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt (show Measurable (fun z : ℝ × Plane => ‖z.2‖^2) by fun_prop)
      (show Measurable (fun z : ℝ × Plane => radiusSq b s z.1) by unfold radiusSq; fun_prop))

theorem bandRadius {b s p : ℝ} {z : Plane} (hz : ‖z‖^2 ≤ radiusSq b s p) :
    z ∈ closedBall (0:Plane) 1 := by
  rw [mem_closedBall,dist_zero_right]
  nlinarith only [hz.trans (min_le_right _ _),sq_nonneg s,sq_nonneg p]

theorem tipBandFinite (b s k : ℝ) : volume (tipBand b s k) < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t:=Icc (0:ℝ) k ×ˢ closedBall (0:Plane) 1) ?_)
    (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top
  exact fun _ h => ⟨h.1, bandRadius h.2⟩

theorem middleBandFinite (b s : ℝ) : volume (middleBand b s) < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t:=Icc (0:ℝ) (rib s) ×ˢ closedBall (0:Plane) 1) ?_)
    (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top
  exact fun _ h => ⟨Ioo_subset_Icc_self h.1, bandRadius h.2.le⟩

theorem tipBandMeasure {b s k : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hs : s ∈ Icc 0 1)
    (hk : k ∈ Icc 0 (rib s)) :
    volume.real (tipBand b s k) = ∫ p in (0:ℝ)..k, diskArea b s p := by
  refine slices (tipBandMeasurable b s k) hk.1 (fun _ h => h.1) ?_
  intro t ht
  have hr := radiusNonneg hb hb' hs (show t ∈ Icc 0 (rib s) from ⟨ht.1.le,ht.2.le.trans hk.2⟩)
  have eq : Prod.mk t ⁻¹' tipBand b s k = closedBall (0:Plane) (√(radiusSq b s t)) := by
    ext z
    simp only [tipBand,mem_preimage,mem_ofPred_eq,mem_Icc,ht.1.le,ht.2.le,true_and,
      mem_closedBall,dist_zero_right]
    exact (le_sqrt (norm_nonneg _) hr).symm
  rw [eq]
  refine ⟨measure_closedBall_lt_top, ?_⟩
  rw [planeMeasureClosed (sqrt_nonneg _),sq_sqrt hr]
  rfl

theorem middleBandMeasure {b s : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hs : s ∈ Icc 0 1) :
    volume.real (middleBand b s) = ∫ p in (0:ℝ)..rib s, diskArea b s p := by
  refine slices (middleBandMeasurable b s) (sqrt_nonneg _) (fun _ h => Ioo_subset_Icc_self h.1) ?_
  intro t ht
  have hr := radiusNonneg hb hb' hs (Ioo_subset_Icc_self ht)
  have eq : Prod.mk t ⁻¹' middleBand b s = ball (0:Plane) (√(radiusSq b s t)) := by
    ext z
    simp only [middleBand,mem_preimage,mem_ofPred_eq,mem_Ioo,ht.1,ht.2,true_and,
      mem_ball,dist_zero_right]
    exact (lt_sqrt (norm_nonneg _)).symm
  rw [eq]
  refine ⟨measure_ball_lt_top, ?_⟩
  rw [planeMeasure (sqrt_nonneg _),sq_sqrt hr]
  rfl

end D4.Lower
