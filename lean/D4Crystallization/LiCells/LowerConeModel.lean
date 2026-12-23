-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerFubini

@[expose] public section

/-! Product-coordinate model of half of a two-site cell and its vertex cone.
Paper: one and two sites, `cells:pair` and `signs:low`. -/
noncomputable section
namespace D4.Lower
open MeasureTheory Metric Real Set

def halfRegion (h : ℝ) : Set (ℝ × Space) :=
  {x | x.1 ∈ Ioo 0 h ∧ ‖x.2‖ < height h * x.1 / h}

def tipRegion (h : ℝ) : Set (ℝ × Space) :=
  {x | x.1 ∈ Icc 0 1 ∧ ‖x.2‖ ≤ cap (height h / h) x.1}

theorem halfMeasurable (h : ℝ) : MeasurableSet (halfRegion h) :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt measurable_snd.norm (by fun_prop))

theorem tipMeasurable (h : ℝ) : MeasurableSet (tipRegion h) :=
  (measurableSet_Icc.preimage measurable_fst).inter
    (measurableSet_le measurable_snd.norm (by unfold cap rib; fun_prop))

theorem halfMeasure {h : ℝ} (hh : 0 < h) :
    volume.real (halfRegion h) = coneVolume h / 2 := by
  unfold coneVolume
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine slices (halfMeasurable h) hh.le (fun z hz => Ioo_subset_Icc_self hz.1) ?_
  intro s hs
  have r : 0 ≤ height h*s/h := div_nonneg (mul_nonneg (sqrt_nonneg _) hs.1.le) hh.le
  have eq : Prod.mk s ⁻¹' halfRegion h = ball 0 (height h*s/h) := by
    ext y
    simp [halfRegion, hs.1, hs.2, mem_ball]
  rw [eq]
  exact ⟨measure_ball_lt_top, spaceMeasure r⟩

theorem tipMeasure {h : ℝ} (hh : 0 < h) :
    volume.real (tipRegion h) = coneVertex h := by
  unfold coneVertex
  refine slices (tipMeasurable h) zero_le_one (fun z hz => hz.1) ?_
  intro s hs
  have k : 0 ≤ height h / h := div_nonneg (sqrt_nonneg _) hh.le
  have r : 0 ≤ cap (height h / h) s := le_min (mul_nonneg k hs.1.le) (sqrt_nonneg _)
  have hs' := Ioo_subset_Icc_self hs
  have eq : Prod.mk s ⁻¹' tipRegion h = closedBall 0 (cap (height h / h) s) := by
    ext y
    simp [tipRegion, hs'.1, hs'.2, mem_closedBall]
  rw [eq]
  exact ⟨measure_closedBall_lt_top, spaceMeasureClosed r⟩

theorem tipFinite (h : ℝ) : volume (tipRegion h) ≠ ⊤ := by
  refine measure_ne_top_of_subset (s:=Icc (0:ℝ) 1 ×ˢ closedBall (0:Space) 1) ?_ ?_
  · rintro ⟨s,z⟩ ⟨hs,hz⟩
    refine ⟨hs,mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    have hh : rib s ≤ 1 := by
      unfold rib
      exact (sqrt_le_iff).mpr ⟨zero_le_one,by nlinarith [sq_nonneg s]⟩
    exact (le_trans hz (min_le_right _ _)).trans hh
  · exact ((isCompact_Icc.prod (isCompact_closedBall (0:Space) 1)).measure_lt_top).ne

end D4.Lower
