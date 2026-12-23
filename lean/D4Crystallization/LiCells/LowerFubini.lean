-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
A real-volume slicing lemma. Sections need only agree at interior values of
the first coordinate. This allows closed balls in tangent tests and open
regions in partitions, without assumptions on exceptional end sections.
Paper: three sites, `cells:wedge` and `signs:low`.
-/
noncomputable section
namespace D4.Lower
open Real MeasureTheory Metric Set Filter
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem slices {α : Type*} [MeasureSpace α] [SFinite (volume : Measure α)]
    {A : Set (ℝ × α)} {l h : ℝ} {f : ℝ → ℝ}
    (hm : MeasurableSet A) (hlh : l ≤ h)
    (supp : ∀ z ∈ A, z.1 ∈ Icc l h)
    (sec : ∀ t ∈ Ioo l h, volume (Prod.mk t ⁻¹' A) < ∞ ∧
        volume.real (Prod.mk t ⁻¹' A) = f t) :
    volume.real A = ∫ t in l..h, f t := by
  have outside : ∀ t ∉ Icc l h, Prod.mk t ⁻¹' A = ∅ := by
    intro t ht
    exact eq_empty_iff_forall_notMem.mpr fun y hy => ht (supp (t,y) hy)
  have fin : ∀ᵐ t : ℝ ∂volume, volume (Prod.mk t ⁻¹' A) < ∞ := by
    filter_upwards [volume.ae_ne l, volume.ae_ne h] with t tl th
    by_cases ts : t ∈ Icc l h
    · exact (sec t ⟨lt_of_le_of_ne ts.1 tl.symm,lt_of_le_of_ne ts.2 th⟩).1
    · simp [outside t ts]
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hm, ← integral_toReal
    (measurable_measure_prodMk_left hm).aemeasurable fin,
    intervalIntegral.integral_of_le hlh, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne l, volume.ae_ne h] with t tl th
  by_cases ts : t ∈ Icc l h
  · have a := lt_of_le_of_ne ts.1 tl.symm
    have b := lt_of_le_of_ne ts.2 th
    rw [indicator_of_mem (show t ∈ Ioc l h from ⟨a,b.le⟩)]
    exact (sec t ⟨a,b⟩).2
  · rw [indicator_of_notMem (show t ∉ Ioc l h from fun h => ts ⟨h.1.le,h.2⟩)]
    simp [outside t ts]

theorem planeMeasure {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0:Plane) r) = π*r^2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_nonneg, mul_comm]

theorem spaceMeasure {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0:Space) r) = (4*π/3)*r^3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem spaceMeasureClosed {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0:Space) r) = (4*π/3)*r^3 := by
  rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball]
  exact spaceMeasure hr

theorem planeMeasureClosed {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0:Plane) r) = π*r^2 := by
  rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball]
  exact planeMeasure hr

end D4.Lower
