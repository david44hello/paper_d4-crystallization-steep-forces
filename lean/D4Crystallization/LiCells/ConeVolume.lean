-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ConeCharts

@[expose] public section

/-! The determinant in cone coordinates is the original simplex determinant.
Paper: the vertex and edge fractions of a flag simplex, `cells:flag`. -/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Standard Gram Real Set Metric Deformation
open scoped Classical ENNReal

abbrev Index := Option (Fin 4)
def vol (B : Frame) : ℝ := volume.real (openSimplex B)

lemma chart_volume (B : Frame) {X : Type} [MeasureSpace X]
    (chartFn : E → X) (mp : MeasurePreserving chartFn)
    {A : Set X} (ma : MeasurableSet A) (J : Finset Index)
    (e : ∀ y : E, chartFn y ∈ A ↔ rayMap B y ∈ region B J ∩ ball 0 1) :
    volume A < ∞ ∧ fraction (region B J) =
      24 * vol B * volume.real A / (π^2/2) := by
  let L := (rayMap B).toLinearMap
  have eq : L '' (chartFn ⁻¹' A) = region B J ∩ ball 0 1 := by
    rw [show chartFn ⁻¹' A = L ⁻¹' (region B J ∩ ball 0 1) from Set.ext e]
    exact image_preimage_eq _ (ray_surj B)
  have h : volume (region B J ∩ ball 0 1) = ENNReal.ofReal |L.det| * volume A := by
    rw [← eq,Measure.addHaar_image_linearMap,mp.measure_preimage ma.nullMeasurableSet]
  have pos : 0 < |L.det| := by
    have pre : L '' (L ⁻¹' ball (0:E) 1) = ball (0:E) 1 :=
      image_preimage_eq _ (ray_surj B)
    have p := measure_ball_pos (μ:=volume) (0:E) (show (0:ℝ) < 1 by norm_num)
    by_contra! bad
    rw [← pre,Measure.addHaar_image_linearMap,ENNReal.ofReal_of_nonpos bad,zero_mul] at p
    exact lt_irrefl _ p
  constructor
  · have fin : volume (region B J ∩ ball 0 1) < ∞ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
    rw [h] at fin
    by_contra! ha
    rw [top_le_iff.mp ha,ENNReal.mul_top (ENNReal.ofReal_pos.mpr pos).ne'] at fin
    exact lt_irrefl _ fin
  have cls : volume.real (region B J ∩ ball 0 1) =
      volume.real (region B J ∩ closedBall 0 1) :=
    measureReal_congr (ae_eq_set_inter (ae_eq_refl _)
      (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball ..).le measurableSet_ball.nullMeasurableSet
        measure_closedBall_lt_top.ne))
  have det : |L.det| = 24 * vol B := by
    change |(rayMap B).det| = _
    rw [rayDet,vol,simplex_volume]
    ring
  rw [fraction,← cls,Window4.ballVolume _ zero_le_one,measureReal_def,h,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal pos.le,det,one_pow,mul_one]
  rfl

end D4.Cell.Cone
