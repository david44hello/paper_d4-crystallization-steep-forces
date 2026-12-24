-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellLabel
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Proportionality of two finite measures homogeneous on a compact set

The needed symmetry is just that balls of a fixed radius about points of the
set have equal mass. This works for discrete two-point fibres as well.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

variable {Z : Set E} {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

structure Homogeneous (Z : Set E) (μ : Measure E) : Prop where
  supported : ∀ᵐ z ∂μ, z ∈ Z
  sameBall : ∀ z ∈ Z, ∀ w ∈ Z, ∀ r : ℝ, μ (ball z r) = μ (ball w r)

def nearPairs (r : ℝ) (C : Set E) : Set (E × E) :=
  {p | p.1 ∈ C ∧ dist p.2 p.1 < r}

theorem measurable_nearPairs {C : Set E} (hC : MeasurableSet C) (r : ℝ) :
    MeasurableSet (nearPairs r C) :=
  (measurable_fst hC).inter (isOpen_lt (continuous_snd.dist continuous_fst)
    continuous_const).measurableSet

omit [IsFiniteMeasure μ] in
theorem nearPairs_volume (hμ : Homogeneous Z μ) (hν : Homogeneous Z ν)
    {z : E} (hz : z ∈ Z) (r : ℝ) {C : Set E} (hC : MeasurableSet C) :
    (μ.prod ν) (nearPairs r C) = ν (ball z r) * μ C := by
  rw [Measure.prod_apply (measurable_nearPairs hC r)]
  rw [← setLIntegral_const C (ν (ball z r)), ← lintegral_indicator hC]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ.supported] with x hx
  by_cases hc : x ∈ C
  · have e : Prod.mk x ⁻¹' nearPairs r C = ball x r := by
      ext y
      simp [nearPairs, hc, mem_ball]
    rw [e, indicator_of_mem hc, hν.sameBall x hx z hz]
  · have e : Prod.mk x ⁻¹' nearPairs r C = ∅ := by
      ext y
      simp [nearPairs, hc]
    rw [e, indicator_of_notMem hc, measure_empty]

omit [IsFiniteMeasure μ] in
theorem nearPairs_real (hμ : Homogeneous Z μ) (hν : Homogeneous Z ν)
    {z : E} (hz : z ∈ Z) (r : ℝ) {C : Set E} (hC : MeasurableSet C) :
    (μ.prod ν).real (nearPairs r C) = ν.real (ball z r) * μ.real C := by
  simp only [measureReal_def, nearPairs_volume hμ hν hz r hC, ENNReal.toReal_mul]

theorem nearPairs_le (hμ : Homogeneous Z μ) (hν : Homogeneous Z ν)
    {z : E} (hz : z ∈ Z) (r : ℝ) {C D : Set E} (hC : MeasurableSet C)
    (hD : MeasurableSet D) (h : thickening r C ⊆ D) :
    ν.real (ball z r) * μ.real C ≤ μ.real (ball z r) * ν.real D := by
  rw [← nearPairs_real hμ hν hz r hC, ← nearPairs_real hν hμ hz r hD]
  have e : (ν.prod μ) (nearPairs r D) = (μ.prod ν) (Prod.swap ⁻¹' nearPairs r D) := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap (measurable_nearPairs hD _)]
  rw [measureReal_def (μ := ν.prod μ), e]
  apply measureReal_mono (μ := μ.prod ν) (s₂ := Prod.swap ⁻¹' nearPairs r D)
  rintro ⟨x,y⟩ ⟨hx,hd⟩
  exact ⟨h (mem_thickening_iff.mpr ⟨x,hx,hd⟩), (dist_comm x y).trans_lt hd⟩

theorem ball_proportions (hμ : Homogeneous Z μ) (hν : Homogeneous Z ν)
    {z : E} (hz : z ∈ Z) (r : ℝ) :
    ν.real (ball z r) * μ.real univ = μ.real (ball z r) * ν.real univ :=
  le_antisymm (nearPairs_le hμ hν hz r MeasurableSet.univ MeasurableSet.univ (subset_univ _))
    (nearPairs_le hν hμ hz r MeasurableSet.univ MeasurableSet.univ (subset_univ _))

theorem Homogeneous.ball_pos (hμ : Homogeneous Z μ) (hZ : IsCompact Z)
    (hu : 0 < μ.real univ) {z : E} (hz : z ∈ Z) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (ball z r) := by
  obtain ⟨s,hs,fs,net⟩ := Metric.finite_approx_of_totallyBounded hZ.totallyBounded r hr
  have uu : μ.real univ = μ.real Z := by
    unfold Measure.real
    congr 1
    apply measure_congr
    filter_upwards [hμ.supported] with x hx
    exact propext ⟨fun _ => hx, fun _ => mem_univ x⟩
  have q := measureReal_biUnion_finset_le (μ := μ) fs.toFinset (fun x => ball x r)
  rw [← fs.coe_toFinset] at net
  have p := (hu.trans_eq uu).trans_le ((measureReal_mono net (measure_ne_top μ _)).trans q)
  by_contra! h
  refine p.not_ge (Finset.sum_nonpos fun x hx => ?_)
  simp only [measureReal_def, hμ.sameBall x (hs (fs.mem_toFinset.mp hx)) z hz]
  exact h

theorem proportion_le (hμ : Homogeneous Z μ) (hν : Homogeneous Z ν)
    (hZ : IsCompact Z) {z : E} (hz : z ∈ Z) {C : Set E} (hC : IsClosed C) :
    μ.real C * ν.real univ ≤ ν.real C * μ.real univ := by
  by_cases hm : 0 < μ.real univ
  · have lim : Tendsto (fun r => ν.real (thickening r C)) (𝓝[>] 0) (𝓝 (ν.real C)) :=
      (ENNReal.tendsto_toReal (measure_ne_top ν C)).comp
        (tendsto_measure_thickening_of_isClosed ⟨1,one_pos,measure_ne_top _ _⟩ hC)
    apply ge_of_tendsto (lim.mul_const (μ.real univ))
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    apply le_of_mul_le_mul_left _ (hμ.ball_pos hZ hm hz hr)
    have l := nearPairs_le hμ hν hz r hC.measurableSet isOpen_thickening.measurableSet
      (Subset.refl _)
    calc
      _ = (μ.real (ball z r) * ν.real univ) * μ.real C := by ring
      _ ≤ _ := by
        rw [← ball_proportions hμ hν hz r]
        linarith only [mul_le_mul_of_nonneg_right l (measureReal_nonneg (μ := μ) (s := univ))]
  · have e := le_antisymm (le_of_not_gt hm) measureReal_nonneg
    have f := le_antisymm ((measureReal_mono (μ := μ) (subset_univ C)).trans_eq e)
      measureReal_nonneg
    simp [e,f]

theorem proportion (hμ : Homogeneous Z μ) (hν : Homogeneous Z ν)
    (hZ : IsCompact Z) {z : E} (hz : z ∈ Z) {C : Set E} (hC : IsClosed C) :
    μ.real C * ν.real univ = ν.real C * μ.real univ :=
  le_antisymm (proportion_le hμ hν hZ hz hC) (proportion_le hν hμ hZ hz hC)

end D4.Cell
