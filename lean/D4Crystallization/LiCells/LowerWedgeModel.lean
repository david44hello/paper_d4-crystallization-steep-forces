-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerBand

@[expose] public section

/-! Three-dimensional sections of the wedge, vertex and midpoint regions.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Lower
open MeasureTheory Metric Set Real
open scoped ENNReal

abbrev Coordinates := ℝ × ℝ × Plane

def insideWedge (h q r : ℝ) : Set Coordinates :=
  {x | x.1 ∈ Ioo 0 q ∧ x.2.1 ∈ Ioo (h*(x.1/q)) (2*h-h*(x.1/q)) ∧
    ‖x.2.2‖ < height r * (x.1/q)}

def tipWedge (b k : ℝ) : Set Coordinates :=
  {x | x.1 ∈ Icc 0 1 ∧ x.2 ∈ tipBand b x.1 (cap k x.1)}

def midWedge (b : ℝ) : Set Coordinates :=
  {x | x.1 ∈ Ioo 0 1 ∧ x.2 ∈ middleBand b x.1}

def flip (x : Coordinates) : Coordinates := (-x.1,x.2)

theorem flipPreserving : MeasurePreserving flip :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure (ℝ × Plane)))

theorem insideMeasurable (h q r : ℝ) : MeasurableSet (insideWedge h q r) := by
  have m1 : Measurable (fun z : Coordinates => z.2.1) := by fun_prop
  have m2 : Measurable (fun z : Coordinates => h*(z.1/q)) := by fun_prop
  have m3 : Measurable (fun z : Coordinates => 2*h-h*(z.1/q)) := by fun_prop
  have m4 : Measurable (fun z : Coordinates => ‖z.2.2‖) := by fun_prop
  have m5 : Measurable (fun z : Coordinates => height r * (z.1/q)) := by fun_prop
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    (((measurableSet_lt m2 m1).inter (measurableSet_lt m1 m3)).inter (measurableSet_lt m4 m5))

theorem tipWedgeMeasurable (b k : ℝ) : MeasurableSet (tipWedge b k) := by
  have m1 : Measurable (fun z : Coordinates => z.2.1) := by fun_prop
  have m2 : Measurable (fun z : Coordinates => cap k z.1) := by unfold cap rib; fun_prop
  have m3 : Measurable (fun z : Coordinates => ‖z.2.2‖^2) := by fun_prop
  have m4 : Measurable (fun z : Coordinates => radiusSq b z.1 z.2.1) := by
    unfold radiusSq
    fun_prop
  exact (measurableSet_Icc.preimage measurable_fst).inter
    (((measurableSet_le measurable_const m1).inter (measurableSet_le m1 m2)).inter
      (measurableSet_le m3 m4))

theorem midWedgeMeasurable (b : ℝ) : MeasurableSet (midWedge b) := by
  have m1 : Measurable (fun z : Coordinates => z.2.1) := by fun_prop
  have m2 : Measurable (fun z : Coordinates => rib z.1) := by unfold rib; fun_prop
  have m3 : Measurable (fun z : Coordinates => ‖z.2.2‖^2) := by fun_prop
  have m4 : Measurable (fun z : Coordinates => radiusSq b z.1 z.2.1) := by
    unfold radiusSq
    fun_prop
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    (((measurableSet_lt measurable_const m1).inter (measurableSet_lt m1 m2)).inter
      (measurableSet_lt m3 m4))

theorem tipWedgeFinite (b k : ℝ) : volume (tipWedge b k) ≠ ∞ := by
  refine measure_ne_top_of_subset
    (s:=Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ closedBall (0:Plane) 1)) ?_
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).measure_lt_top.ne
  intro x hx
  have h : rib x.1 ≤ 1 := (sqrt_le_iff).mpr ⟨zero_le_one,by nlinarith [sq_nonneg x.1]⟩
  exact ⟨hx.1,⟨hx.2.1.1, (hx.2.1.2.trans (min_le_right _ _)).trans h⟩,bandRadius hx.2.2⟩

theorem insideMeasure {h q r : ℝ} (hh : 0 < h) (hq : 0 < q) (hr : 0 ≤ 2-r^2) :
    volume.real (insideWedge h q r) = wedgeVolume h q r := by
  unfold wedgeVolume
  refine slices (insideMeasurable h q r) hq.le (fun _ h => Ioo_subset_Icc_self h.1) ?_
  intro t ht
  let J := Ioo (h*(t/q)) (2*h-h*(t/q))
  let B := ball (0:Plane) (height r * (t/q))
  have eq : Prod.mk t ⁻¹' insideWedge h q r = J ×ˢ B := by
    ext z
    simp [insideWedge,J,B,ht.1,ht.2,mem_ball]
  rw [eq,Measure.volume_eq_prod]
  refine ⟨?_, ?_⟩
  · rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by unfold J; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      measure_ball_lt_top
  · have hq' := (div_lt_one hq).mpr ht.2
    have j : h*(t/q) ≤ 2*h-h*(t/q) := by nlinarith
    have hp : 0 ≤ height r * (t/q) := mul_nonneg (sqrt_nonneg _) (div_nonneg ht.1.le hq.le)
    rw [measureReal_prod_prod,volume_real_Ioo_of_le j,planeMeasure hp, mul_pow, height, sq_sqrt hr]
    ring

theorem tipWedgeMeasure {b k : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hk : 0 ≤ k) :
    volume.real (tipWedge b k) = wedgeVertex b k := by
  unfold wedgeVertex
  refine slices (tipWedgeMeasurable b k) zero_le_one (fun _ h => h.1) ?_
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hc : cap k t ∈ Icc 0 (rib t) :=
    ⟨le_min (mul_nonneg hk ht.1.le) (sqrt_nonneg _),min_le_right _ _⟩
  have eq : Prod.mk t ⁻¹' tipWedge b k = tipBand b t (cap k t) := by
    ext z
    simp [tipWedge,ht'.1,ht'.2]
  rw [eq]
  exact ⟨tipBandFinite _ _ _,tipBandMeasure hb hb' ht' hc⟩

theorem midWedgeMeasure {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    2 * volume.real (midWedge b) = wedgeMiddle b := by
  unfold wedgeMiddle
  congr 1
  refine slices (midWedgeMeasurable b) zero_le_one (fun _ h => Ioo_subset_Icc_self h.1) ?_
  intro t ht
  have eq : Prod.mk t ⁻¹' midWedge b = middleBand b t := by
    ext z
    simp [midWedge,ht.1,ht.2]
  rw [eq]
  exact ⟨middleBandFinite _ _,middleBandMeasure hb hb' (Ioo_subset_Icc_self ht)⟩

end D4.Lower
