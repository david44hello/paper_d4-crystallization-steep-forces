-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SectorReflection
public import D4Crystallization.LiCells.CellSupport

@[expose] public section

/-!
# Exact proportionality on every invariant test window

The proportionality is for every closed set of chosen normal endpoints.
In particular this includes the visible endpoints and either one of the
two normal endpoints of a four-site label. No regularity of the boundary
of the chosen subset is needed.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Filter Metric Set
open scoped Classical Topology ENNReal

variable {S X : Finset E} {W C Y : Set E}

/-- The restriction to a test window is applied before projecting to endpoints. -/
def normalsIn (S : Finset E) (W : Set E) : Measure E :=
  (volume.restrict (positive S (normal S) ∩ W)).map (tip S)

def share (S : Finset E) (Y : Set E) : ℝ :=
  if normal S = ∅ then 1 else volume.real (mixed S Y) / volume.real (full S)

theorem share_nonneg (S : Finset E) (Y : Set E) : 0 ≤ share S Y := by
  unfold share
  split
  · exact zero_le_one
  exact div_nonneg measureReal_nonneg measureReal_nonneg

variable (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
include hS hX

theorem full_finite : volume (full S) ≠ ∞ := by
  refine measure_ne_top_of_subset ?_ (measure_biUnion_ne_top S.finite_toSet
    (f := fun s => closedBall s (Real.sqrt 2)) (fun _ _ => measure_closedBall_lt_top.ne))
  intro x hx
  obtain ⟨s,hs,hd⟩ := full_sublevel hX hS hx
  exact mem_iUnion₂.mpr ⟨s,hs,mem_closedBall.mpr hd.le⟩

theorem normalsIn_apply (W : Set E) (hC : MeasurableSet C) :
    normalsIn S W C = volume (positive S (normal S ∩ C) ∩ W) := by
  rw [normalsIn,Measure.map_apply (tip_measurable hS hX) hC,
    Measure.restrict_apply ((tip_measurable hS hX) hC), ← inter_assoc, tip_slice hS hX]

theorem normalsIn_finite (W : Set E) : IsFiniteMeasure (normalsIn S W) := by
  constructor
  rw [normalsIn_apply hS hX W MeasurableSet.univ, inter_univ]
  refine lt_top_iff_ne_top.mpr (measure_ne_top_of_subset ?_ (full_finite hS hX))
  rw [full, mixed_eq]
  exact inter_subset_left.trans subset_union_right

theorem normalsIn_homogeneous (hW : Invariant S W) (m : MeasurableSet W) :
    Homogeneous (normal S) (normalsIn S W) := by
  constructor
  · rw [ae_iff]
    change normalsIn S W (normal S)ᶜ = 0
    rw [normalsIn_apply hS hX W (normal_closed _).measurableSet.compl, inter_compl_self]
    have e : positive S ∅ = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨w,t,z,_,_,_,hz,_⟩
      exact hz
    rw [e, empty_inter, measure_empty]
  · intro z hz y hy r
    rw [normalsIn_apply hS hX W measurableSet_ball, normalsIn_apply hS hX W measurableSet_ball]
    exact slice_volume hS hX hW m hz hy r

theorem normalsIn_mixed (hn : (normal S).Nonempty) (W : Set E)
    (hC : MeasurableSet C) :
    (normalsIn S W).real C = volume.real (mixed S (normal S ∩ C) ∩ W) := by
  rw [measureReal_def, normalsIn_apply hS hX W hC]
  apply measureReal_congr (μ := volume) (s := positive S (normal S ∩ C) ∩ W)
  filter_upwards [mixed_ae_positive hS hX hn (normal S ∩ C)] with x hx
  exact propext (and_congr (iff_of_eq hx.symm) Iff.rfl)

theorem mixed_cross (hY : Y ⊆ normal S) (mY : IsClosed Y)
    (hW : Invariant S W) (mW : MeasurableSet W) :
    volume.real (mixed S Y ∩ W) * volume.real (full S) =
      volume.real (mixed S Y) * volume.real (full S ∩ W) := by
  rcases eq_empty_or_nonempty (normal S) with e|hn
  · have eY : Y = ∅ := eq_empty_of_subset_empty (e ▸ hY)
    rw [full,e,eY,mul_comm]
  have := normalsIn_finite hS hX W
  have := normalsIn_finite hS hX univ
  obtain ⟨z,hz⟩ := hn
  have h := proportion (normalsIn_homogeneous hS hX hW mW)
    (normalsIn_homogeneous hS hX (invariant_univ _) MeasurableSet.univ)
    (normal_compact hS.2.1) hz mY
  have n : (normal S).Nonempty := ⟨z,hz⟩
  rw [normalsIn_mixed hS hX n W mY.measurableSet,
      normalsIn_mixed hS hX n univ MeasurableSet.univ,
      normalsIn_mixed hS hX n univ mY.measurableSet,
      normalsIn_mixed hS hX n W MeasurableSet.univ] at h
  simpa only [full,inter_eq_self_of_subset_right hY,inter_univ] using h

theorem mixed_scale (hY : Y ⊆ normal S) (mY : IsClosed Y)
    (hW : Invariant S W) (mW : MeasurableSet W) :
    volume.real (mixed S Y ∩ W) = share S Y * volume.real (full S ∩ W) := by
  rw [share]
  split
  · rename_i e
    have eY : Y = ∅ := eq_empty_of_subset_empty (e ▸ hY)
    rw [full,e,eY,one_mul]
  by_cases h : volume.real (full S) = 0
  · have le := measureReal_mono (inter_subset_left (t := W) |>.trans (mixed_mono hY))
      (full_finite hS hX)
    have e := le_antisymm (le.trans_eq h) measureReal_nonneg
    rw [e,h,div_zero,zero_mul]
  apply mul_right_cancel₀ h
  rw [mixed_cross hS hX hY mY hW mW]
  field_simp

theorem sector_scale (hW : Invariant S W) (mW : MeasurableSet W) :
    volume.real (sector X S ∩ W) =
      share S (visible X S) * volume.real (full S ∩ W) :=
  mixed_scale hS hX (fun _ h => h.1) (visible_closed _ _) hW mW

theorem sector_volume :
    volume.real (sector X S) = share S (visible X S) * volume.real (full S) := by
  simpa only [inter_univ] using sector_scale hS hX (invariant_univ S) MeasurableSet.univ

end D4.Cell
