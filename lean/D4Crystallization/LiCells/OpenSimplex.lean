-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LabelledPoints
public import D4Crystallization.LiCells.SectorMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Open simplices given by strict barycentric weights. An affine map
`x ↦ b + L x` sends an open simplex to the open simplex on the image
vertices and scales its volume by `|det L|`. For distinct vertices the
stalled piece of the labelled cell is the open simplex, and reindexing a
frame does not change it.
Paper: simplex facts used for the score `eq:score` and the splits of `signs:split`.
-/

noncomputable section
namespace D4.Cell.Deformation
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal Pointwise

abbrev Endo := E →L[ℝ] E
def shift (b : E) (L : Endo) (x : E) := b + L x
lemma volume_linear (L : Endo) (K : Set E) :
    volume.real (L '' K) = |L.det| * volume.real K := by
  simp only [measureReal_def, Measure.addHaar_image_continuousLinearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

lemma volume_shift (b : E) (L : Endo) (K : Set E) :
    volume.real (shift b L '' K) = |L.det| * volume.real K := by
  rw [← volume_linear, show shift b L = (b + ·) ∘ L from rfl, image_comp]
  simp only [measureReal_def,image_add_left,measure_preimage_add]

end D4.Cell.Deformation

namespace D4.Cell.Deformation
open MeasureTheory Filter Set
open scoped Topology Classical

variable {I : Type*} [Fintype I] {α : Type*} {l : Filter α}
    {v : I → E} {V : α → I → E}

def coefficient (B : AffineBasis I ℝ E) (i : I) : E →L[ℝ] ℝ :=
  (B.coord i).linear.toContinuousLinearMap

omit [Fintype I] in
lemma coeff_eq (B : AffineBasis I ℝ E) (i : I) (x : E) :
    coefficient B i x = B.coord i x - B.coord i 0 := by
  have h := (B.coord i).linearMap_vsub x 0
  simp only [vsub_eq_sub,sub_zero] at h
  exact h

/-- The body represented by strict barycentric weights, without site reindexing. -/
def openSimplex (v : I → E) : Set E :=
  {x | ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ x = ∑ i, w i • v i}

lemma points_sum (hv : Function.Injective v) {M : Type*} [AddCommMonoid M] (f : E → M) :
    (∑ p ∈ points v, f p) = ∑ i, f (v i) := by
  rw [points,Finset.sum_image hv.injOn]

lemma stalled_eq (hv : Function.Injective v) : stalled (points v) = openSimplex v := by
  ext x
  constructor
  · rintro ⟨w,t,z,hp,ht,hs,_,hx⟩
    have et : t = 0 := ht
    rw [points_sum hv, et, add_zero] at hs
    rw [points_sum hv (fun p => w p • p), et, zero_smul, add_zero] at hx
    exact ⟨fun i => w (v i), fun i => hp _ (mem_points.mpr ⟨i,rfl⟩), hs, hx⟩
  · rintro ⟨a,hp,hs,hx⟩
    let w := Function.extend v a (fun _ => (0:ℝ))
    have ew (i : I) : w (v i) = a i := hv.extend_apply _ _ _
    refine ⟨w,0,0,?_,rfl,?_,mem_univ _,?_⟩
    · intro p hp'
      obtain ⟨i,rfl⟩ := mem_points.mp hp'
      rw [ew]
      exact hp i
    · simpa only [points_sum hv,ew,add_zero] using hs
    · rw [points_sum hv (fun p => w p • p), zero_smul, add_zero]
      simpa only [ew] using hx

theorem image_simplex (b : E) (L : Endo) (v : I → E) :
    shift b L '' openSimplex v = openSimplex (shift b L ∘ v) := by
  have sum (w : I → ℝ) (hw : (∑ i, w i) = 1) :
      shift b L (∑ i, w i • v i) = ∑ i, w i • (shift b L ∘ v) i := by
    simp only [shift,Function.comp_apply,map_sum,map_smul,smul_add,
      Finset.sum_add_distrib,← Finset.sum_smul,hw,one_smul]
  ext y
  constructor
  · rintro ⟨_,⟨w,hp,hw,rfl⟩,rfl⟩
    exact ⟨w,hp,hw,sum w hw⟩
  · rintro ⟨w,hp,hw,rfl⟩
    exact ⟨_,⟨w,hp,hw,rfl⟩,sum w hw⟩

end D4.Cell.Deformation

namespace D4.Cell.Gram
open MeasureTheory Deformation SphereGram Real
open scoped Classical

variable {I : Type*} [Fintype I]

lemma simplex_reindex (B : AffineBasis I ℝ E) (e : Equiv.Perm I) :
    openSimplex (B.reindex e) = openSimplex B := by
  have h : points (B.reindex e) = points B := by
    ext p
    rw [mem_points,mem_points]
    exact ⟨fun ⟨i,hi⟩ => ⟨e.symm i,hi⟩, fun ⟨i,hi⟩ => ⟨e i,by simpa using hi⟩⟩
  rw [← stalled_eq (B.reindex e).ind.injective,← stalled_eq B.ind.injective,h]

end D4.Cell.Gram
