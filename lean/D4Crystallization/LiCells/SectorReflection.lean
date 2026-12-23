-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SectorEndpoint
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Symmetry of normal slices about labelled vertices

Reflecting in the perpendicular bisector interchanges any two normal
endpoints. It fixes every site of the label and preserves four-volume.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Metric Set AffineSubspace EuclideanGeometry
open scoped Topology ENNReal
variable {S : Finset E} {z y x : E} {w : E → ℝ} {t : ℝ}

theorem isometry_volume (f : E ≃ᵃⁱ[ℝ] E) : MeasurePreserving f volume volume := by
  have e : (f : E → E) = (· + f 0) ∘ (f.linearIsometryEquiv : E → E) := by
    funext x
    simpa only [vadd_eq_add, add_zero, Function.comp_apply] using f.map_vadd (0:E) x
  rw [e]
  exact (measurePreserving_add_right volume (f 0)).comp f.linearIsometryEquiv.measurePreserving

theorem Mix.map (h : Mix S x w t z) {f : E ≃ᵃⁱ[ℝ] E} (hf : ∀ s ∈ S, f s = s) :
    Mix S (f x) w t (f z) := by
  have es (s p : E) : f.linearIsometryEquiv (s-p) = f s - f p := f.map_vsub _ _
  have e := congrArg f.linearIsometryEquiv h.translated
  rw [_root_.map_sum, es] at e
  simp_rw [_root_.map_smul, es] at e
  have hs : (∑ s ∈ S, w s) = 1-t := by linarith [h.total]
  rw [Finset.sum_congr rfl (fun s hm => congrArg (fun u => w s • (u-f z)) (hf s hm))] at e
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, sub_smul, one_smul] at e
  refine ⟨h.pos,h.nonneg,h.total,?_⟩
  rw [← sub_add_cancel (f x) (f z), ← e]
  abel

theorem exists_flip (hz : z ∈ normal S) (hy : y ∈ normal S) :
    ∃ f : E ≃ᵃⁱ[ℝ] E, (∀ s ∈ S, f s = s) ∧ f z = y ∧ Function.Involutive f := by
  let A := perpBisector z y
  have h : midpoint ℝ z y ∈ A := midpoint_mem_perpBisector _ _
  have : Nonempty A := ⟨⟨_,h⟩⟩
  refine ⟨reflection A,fun s hs => (reflection_eq_self_iff s).mpr ?_,?_,reflection_involutive _⟩
  · exact mem_perpBisector_iff_dist_eq'.mpr ((hz s hs).trans (hy s hs).symm)
  · have hv : (z -ᵥ midpoint ℝ z y : E) ∈ A.directionᗮ := by
      rw [show A = _ from rfl, direction_perpBisector, Submodule.orthogonal_orthogonal,
        left_vsub_midpoint, show (z -ᵥ y : E) = -(y -ᵥ z : E) by simp]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
    have e := reflection_orthogonal_vadd h hv
    rw [vsub_vadd, neg_vsub_eq_vsub_rev, midpoint_vsub_left, ← right_vsub_midpoint,
      vsub_vadd] at e
    exact e

theorem flip_slice {f : E ≃ᵃⁱ[ℝ] E} (hf : ∀ s ∈ S, f s = s)
    (hzy : f z = y) (r : ℝ) {x : E} (hx : x ∈ positive S (normal S ∩ ball z r)) :
    f x ∈ positive S (normal S ∩ ball y r) := by
  obtain ⟨w,t,a,hp,ht,hs,⟨ha,hd⟩,hx⟩ := hx
  have m := (show Mix S x w t a from ⟨hp,(mem_Ioi.mp ht).le,hs,hx⟩).map hf
  refine ⟨w,t,f a,hp,ht,hs,⟨?_,?_⟩,m.value⟩
  · intro s hs
    rw [← hf s hs, f.dist_map, ha s hs]
  · rw [mem_ball, ← hzy, f.dist_map]
    exact hd

def Invariant (S : Finset E) (W : Set E) : Prop :=
  ∀ f : E ≃ᵃⁱ[ℝ] E, (∀ s ∈ S, f s = s) → ∀ x, f x ∈ W ↔ x ∈ W

theorem invariant_univ (S : Finset E) : Invariant S univ := fun _ _ _ => Iff.rfl

theorem invariant_at (hv : ∀ f : E ≃ᵃⁱ[ℝ] E, (∀ s ∈ S, f s = s) → f x = x)
    (r : ℝ) : Invariant S (closedBall x r) := by
  intro f hf a
  rw [mem_closedBall, ← hv f hf, f.dist_map, hv f hf, mem_closedBall]

theorem slice_volume {X : Finset E} (hS : legal X S)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    {W : Set E} (hw : Invariant S W) (m : MeasurableSet W)
    (hz : z ∈ normal S) (hy : y ∈ normal S) (r : ℝ) :
    volume (positive S (normal S ∩ ball z r) ∩ W) =
      volume (positive S (normal S ∩ ball y r) ∩ W) := by
  obtain ⟨f,hf,hzy,inv⟩ := exists_flip hz hy
  have hyz : f y = z := by rw [← hzy, inv]
  have e : (positive S (normal S ∩ ball z r) ∩ W) =
      f ⁻¹' (positive S (normal S ∩ ball y r) ∩ W) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, hw f hf x]
    apply and_congr_left
    intro _
    constructor
    · exact flip_slice hf hzy r
    · intro h
      simpa only [inv x] using flip_slice hf hyz r h
  rw [e]
  apply (isometry_volume f).measure_preimage
  rw [← tip_slice hS hX]
  exact (((tip_measurable hS hX) measurableSet_ball).inter
    (positive_measurable S (normal_closed _)) |>.inter m).nullMeasurableSet

end D4.Cell
