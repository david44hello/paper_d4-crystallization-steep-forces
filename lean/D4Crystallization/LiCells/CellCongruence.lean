-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellTransport
public import D4Crystallization.LiCells.FourDouble

@[expose] public section

/-!
# The labelled full score is determined by the distance matrix

A finite distance-preserving correspondence in Euclidean space extends
along one point at a time. Each step uses only the reflection in the
perpendicular bisector of the remaining discrepancy. This handles
repeated indices and affine degeneracy without extra assumptions.
Paper: the cell score `eq:score`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Metric Set EuclideanGeometry AffineSubspace
open scoped Classical

variable {S : Finset E} {e : Finset E}

theorem flip_points (x y : E) :
    ∃ f : E ≃ᵃⁱ[ℝ] E, f x = y ∧ ∀ p, dist x p = dist y p → f p = p := by
  let A := perpBisector x y
  have h : midpoint ℝ x y ∈ A := midpoint_mem_perpBisector _ _
  have : Nonempty A := ⟨⟨_,h⟩⟩
  refine ⟨reflection A,?_,fun p hp => (reflection_eq_self_iff p).mpr
    (mem_perpBisector_iff_dist_eq'.mpr hp)⟩
  have hv : (x -ᵥ midpoint ℝ x y : E) ∈ A.directionᗮ := by
    rw [show A = _ from rfl, direction_perpBisector, Submodule.orthogonal_orthogonal,
      left_vsub_midpoint, show (x -ᵥ y : E) = -(y -ᵥ x : E) by simp]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
  have eq := reflection_orthogonal_vadd h hv
  rw [vsub_vadd, neg_vsub_eq_vsub_rev, midpoint_vsub_left, ← right_vsub_midpoint,
    vsub_vadd] at eq
  exact eq

theorem extend_sites {ι : Type*} (u v : ι → E) (h : ∀ i j, dist (u i) (u j) = dist (v i) (v j))
    (I : Finset ι) : ∃ f : E ≃ᵃⁱ[ℝ] E, ∀ i ∈ I, f (u i) = v i := by
  induction I using Finset.induction_on with
  | empty => exact ⟨AffineIsometryEquiv.refl ℝ E,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg,fix⟩ := flip_points (f (u i)) (v i)
    refine ⟨f.trans g,?_⟩
    intro j hj
    change g (f (u j)) = v j
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hg
    · rw [hf j hj]
      apply fix
      rw [← hf j hj, f.dist_map, h, hf j hj]

theorem image_edgeWeight (f : E ≃ᵃⁱ[ℝ] E) (he : e ∈ Physical.edges S) :
    Physical.edgeWeight (e.image f) = Physical.edgeWeight e := by
  obtain ⟨x,_,y,_,ne,rfl,_⟩ := Physical.edge_parts he
  rw [Finset.image_insert,Finset.image_singleton,Physical.edgeWeight_pair (f.injective.ne ne),
    Physical.edgeWeight_pair ne,f.dist_map]

theorem image_mid (f : E ≃ᵃⁱ[ℝ] E) (he : e ∈ Physical.edges S) :
    mid (e.image f) = f (mid e) := by
  obtain ⟨x,_,y,_,ne,rfl,_⟩ := Physical.edge_parts he
  rw [Finset.image_insert,Finset.image_singleton,mid_pair (f.injective.ne ne),mid_pair ne]
  exact (f.toAffineEquiv.map_midpoint x y).symm

theorem image_edges (S : Finset E) (f : E ≃ᵃⁱ[ℝ] E) :
    Physical.edges (S.image f) = (Physical.edges S).image (fun e => e.image f) := by
  ext e
  constructor
  · intro he
    obtain ⟨x,hx,y,hy,ne,rfl,d⟩ := Physical.edge_parts he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [f.dist_map] at d
    exact Finset.mem_image.mpr ⟨{a,b},Physical.pair_edge ha hb (ne_of_apply_ne _ ne) d,
      by simp⟩
  · intro he
    obtain ⟨e,m,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨sub,n,pos⟩ := Physical.mem_edges.mp m
    exact Physical.mem_edges.mpr ⟨Finset.image_subset_image sub,
      (Finset.card_image_of_injective e f.injective).trans n,pos.trans_eq (image_edgeWeight f m).symm⟩

theorem fullScore_image (S : Finset E) (f : E ≃ᵃⁱ[ℝ] E) :
    fullScore (S.image f) = fullScore S := by
  rw [fullScore,fullScore,volume_image_full,image_edges,
    Finset.sum_image f.injective.injOn, Finset.sum_image (Finset.image_injective f.injective).injOn]
  simp_rw [angle_image]
  congr 2
  refine Finset.sum_congr rfl fun e he => ?_
  rw [image_edgeWeight f he,image_mid f he,angle_image]

theorem fullScore_congr {ι : Type*} [Fintype ι] (u v : ι → E)
    (h : ∀ i j, dist (u i) (u j) = dist (v i) (v j)) :
    fullScore (Finset.univ.image u) = fullScore (Finset.univ.image v) := by
  obtain ⟨f,hf⟩ := extend_sites u v h Finset.univ
  have eq : f ∘ u = v := funext fun i => hf i (Finset.mem_univ _)
  rw [← fullScore_image (Finset.univ.image u) f, Finset.image_image,eq]

end D4.Cell
