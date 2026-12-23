-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AngleScale

@[expose] public section

/-!
# Transporting strict cells and angular fractions by affine isometries

Everything here is independent of affine independence and of the radius.
The volume equalities also apply to arbitrary measurable or nonmeasurable
test sets through measurable equivalence.
Paper: the cell score `eq:score`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Metric Set
open scoped Classical

variable {S : Finset E} {x z : E} {w : E → ℝ} {t : ℝ}

theorem Mix.map_image (h : Mix S x w t z) (f : E ≃ᵃⁱ[ℝ] E) :
    Mix (S.image f) (f x) (w ∘ f.symm) t (f z) := by
  have es (s p : E) : f.linearIsometryEquiv (s-p) = f s - f p := f.map_vsub _ _
  have e := congrArg f.linearIsometryEquiv h.translated
  rw [_root_.map_sum, es] at e
  simp_rw [_root_.map_smul, es] at e
  have hs : (∑ s ∈ S, w s) = 1-t := by linarith [h.total]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, sub_smul, one_smul] at e
  refine ⟨?_,h.nonneg,?_,?_⟩
  · intro s m
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp m
    simpa using h.pos a ha
  · rw [Finset.sum_image f.injective.injOn]
    simpa using h.total
  · rw [Finset.sum_image f.injective.injOn]
    simp only [Function.comp_apply, f.symm_apply_apply]
    rw [← sub_add_cancel (f x) (f z),← e]
    abel

theorem normal_image (S : Finset E) (f : E ≃ᵃⁱ[ℝ] E) (z : E) :
    f z ∈ normal (S.image f) ↔ z ∈ normal S := by
  constructor
  · intro h p hp
    exact (f.dist_map z p).symm.trans (h _ (Finset.mem_image_of_mem f hp))
  · intro h y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact (f.dist_map z p).trans (h p hp)

theorem mem_full_map (hx : x ∈ full S) (f : E ≃ᵃⁱ[ℝ] E) :
    f x ∈ full (S.image f) := by
  obtain ⟨w,t,z,hw,ht,hs,hz,hx⟩ := hx
  have m : Mix S x w t z := ⟨hw,ht,hs,hx⟩
  exact (m.map_image f).to_mixed fun hp => (normal_image _ _ _).mpr (hz hp)

theorem full_preimage (S : Finset E) (f : E ≃ᵃⁱ[ℝ] E) :
    f ⁻¹' full (S.image f) = full S := by
  ext a
  constructor
  · intro h
    have h' := mem_full_map (x := f a) h f.symm
    have e : (S.image f).image f.symm = S := by
      rw [Finset.image_image, show (f.symm ∘ f) = id from funext f.symm_apply_apply,
        Finset.image_id]
    rwa [e, f.symm_apply_apply] at h'
  · exact fun h => mem_full_map h f

theorem volume_preimage (f : E ≃ᵃⁱ[ℝ] E) (K : Set E) :
    volume.real (f ⁻¹' K) = volume.real K :=
  congrArg ENNReal.toReal ((isometry_volume f).measure_preimage_emb f.toHomeomorph.measurableEmbedding K)

theorem angle_preimage (f : E ≃ᵃⁱ[ℝ] E) (K : Set E) (p : E) :
    angleAt (f ⁻¹' K) p = angleAt K (f p) := by
  let F := f.linearIsometryEquiv
  have app (r : ℝ) (v : E) : f (p+r • v) = f p + r • F v := by
    have h := f.map_vadd p (r • v)
    rw [vadd_eq_add,vadd_eq_add,add_comm _ p,add_comm _ (f p),map_smul] at h
    exact h
  have eq : coneAt (f ⁻¹' K) p ∩ closedBall 0 1 = F ⁻¹' (coneAt K (f p) ∩ closedBall 0 1) := by
    ext v
    simp only [coneAt,mem_inter_iff,mem_preimage,mem_ofPred_eq,app,mem_closedBall,
      dist_zero_right, F.norm_map]
  rw [angleAt,angleAt,eq,measureReal_def,
    F.measurePreserving.measure_preimage_emb F.toHomeomorph.measurableEmbedding]
  rfl

theorem angle_image (S : Finset E) (f : E ≃ᵃⁱ[ℝ] E) (p : E) :
    angle (S.image f) (f p) = angle S p := by
  change angleAt (full (S.image f)) (f p) = angleAt (full S) p
  rw [← angle_preimage, full_preimage]

theorem volume_image_full (S : Finset E) (f : E ≃ᵃⁱ[ℝ] E) :
    volume.real (full (S.image f)) = volume.real (full S) := by
  rw [← volume_preimage f, full_preimage]

end D4.Cell
