-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SectorMeasurable
public import D4Crystallization.LiCells.CellDual

@[expose] public section

/-!
# The normal endpoint as a measurable map

All positive representations agree on their endpoint. This follows from the
empty-ball gap with the set of competing sites reduced to the labelled sites.
The exceptional simplex is null exactly when this proof needs it.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

variable {S X : Finset E} {C Y : Set E} {x z : E}

def Ends (S : Finset E) (x z : E) : Prop :=
  z ∈ normal S ∧ ∃ (w : E → ℝ) (t : ℝ), 0 < t ∧ Mix S x w t z

def tip (S : Finset E) (x : E) : E := by
  classical
  exact if h : ∃ z, Ends S x z then h.choose else 0

theorem positive_iff (hY : Y ⊆ normal S) :
    x ∈ positive S Y ↔ ∃ z ∈ Y, Ends S x z := by
  constructor
  · rintro ⟨w,t,z,hw,ht,hs,hz,hx⟩
    exact ⟨z,hz,hY hz,w,t,ht,hw,(mem_Ioi.mp ht).le,hs,hx⟩
  · rintro ⟨z,hz,_,w,t,ht,h⟩
    exact ⟨w,t,z,h.pos,ht,h.total,hz,h.value⟩

theorem tip_ends (hx : x ∈ positive S (normal S)) : Ends S x (tip S x) := by
  obtain ⟨z,_,hz⟩ := (positive_iff (Subset.refl _)).mp hx
  have h := (show ∃ z, Ends S x z from ⟨z,hz⟩)
  rw [tip, dif_pos h]
  exact h.choose_spec

theorem tip_else (hx : x ∉ positive S (normal S)) : tip S x = 0 := by
  have hn : ¬∃ z, Ends S x z := by
    rintro ⟨z,hz⟩
    exact hx ((positive_iff (Subset.refl _)).mpr ⟨z,hz.1,hz⟩)
  rw [tip,dif_neg hn]

variable (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
include hS hX

theorem Ends.tip_eq (h : Ends S x z) : tip S x = z := by
  have hx := (positive_iff (Subset.refl _)).mpr ⟨z,h.1,h⟩
  obtain ⟨hz,w,t,ht,h⟩ := h
  obtain ⟨hy,v,u,hu,g⟩ := tip_ends hx
  exact (g.unique_endpoint h hS hX hu hy (fun _ => hz)).1

theorem tip_slice (C : Set E) :
    tip S ⁻¹' C ∩ positive S (normal S) = positive S (normal S ∩ C) := by
  ext x
  constructor
  · rintro ⟨h,hx⟩
    exact (positive_iff inter_subset_left).mpr ⟨tip S x,⟨(tip_ends hx).1,h⟩,tip_ends hx⟩
  · intro h
    obtain ⟨z,hz,k⟩ := (positive_iff inter_subset_left).mp h
    refine ⟨?_,positive_mono inter_subset_left h⟩
    rw [mem_preimage, k.tip_eq hS hX]
    exact hz.2

theorem tip_measurable : Measurable (tip S) := by
  apply measurable_of_isClosed
  intro C hC
  let A := positive S (normal S)
  have mA : MeasurableSet A := positive_measurable _ (normal_closed _)
  have h : tip S ⁻¹' C = positive S (normal S ∩ C) ∪ (Aᶜ ∩ (fun _ : E => (0:E)) ⁻¹' C) := by
    rw [← tip_slice hS hX C]
    ext x
    by_cases hx : x ∈ A
    · simp [show x ∈ positive S (normal S) from hx,hx]
    · simp [show x ∉ positive S (normal S) from hx,hx,tip_else hx]
  rw [h]
  exact (positive_measurable S ((normal_closed _).inter hC)).union
    (mA.compl.inter (measurable_const hC.measurableSet))

theorem stalled_null (hn : (normal S).Nonempty) : volume (stalled S) = 0 := by
  have ht : affineSpan ℝ (S : Set E) ≠ ⊤ := by
    obtain ⟨z,hz⟩ := hn
    obtain ⟨c,r,hc⟩ := hS.centre hX
    intro he
    exact hc.normal_ne hz (hc.unique (by rw [he]; trivial) hz).symm
  apply measure_mono_null _ (Measure.addHaar_affineSubspace volume _ ht)
  rintro x ⟨w,t,z,hw,ht,hs,_,hx⟩
  have e : t = 0 := ht
  rw [e, add_zero] at hs
  rw [e, zero_smul, add_zero] at hx
  have h := affineCombination_mem_affineSpan_image hs
    (s' := (S : Set E)) (fun _ h hn => False.elim (hn h)) (id : E → E)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs, image_id] at h
  rw [hx]
  exact h

theorem mixed_ae_positive (hn : (normal S).Nonempty) (Y : Set E) :
    mixed S Y =ᵐ[volume] positive S Y := by
  rw [mixed_eq]
  have h : ∀ᵐ x ∂volume, x ∉ stalled S := by
    simp only [ae_iff, not_not, ofPred_mem_eq]
    exact stalled_null hS hX hn
  filter_upwards [h] with x hx
  exact propext (or_iff_right hx)

end D4.Cell
