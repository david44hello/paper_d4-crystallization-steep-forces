-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.RectLinear
public import D4Crystallization.Core.RectPieces
public import D4Crystallization.Core.RectTools

/-!
# Rectifiable sets: compact pieces with frames
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- Disjoint compact pieces `K i` of `T` with linear frames `M i`. For `i ∈ J` the map `M i ∘ φ⁻¹` is a chart, the frames of the
other pieces have a small determinant. -/
structure Frames {n : ℕ} (φ : E4 → En n) (T : Set E4) (ε : ℝ) (K : ℕ → Set E4) (M : ℕ → E4 ≃L[ℝ] E4) (J : Set ℕ) : Prop where
  compact : ∀ i, IsCompact (K i)
  subset : ∀ i, K i ⊆ T
  disjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  null : volume (T \ ⋃ i, K i) = 0
  upper : ∀ i, ∀ t ∈ K i, ∀ t' ∈ K i, ‖φ t - φ t'‖ ≤ (1 + ε) * ‖M i t - M i t'‖
  lower : ∀ i ∈ J, ∀ t ∈ K i, ∀ t' ∈ K i, ‖M i t - M i t'‖ ≤ (1 + ε) * ‖φ t - φ t'‖
  det : ∀ i, i ∉ J → |LinearMap.det (M i : E4 →ₗ[ℝ] E4)| ≤ ε

theorem exists_frames {n : ℕ} (φ : E4 → En n) (κ : ℝ≥0) (hφ : LipschitzWith κ φ) (T : Set E4) (hT : IsCompact T) (ε : ℝ)
    (hε : 0 < ε) : ∃ (K : ℕ → Set E4) (M : ℕ → E4 ≃L[ℝ] E4) (J : Set ℕ), Frames φ T ε K M J := by
  choose M ρ hρ h1 h2 h3 using fun L : E4 →L[ℝ] En n => linear_frame L ε hε
  obtain ⟨K, L, hK, hKT, hdisj, hnull, happ⟩ := rect_pieces φ κ hφ T hT ρ hρ
  refine ⟨K, fun i => M (L i), {i | Function.Injective (L i)}, hK, hKT, hdisj, hnull, ?_, ?_, fun i hi => h3 (L i) hi⟩
  · intro i t ht t' ht'
    rw [← map_sub]
    exact h1 (L i) (t - t') _ (happ i t ht t' ht')
  · intro i hi t ht t' ht'
    rw [← map_sub]
    exact h2 (L i) hi (t - t') _ (happ i t ht t' ht')

namespace Frames

variable {n : ℕ} {φ : E4 → En n} {T : Set E4} {ε : ℝ} {K : ℕ → Set E4} {M : ℕ → E4 ≃L[ℝ] E4} {J : Set ℕ}

theorem tsum_volume_le (h : Frames φ T ε K M J) : ∑' i, volume (K i) ≤ volume T := by
  rw [← measure_iUnion (fun i j hij => h.disjoint i j hij) fun i => (h.compact i).measurableSet]
  exact measure_mono (Set.iUnion_subset h.subset)

/-- The image of a part of a piece has at most the measure of its image under the frame. -/
theorem image_le (h : Frames φ T ε K M J) (hε : 0 ≤ ε) (i : ℕ) (B : Set E4) (hB : B ⊆ K i) :
    (μHE[4] : Measure (En n)) (φ '' B) ≤ ENNReal.ofReal ((1 + ε) ^ 4) * volume (M i '' B) := by
  have himage : φ '' B = (fun x => φ ((M i).symm x)) '' (M i '' B) := by
    rw [Set.image_image]
    exact Set.image_congr fun t _ => by simp
  rw [himage, ← hausdorff_eq_volume]
  refine hausdorff_image_le (by positivity) ?_
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  simpa using h.upper i t (hB ht) t' (hB ht')

/-- The converse for a piece with a chart. -/
theorem volume_le (h : Frames φ T ε K M J) (hε : 0 ≤ ε) {i : ℕ} (hi : i ∈ J) (B : Set E4) (hB : B ⊆ K i) :
    volume (M i '' B) ≤ ENNReal.ofReal ((1 + ε) ^ 4) * (μHE[4] : Measure (En n)) (φ '' B) := by
  classical
  have hinj : Set.InjOn φ B := by
    intro t ht t' ht' heq
    have h1 := h.lower i hi t (hB ht) t' (hB ht')
    rw [heq, sub_self, norm_zero, mul_zero] at h1
    exact (M i).injective (sub_eq_zero.mp (norm_le_zero_iff.mp h1))
  have himage : M i '' B = (fun x => M i (Function.invFunOn φ B x)) '' (φ '' B) := by
    rw [Set.image_image]
    exact Set.image_congr fun t ht => by rw [hinj.leftInvOn_invFunOn ht]
  rw [himage, ← hausdorff_eq_volume]
  refine hausdorff_image_le (by positivity) ?_
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  simp only [hinj.leftInvOn_invFunOn ht, hinj.leftInvOn_invFunOn ht']
  exact h.lower i hi t (hB ht) t' (hB ht')

end Frames

end D4Crystallization
