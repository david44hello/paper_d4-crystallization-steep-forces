-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.MixedSector_Score
public import D4Crystallization.Core.MixedSector_Dual
public import D4Crystallization.Core.SlabStability

/-!
# Pieces of a sector in which an axis is missing
-/

@[expose] public section
noncomputable section
namespace D4Crystallization.MixedSector

open Real MeasureTheory Filter Metric
open scoped ENNReal Classical InnerProductSpace
open _root_.D4.Cell

/-- The points of the label `S` are within `ε` of `c + a s`, and the vectors `a s` have norm `√2` and are
pairwise orthogonal or opposite. -/
structure Frame (S : Finset E4) (c : E4) (a : E4 → E4) (ε : ℝ) : Prop where
  near : ∀ s ∈ S, ‖s - c - a s‖ ≤ ε
  norm : ∀ s ∈ S, ‖a s‖ ^ 2 = 2
  ortho : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ⟪a s, a t⟫_ℝ = 0 ∨ a t = -a s

lemma exists_perp (T : Finset E4) (hT : T.card ≤ 3) : ∃ e : E4, ‖e‖ = 1 ∧ ∀ t ∈ T, ⟪e, t⟫_ℝ = 0 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ (T : Set E4)) ≤ 3 := (finrank_span_finset_le_card T).trans hT
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (T : Set E4))
  have h3 : Module.finrank ℝ E4 = 4 := by simp [E4]
  have h4 : (Submodule.span ℝ (T : Set E4))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  refine ⟨‖y‖⁻¹ • y, ?_, fun t ht => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  · rw [real_inner_smul_left, Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span ht) hy, mul_zero]

/-- A linear bound for the generators passes to the points of the sector. -/
lemma mixed_slab {S : Finset E4} {Z : Set E4} {p e u : E4} {κ : ℝ}
    (hs : ∀ s ∈ S, |⟪e, s - p⟫_ℝ| ≤ κ * ⟪u, s - p⟫_ℝ) (hz : ∀ z ∈ Z, |⟪e, z - p⟫_ℝ| ≤ κ * ⟪u, z - p⟫_ℝ)
    {x : E4} (hx : x ∈ mixed S Z) : |⟪e, x - p⟫_ℝ| ≤ κ * ⟪u, x - p⟫_ℝ := by
  obtain ⟨w, t, z, hw, ht, h1, hzt, rfl⟩ := hx
  have e1 : (∑ s ∈ S, w s • s) + t • z - p = (∑ s ∈ S, w s • (s - p)) + t • (z - p) := by
    have : p = (∑ s ∈ S, w s) • p + t • p := by rw [← add_smul, h1, one_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    nth_rewrite 1 [this]
    abel
  rw [e1]
  simp only [inner_add_right, inner_sum, real_inner_smul_right]
  refine (abs_add_le _ _).trans ?_
  rw [mul_add, Finset.mul_sum]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s h => ?_)) ?_
  · rw [abs_mul, abs_of_pos (hw s h)]
    nlinarith [hs s h, hw s h]
  · rw [abs_mul, abs_of_nonneg ht]
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · nlinarith [hz z (hzt h0)]

/-- The angle of a set whose directions lie in a thin slab. -/
theorem slab_angle : ∃ C : ℝ, 0 < C ∧ ∀ (K : Set E4) (p e : E4) (δ : ℝ), 0 ≤ δ → ‖e‖ = 1 →
    (∀ x ∈ K, |⟪e, x - p⟫_ℝ| ≤ δ * ‖x - p‖) → angleAt K p ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := slab_volume 1 one_pos
  have hB := unitB_pos
  refine ⟨C * 2 / unitB, by positivity, fun K p e δ hδ he hK => ?_⟩
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have k := h e (-δ) δ he0 (by linarith)
  rw [he, div_one] at k
  have hs : coneAt K p ∩ closedBall 0 1 ⊆ {x : E4 | ‖x‖ ≤ 1 ∧ -δ ≤ ⟪e, x⟫_ℝ ∧ ⟪e, x⟫_ℝ ≤ δ} := by
    rintro v ⟨⟨r, hr, hv⟩, hb⟩
    rw [mem_closedBall, dist_zero_right] at hb
    have := hK _ hv
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, abs_mul, Real.norm_eq_abs, abs_of_pos hr] at this
    have h2 : |⟪e, v⟫_ℝ| ≤ δ := by
      by_contra! hn
      nlinarith [mul_pos hr (sub_pos.mpr hn), mul_nonneg (mul_nonneg hδ hr.le) (sub_nonneg.mpr hb)]
    exact ⟨hb, abs_le.mp h2⟩
  refine (angleAt_le_of_subset (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k) hs).trans ?_
  rw [div_le_iff₀ hB]
  have k2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top k
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (by linarith))] at k2
  have : C * 2 / unitB * δ * unitB = C * (δ - -δ) := by field_simp; ring
  rw [this]
  exact k2

/-- If all vectors `a s` are orthogonal to a unit vector, the angle at `p` is small. -/
theorem bad_angle : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset E4) (a : E4 → E4) (c e p : E4) (Z K : Set E4) (ε : ℝ),
    0 ≤ ε → ε ≤ 1 / 20 → p ∈ S → Frame S c a ε → ‖e‖ = 1 → (∀ s ∈ S, ⟪e, a s⟫_ℝ = 0) → (∀ z ∈ Z, ‖z - c‖ ≤ ε) →
      K ⊆ mixed S Z → angleAt K p ≤ C * ε := by
  obtain ⟨C, hC, h⟩ := slab_angle
  refine ⟨C * 3, by positivity, fun S a c e p Z K ε hε hε' hp hF he ha hZ hK => ?_⟩
  have h2 := sqrt_two_bounds
  have hap : ‖a p‖ = √2 := by rw [← hF.norm p hp, Real.sqrt_sq (norm_nonneg _)]
  -- a generator `g = b + δ` with `b ⟂ e`, `⟪-a p, b⟫ ≥ 2`
  have gen : ∀ g b : E4, ⟪e, b⟫_ℝ = 0 → 2 ≤ ⟪-a p, b⟫_ℝ → ‖g - b‖ ≤ 2 * ε →
      |⟪e, g⟫_ℝ| ≤ 2 * ε * ⟪-a p, g⟫_ℝ := by
    intro g b h0 h1 h3
    have e1 : ⟪e, g⟫_ℝ = ⟪e, g - b⟫_ℝ := by rw [inner_sub_right, h0, sub_zero]
    have e2 : ⟪-a p, g⟫_ℝ = ⟪-a p, b⟫_ℝ + ⟪-a p, g - b⟫_ℝ := by rw [inner_sub_right]; ring
    have k1 := abs_real_inner_le_norm e (g - b)
    have k2 := (abs_le.mp (abs_real_inner_le_norm (-a p) (g - b))).1
    rw [he, one_mul] at k1
    rw [norm_neg, hap] at k2
    rw [e1, e2]
    have k3 : 1 ≤ ⟪-a p, b⟫_ℝ + ⟪-a p, g - b⟫_ℝ := by nlinarith [norm_nonneg (g - b)]
    nlinarith
  have aa : ⟪a p, a p⟫_ℝ = 2 := by rw [real_inner_self_eq_norm_sq, hF.norm p hp]
  have gS : ∀ s ∈ S, |⟪e, s - p⟫_ℝ| ≤ 2 * ε * ⟪-a p, s - p⟫_ℝ := by
    intro s hs
    by_cases hsp : s = p
    · subst hsp; simp
    refine gen _ (a s - a p) (by rw [inner_sub_right, ha s hs, ha p hp, sub_zero]) ?_ ?_
    · rw [inner_neg_left, inner_sub_right, aa]
      rcases hF.ortho p hp s hs (Ne.symm hsp) with h | h
      · rw [h]; norm_num
      · rw [h, inner_neg_right, aa]; norm_num
    · have : s - p - (a s - a p) = (s - c - a s) - (p - c - a p) := by abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith [hF.near s hs, hF.near p hp]
  have gZ : ∀ z ∈ Z, |⟪e, z - p⟫_ℝ| ≤ 2 * ε * ⟪-a p, z - p⟫_ℝ := by
    intro z hz
    refine gen _ (-a p) (by rw [inner_neg_right, ha p hp, neg_zero]) (by rw [inner_neg_neg, aa]) ?_
    have : z - p - -a p = (z - c) - (p - c - a p) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith [hZ z hz, hF.near p hp]
  have key := h K p e (3 * ε) (by positivity) he (fun x hx => ?_)
  · linarith
  · refine (mixed_slab gS gZ (hK hx)).trans ?_
    have k := (abs_le.mp (abs_real_inner_le_norm (-a p) (x - p))).2
    rw [norm_neg, hap] at k
    nlinarith [mul_le_mul_of_nonneg_left k hε, mul_nonneg hε (norm_nonneg (x - p))]

/-- The stalled part of a label with at most four points has only directions in a plane. -/
lemma stalled_plane {S : Finset E4} {p n : E4} (hn : ∀ s ∈ S, ⟪n, s - p⟫_ℝ = 0) {x : E4} (hx : x ∈ stalled S) :
    ⟪n, x - p⟫_ℝ = 0 := by
  obtain ⟨w, t, z, hw, ht, h1, _, rfl⟩ := hx
  have ht : t = 0 := ht
  subst ht
  have : ∑ s ∈ S, w s • s + (0 : ℝ) • z - p = ∑ s ∈ S, w s • (s - p) := by
    rw [add_zero] at h1
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul, zero_smul, add_zero]
  rw [this, inner_sum]
  exact Finset.sum_eq_zero fun s hs => by rw [real_inner_smul_right, hn s hs, mul_zero]

lemma angleAt_empty (p : E4) : angleAt ∅ p = 0 := by
  have : coneAt (∅ : Set E4) p = ∅ := by
    ext v; simp [coneAt]
  simp [angleAt, this]

lemma positive_empty (S : Finset E4) : positive S (∅ : Set E4) = ∅ := by
  ext x
  constructor
  · rintro ⟨w, t, z, _, _, _, hz, _⟩; exact hz
  · exact fun h => h.elim

/-- Subadditivity over a finite family and a plane. -/
lemma angleAt_le_sum {ι : Type*} (I : Finset ι) (L : ι → Set E4) {K : Set E4} {p n : E4} (hn : n ≠ 0)
    (h : ∀ x ∈ K, ⟪n, x - p⟫_ℝ = 0 ∨ ∃ i ∈ I, x ∈ L i) : angleAt K p ≤ ∑ i ∈ I, angleAt (L i) p := by
  have hs : coneAt K p ∩ closedBall 0 1 ⊆ {v : E4 | ⟪n, v⟫_ℝ = 0} ∪ ⋃ i ∈ I, (coneAt (L i) p ∩ closedBall 0 1) := by
    rintro v ⟨⟨r, hr, hv⟩, hb⟩
    rcases h _ hv with h | ⟨i, hi, h⟩
    · rw [add_sub_cancel_left, real_inner_smul_right] at h
      exact Or.inl ((mul_eq_zero.mp h).resolve_left hr.ne')
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, ⟨r, hr, h⟩, hb⟩)
  have h0 : volume.real {v : E4 | ⟪n, v⟫_ℝ = 0} = 0 := by rw [measureReal_def, plane_null hn]; rfl
  have hU : volume (⋃ i ∈ I, (coneAt (L i) p ∩ closedBall 0 1)) ≠ ∞ :=
    measure_ne_top_of_subset (Set.iUnion₂_subset fun i _ => Set.inter_subset_right) measure_closedBall_lt_top.ne
  have hm : volume.real (coneAt K p ∩ closedBall 0 1) ≤ ∑ i ∈ I, volume.real (coneAt (L i) p ∩ closedBall 0 1) := by
    refine (measureReal_mono hs ?_).trans ((measureReal_union_le _ _).trans ?_)
    · simp only [ne_eq, measure_union_eq_top_iff, not_or]
      exact ⟨by rw [plane_null hn]; simp, hU⟩
    · rw [h0, zero_add]
      exact measureReal_biUnion_finset_le _ _
  unfold angleAt
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hm unitB_pos.le

end D4Crystallization.MixedSector
