-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.MixedSector_Pieces
public import D4Crystallization.Core.MixedSector_Lattice

/-!
# Labels with at most four points
-/

@[expose] public section
noncomputable section
namespace D4Crystallization.MixedSector

open Real MeasureTheory Filter Metric
open scoped ENNReal Classical InnerProductSpace
open _root_.D4.Cell

variable {Y S : Finset E4} {p n : E4} {O : E4 ≃ₗᵢ[ℝ] E4} {h : ℝ} {Z : Set E4}

lemma Frame.le {c : E4} {a : E4 → E4} {ε δ : ℝ} (hF : Frame S c a ε) (hle : ε ≤ δ) : Frame S c a δ :=
  ⟨fun s hs => (hF.near s hs).trans hle, hF.norm, hF.ortho⟩

/-- The normal line of a label with four points. -/
lemma four_normal (hY : IsPacking (Y : Set E4)) (hS : legal Y S) (hc : S.card = 4) (hp : p ∈ S) :
    ∃ n : E4, n ≠ 0 ∧ (∀ s ∈ S, ⟪n, s - p⟫_ℝ = 0) ∧ ∀ y : E4, (∀ s ∈ S, ⟪y, s - p⟫_ℝ = 0) → ∃ κ : ℝ, y = κ • n := by
  obtain ⟨s, hs, h0, hi⟩ := enum_four hc hp
  have hmem : ∀ i, s i ∈ S := fun i => hi ▸ Finset.mem_image_of_mem s (Finset.mem_univ i)
  have ind : AffineIndependent ℝ s := by
    let f : Fin 4 ↪ S := ⟨fun i => ⟨s i, hmem i⟩, fun i j hij => hs (congrArg Subtype.val hij)⟩
    exact (hS.indep hY).comp_embedding f
  have lin := (affineIndependent_iff_linearIndependent_vsub ℝ s 0).mp ind
  let W := Submodule.span ℝ (Set.range fun i : {x : Fin 4 // x ≠ 0} => (s i -ᵥ s 0 : E4))
  have h3 : Module.finrank ℝ W = 3 := by
    rw [finrank_span_eq_card lin]; decide
  have h4 := Submodule.finrank_add_finrank_orthogonal W
  have h5 : Module.finrank ℝ E4 = 4 := by simp [E4]
  have h6 : Module.finrank ℝ Wᗮ = 1 := by omega
  have memW : ∀ y : E4, (∀ t ∈ S, ⟪y, t - p⟫_ℝ = 0) → y ∈ Wᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal']
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have := hy (s i) (hmem i)
      rwa [← h0] at this
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul r x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  have hcard : (S.erase p).card ≤ 3 := by rw [Finset.card_erase_of_mem hp, hc]
  obtain ⟨n, hn, hperp⟩ := exists_perp ((S.erase p).image fun s => s - p) (Finset.card_image_le.trans hcard)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hnS : ∀ t ∈ S, ⟪n, t - p⟫_ℝ = 0 := by
    intro t ht
    by_cases htp : t = p
    · rw [htp, sub_self, inner_zero_right]
    · exact hperp _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨htp, ht⟩))
  refine ⟨n, hn0, hnS, fun y hy => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_smul_eq_of_finrank_eq_one h6 (x := ⟨n, memW n hnS⟩)
    (fun h => hn0 (congrArg Subtype.val h)) ⟨y, memW y hy⟩
  exact ⟨κ, (congrArg Subtype.val hκ).symm⟩

/-- Two normal endpoints on the same side coincide. -/
lemma normal_unique (hp : p ∈ S) (hu : ∀ y : E4, (∀ s ∈ S, ⟪y, s - p⟫_ℝ = 0) → ∃ κ : ℝ, y = κ • n) {z z' : E4}
    (hz : z ∈ normal S) (hz' : z' ∈ normal S) (hside : 0 < ⟪n, z - p⟫_ℝ * ⟪n, z' - p⟫_ℝ) : z = z' := by
  have key : ∀ z ∈ normal S, ∀ s ∈ S, 2 * ⟪z, s - p⟫_ℝ = ‖s‖ ^ 2 - ‖p‖ ^ 2 := by
    intro z hz s hs
    have a1 : ‖z - s‖ ^ 2 = ‖z - p‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hz s hs, hz p hp]
    rw [norm_sub_sq_real, norm_sub_sq_real] at a1
    rw [inner_sub_right]
    linarith
  obtain ⟨κ, hκ⟩ := hu (z - z') fun s hs => by
    rw [inner_sub_left]; linarith [key z hz s hs, key z' hz' s hs]
  have e : z - p = (z' - p) + κ • n := by rw [← hκ]; abel
  have a2 : ‖z - p‖ ^ 2 = ‖z' - p‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hz p hp, hz' p hp]
  rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm] at a2
  have a3 : ⟪n, z - p⟫_ℝ = ⟪n, z' - p⟫_ℝ + κ * ‖n‖ ^ 2 := by
    rw [e, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have a4 : κ * (2 * ⟪n, z' - p⟫_ℝ + κ * ‖n‖ ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp a4 with h | h
  · rw [h, zero_smul] at hκ; exact sub_eq_zero.mp hκ
  · have a5 : ⟪n, z - p⟫_ℝ = -⟪n, z' - p⟫_ℝ := by linarith
    rw [a5] at hside
    nlinarith [sq_nonneg ⟪n, z' - p⟫_ℝ]

lemma positive_normal (hn : ∀ s ∈ S, ⟪n, s - p⟫_ℝ = 0) {x : E4} (hx : x ∈ positive S Z) :
    ∃ t : ℝ, 0 < t ∧ ∃ z ∈ Z, ⟪n, x - p⟫_ℝ = t * ⟪n, z - p⟫_ℝ := by
  obtain ⟨w, t, z, hw, ht, h1, hz, rfl⟩ := hx
  refine ⟨t, ht, z, hz, ?_⟩
  have e : (∑ s ∈ S, w s • s) + t • z - p = (∑ s ∈ S, w s • (s - p)) + t • (z - p) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have : ∑ s ∈ S, w s = 1 - t := by linarith
    rw [this]; module
  rw [e, inner_add_right, inner_sum, real_inner_smul_right, Finset.sum_eq_zero, zero_add]
  exact fun s hs => by rw [real_inner_smul_right, hn s hs, mul_zero]

lemma sector_eq (Y S : Finset E4) : sector Y S = stalled S ∪ positive S (visible Y S) := mixed_eq S _

/-- The part of the sector at one visible endpoint. -/
theorem one_endpoint : ∃ C : ℝ, 0 < C ∧ ∀ (Y S : Finset E4) (p : E4) (O : E4 ≃ₗᵢ[ℝ] E4) (h : ℝ) (Z : Set E4),
    IsPacking (Y : Set E4) → Patch Y p O h → 0 < h → h ≤ 1 / 2000 → S ⊆ Y → p ∈ S → S.card = 4 →
      Z ⊆ visible Y S → Z.Subsingleton → -(C * h) ≤ wscore (positive S Z) S S p := by
  obtain ⟨C1, hC1, h1⟩ := good_piece
  obtain ⟨C2, hC2, h2⟩ := bad_angle
  refine ⟨C1 * 34 + 12 * (C2 * 34), by positivity, fun Y S p O h Z hY hP h0 hh hS hp hc hZ hsub => ?_⟩
  have p1 : 0 ≤ C1 * 34 * h := by positivity
  have p2 : 0 ≤ C2 * 34 * h := by positivity
  rcases hsub.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
  · have := wscore_ge_of_angle (positive S ∅) S S p
    rw [positive_empty] at this ⊢
    rw [angleAt_empty] at this
    linarith
  have hz : z ∈ visible Y S := hZ rfl
  obtain ⟨v, _, hv⟩ := visible_hole hP h0.le (by linarith) hp hz
  obtain ⟨a, hF⟩ := visible_frame hY hP h0.le (by linarith) hS hp hz hv
  have hF := hF.le (show h ≤ 34 * h by linarith)
  by_cases ho : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ⟪a s, a t⟫_ℝ = 0
  · have := h1 S _ p z a (34 * h) (by positivity) (by linarith) hc hp hF ho hv
    linarith
  · push Not at ho
    obtain ⟨s, hs, t, ht, hst, hne⟩ := ho
    have hts : a t = -a s := (hF.ortho s hs t ht hst).resolve_left hne
    have hcard : ((S.erase t).image a).card ≤ 3 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem ht, hc]
    obtain ⟨e, he, hperp⟩ := exists_perp _ hcard
    have k1 : ∀ x ∈ S, x ≠ t → ⟪e, a x⟫_ℝ = 0 := fun x hx h1 =>
      hperp _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨h1, hx⟩))
    have key := h2 S a _ e p {z} (positive S {z}) (34 * h) (by positivity) (by linarith) hp hF he (fun x hx => by
      by_cases h : x = t
      · rw [h, hts, inner_neg_right, k1 s hs hst, neg_zero]
      · exact k1 x hx h) (fun y hy => by rw [show y = z from hy]; exact hv)
      (by rw [mixed_eq]; exact Set.subset_union_right)
    have := wscore_ge_of_angle (positive S {z}) S S p
    linarith

theorem four_score : ∃ C : ℝ, 0 < C ∧ ∀ (Y S : Finset E4) (p : E4) (O : E4 ≃ₗᵢ[ℝ] E4) (h : ℝ),
    IsPacking (Y : Set E4) → Patch Y p O h → 0 < h → h ≤ 1 / 2000 → legal Y S → p ∈ S → S.card = 4 →
      -(C * h) ≤ wscore (sector Y S) S S p := by
  obtain ⟨C, hC, h1⟩ := one_endpoint
  refine ⟨C * 2, by positivity, fun Y S p O h hY hP h0 hh hS hp hc => ?_⟩
  obtain ⟨n, hn, hnS, hu⟩ := four_normal hY hS hc hp
  let Zp : Set E4 := {z | z ∈ visible Y S ∧ 0 < ⟪n, z - p⟫_ℝ}
  let Zm : Set E4 := {z | z ∈ visible Y S ∧ ⟪n, z - p⟫_ℝ < 0}
  have sp : Zp.Subsingleton := fun z hz z' hz' =>
    normal_unique hp hu hz.1.1 hz'.1.1 (mul_pos hz.2 hz'.2)
  have sm : Zm.Subsingleton := fun z hz z' hz' =>
    normal_unique hp hu hz.1.1 hz'.1.1 (mul_pos_of_neg_of_neg hz.2 hz'.2)
  have k1 := h1 Y S p O h Zp hY hP h0 hh hS.1 hp hc (fun z hz => hz.1) sp
  have k2 := h1 Y S p O h Zm hY hP h0 hh hS.1 hp hc (fun z hz => hz.1) sm
  have sub : ∀ Z ⊆ visible Y S, positive S Z ⊆ sector Y S := fun Z hZ => by
    rw [sector_eq]; exact (positive_mono hZ).trans Set.subset_union_right
  have key := wscore_split (V := S) (S1 := S) (S2 := S) hn (sector_ne_top hY hS) (sub Zp fun z hz => hz.1)
    (sub Zm fun z hz => hz.1) (Finset.Subset.refl S) (Finset.Subset.refl S)
    (fun x hx => by
      obtain ⟨t, ht, z, hz, e⟩ := positive_normal hnS hx
      rw [e]; exact mul_pos ht hz.2)
    (fun x hx => by
      obtain ⟨t, ht, z, hz, e⟩ := positive_normal hnS hx
      rw [e]; exact mul_neg_of_pos_of_neg ht hz.2)
    (fun x hx => by
      rw [sector_eq] at hx
      rcases hx with hx | hx
      · exact Or.inr (Or.inr (stalled_plane hnS hx))
      · have hx' := hx
        obtain ⟨w, t, z, hw, ht, h1, hz, e⟩ := hx'
        rcases lt_trichotomy ⟪n, z - p⟫_ℝ 0 with hneg | hzero | hpos
        · exact Or.inr (Or.inl ⟨w, t, z, hw, ht, h1, ⟨hz, hneg⟩, e⟩)
        · refine Or.inr (Or.inr ?_)
          have hx2 : x ∈ positive S {z} := ⟨w, t, z, hw, ht, h1, rfl, e⟩
          obtain ⟨t', _, z', hz', e'⟩ := positive_normal hnS hx2
          rw [e', show z' = z from hz', hzero, mul_zero]
        · exact Or.inl ⟨w, t, z, hw, ht, h1, ⟨hz, hpos⟩, e⟩)
    (fun q hq _ => hnS q hq)
  linarith

/-- Labels with at most three points: an axis is always missing. -/
theorem three_score : ∃ C : ℝ, 0 < C ∧ ∀ (Y S : Finset E4) (p : E4) (O : E4 ≃ₗᵢ[ℝ] E4) (h : ℝ),
    IsPacking (Y : Set E4) → Patch Y p O h → 0 < h → h ≤ 1 / 2000 → legal Y S → p ∈ S → S.card ≤ 3 →
      -(C * h) ≤ wscore (sector Y S) S S p := by
  obtain ⟨C, hC, h1⟩ := bad_angle
  refine ⟨12 * (holes.card * (C * 34)) + 1, by positivity, fun Y S p O h hY hP h0 hh hS hp hc => ?_⟩
  obtain ⟨n, hn, hperp⟩ := exists_perp (S.image fun s => s - p) (Finset.card_image_le.trans hc)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hnS : ∀ t ∈ S, ⟪n, t - p⟫_ℝ = 0 := fun t ht => hperp _ (Finset.mem_image_of_mem _ ht)
  let Z : (Fin 4 → ℤ) → Set E4 := fun v => {z | z ∈ visible Y S ∧ ‖z - (p + O (toE v))‖ ≤ 34 * h}
  have hcover : angleAt (sector Y S) p ≤ ∑ v ∈ holes, angleAt (positive S (Z v)) p := by
    refine angleAt_le_sum holes (fun v => positive S (Z v)) hn0 fun x hx => ?_
    rw [sector_eq] at hx
    rcases hx with hx | ⟨w, t, z, hw, ht, h1, hz, e⟩
    · exact Or.inl (stalled_plane hnS hx)
    · obtain ⟨v, hv, hd⟩ := visible_hole hP h0.le (by linarith) hp hz
      exact Or.inr ⟨v, hv, w, t, z, hw, ht, h1, ⟨hz, hd⟩, e⟩
  have heach : ∀ v ∈ holes, angleAt (positive S (Z v)) p ≤ C * (34 * h) := by
    intro v _
    rcases (Z v).eq_empty_or_nonempty with hZ | ⟨z, hz⟩
    · rw [hZ, positive_empty, angleAt_empty]; positivity
    · obtain ⟨a, hF⟩ := visible_frame hY hP h0.le (by linarith) hS.1 hp hz.1 hz.2
      have hF := hF.le (show h ≤ 34 * h by linarith)
      obtain ⟨e, he, hpe⟩ := exists_perp (S.image a) (Finset.card_image_le.trans hc)
      exact h1 S a _ e p (Z v) _ (34 * h) (by positivity) (by linarith) hp hF he
        (fun x hx => hpe _ (Finset.mem_image_of_mem a hx)) (fun y hy => hy.2)
        (by rw [mixed_eq]; exact Set.subset_union_right)
  have hsum := hcover.trans (Finset.sum_le_sum heach)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have := wscore_ge_of_angle (sector Y S) S S p
  nlinarith

end D4Crystallization.MixedSector
