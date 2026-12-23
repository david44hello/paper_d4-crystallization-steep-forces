-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.MixedSector_Good
public import D4Crystallization.Core.MixedSector_Slab

/-!
# Pieces of a sector in which all four axes occur
-/

@[expose] public section
noncomputable section
namespace D4Crystallization.MixedSector

open Real MeasureTheory Filter Metric
open scoped ENNReal Classical InnerProductSpace
open _root_.D4.Cell

/-- Enumeration of a label with four points that starts at a given point. -/
lemma enum_four {S : Finset E4} (h : S.card = 4) {p : E4} (hp : p ∈ S) :
    ∃ s : Fin 4 → E4, Function.Injective s ∧ s 0 = p ∧ Finset.univ.image s = S := by
  let e : Fin 4 ≃ S := (S.equivFinOfCardEq h).symm
  let σ := Equiv.swap 0 (e.symm ⟨p, hp⟩)
  refine ⟨fun i => (e (σ i) : E4), ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp (e.injective.comp σ.injective)
  · simp [σ]
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e (σ i)).2
    · intro hx
      exact ⟨σ.symm (e.symm ⟨x, hx⟩), by simp⟩

lemma positive_image {s : Fin 4 → E4} (hs : Function.Injective s) (z : E4) :
    positive (Finset.univ.image s) {z} = simp4 s z := by
  have key : ∀ (w : Fin 4 → ℝ) (t : ℝ), ∑ i, w i + t = 1 →
      ∑ i, w i • s i + t • z = z + ∑ i, w i • (s i - z) := by
    intro w t h
    have : t = 1 - ∑ i, w i := by linarith
    subst this
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    abel
  ext x
  constructor
  · rintro ⟨w, t, z', hw, ht, h1, hz, rfl⟩
    have hz : z' = z := hz
    have ht : 0 < t := ht
    subst hz
    rw [Finset.sum_image hs.injOn] at h1 ⊢
    exact ⟨fun i => w (s i), fun i => hw _ (Finset.mem_image_of_mem s (Finset.mem_univ i)), by linarith, key _ _ h1⟩
  · rintro ⟨w, hw, h1, rfl⟩
    have e : ∀ i, Function.extend s w 0 (s i) = w i := fun i => hs.extend_apply w 0 i
    refine ⟨Function.extend s w 0, 1 - ∑ i, w i, z, ?_, ?_, ?_, rfl, ?_⟩
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rw [e]; exact hw i
    · exact sub_pos.mpr h1
    · rw [Finset.sum_image hs.injOn]
      simp only [e]
      ring
    · rw [Finset.sum_image hs.injOn]
      simp only [e]
      exact (key w _ (by ring)).symm

lemma wscore_image {s : Fin 4 → E4} (hs : Function.Injective s) (K : Set E4) :
    wscore K (Finset.univ.image s) (Finset.univ.image s) (s 0) =
      volume.real (K ∩ {x | ∀ i, ‖x - s 0‖ ≤ ‖x - s i‖}) - 12 * angleAt K (s 0) +
        1 / 6 * ∑ j : Fin 3, cubicWeight ‖s j.succ - s 0‖ * angleAt K ((1 / 2 : ℝ) • (s 0 + s j.succ)) := by
  have e1 : nearSet (Finset.univ.image s) (s 0) = {x | ∀ i, ‖x - s 0‖ ≤ ‖x - s i‖} := by
    ext x; simp [nearSet]
  have e2 : (Finset.univ.image s).erase (s 0) = Finset.univ.image (fun j : Fin 3 => s j.succ) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, i, rfl⟩
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · exact absurd rfl h0
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨fun h => Fin.succ_ne_zero j (hs h), _, rfl⟩
  unfold wscore
  rw [e1, e2, Finset.sum_image (fun i _ j _ h => Fin.succ_injective _ (hs h))]

/-- Four pairwise orthogonal vectors `a s` give a corner. -/
lemma frame_corner {s : Fin 4 → E4} (hs : Function.Injective s) {c z : E4} {a : E4 → E4} {ε : ℝ}
    (hF : Frame (Finset.univ.image s) c a ε) (hz : ‖z - c‖ ≤ ε)
    (ho : ∀ i j, i ≠ j → ⟪a (s i), a (s j)⟫_ℝ = 0) : ∃ u, Corner s z u (2 * ε) := by
  have hm : ∀ i, s i ∈ Finset.univ.image s := fun i => Finset.mem_image_of_mem s (Finset.mem_univ i)
  have h2 := sqrt_two_mul
  have on : Orthonormal ℝ fun i => (√2 / 2) • a (s i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right]
    split_ifs with h
    · subst h
      rw [real_inner_self_eq_norm_sq, hF.norm _ (hm i)]
      linear_combination h2 / 2
    · rw [ho i j h]; ring
  have sp := on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [E4])
  refine ⟨OrthonormalBasis.mk on sp.ge, fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  have e : s i - z - √2 • (√2 / 2) • a (s i) = (s i - c - a (s i)) - (z - c) := by
    have : √2 * (√2 / 2) = 1 := by linarith
    rw [smul_smul, this, one_smul]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [hF.near _ (hm i)]

/-- The score of the simplex over four points near four orthogonal axes. -/
theorem good_piece : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset E4) (c p z : E4) (a : E4 → E4) (ε : ℝ), 0 < ε → ε ≤ 1 / 40 →
    S.card = 4 → p ∈ S → Frame S c a ε → (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ⟪a s, a t⟫_ℝ = 0) → ‖z - c‖ ≤ ε →
      -(C * ε) ≤ wscore (positive S {z}) S S p := by
  obtain ⟨C, hC, h⟩ := good_score
  refine ⟨C * 2, by positivity, fun S c p z a ε hε hε' hS hp hF ho hz => ?_⟩
  obtain ⟨s, hs, rfl, rfl⟩ := enum_four hS hp
  have hm : ∀ i, s i ∈ Finset.univ.image s := fun i => Finset.mem_image_of_mem s (Finset.mem_univ i)
  obtain ⟨u, hu⟩ := frame_corner hs hF hz fun i j hij => ho _ (hm i) _ (hm j) (hs.ne hij)
  rw [positive_image hs, wscore_image hs]
  have := h s z u (2 * ε) (by positivity) (by linarith) hu
  linarith

/-! ## Half of a label with five points -/

lemma slab_real : ∃ C : ℝ, 0 < C ∧ ∀ (n m : E4) (δ : ℝ), 1 ≤ ‖n‖ → 0 ≤ δ →
    volume {x : E4 | ‖x - m‖ ≤ 2 ∧ -δ ≤ ⟪n, x - m⟫_ℝ ∧ ⟪n, x - m⟫_ℝ ≤ 0} ≠ ∞ ∧
    volume.real {x : E4 | ‖x - m‖ ≤ 2 ∧ -δ ≤ ⟪n, x - m⟫_ℝ ∧ ⟪n, x - m⟫_ℝ ≤ 0} ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := slab_volume 2 two_pos
  refine ⟨C, hC, fun n m δ hn hδ => ?_⟩
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  have e : volume {x : E4 | ‖x - m‖ ≤ 2 ∧ -δ ≤ ⟪n, x - m⟫_ℝ ∧ ⟪n, x - m⟫_ℝ ≤ 0} =
      volume {x : E4 | ‖x‖ ≤ 2 ∧ -δ ≤ ⟪n, x⟫_ℝ ∧ ⟪n, x⟫_ℝ ≤ 0} := by
    rw [← measure_preimage_add_right volume (-m) {x : E4 | ‖x‖ ≤ 2 ∧ -δ ≤ ⟪n, x⟫_ℝ ∧ ⟪n, x⟫_ℝ ≤ 0}]
    simp only [Set.preimage_ofPred_eq, ← sub_eq_add_neg]
  have k := h n (-δ) 0 hn0 (by linarith)
  rw [← e] at k
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top k, ?_⟩
  have k2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top k
  rw [ENNReal.toReal_ofReal (by rw [sub_neg_eq_add, zero_add]; positivity)] at k2
  refine k2.trans ?_
  rw [sub_neg_eq_add, zero_add]
  exact div_le_self (by positivity) hn

variable {S : Finset E4} {c α β p : E4} {a : E4 → E4} {ε : ℝ}

lemma Frame.mono {T : Finset E4} (hF : Frame S c a ε) (h : T ⊆ S) : Frame T c a ε :=
  ⟨fun s hs => hF.near s (h hs), fun s hs => hF.norm s (h hs), fun s hs t ht => hF.ortho s (h hs) t (h ht)⟩

lemma Frame.norm_a (hF : Frame S c a ε) {s : E4} (hs : s ∈ S) : ‖a s‖ = √2 := by
  rw [← hF.norm s hs, Real.sqrt_sq (norm_nonneg _)]

lemma Frame.mid_near (hF : Frame S c a ε) (hα : α ∈ S) (hβ : β ∈ S) (hab : a β = -a α) :
    ‖(1 / 2 : ℝ) • (α + β) - c‖ ≤ ε := by
  have e : (1 / 2 : ℝ) • (α + β) - c = (1 / 2 : ℝ) • ((α - c - a α) + (β - c - a β)) := by rw [hab]; module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith [norm_add_le (α - c - a α) (β - c - a β), hF.near α hα, hF.near β hβ]

lemma mid_inner_self (α β : E4) : ⟪α - β, α - (1 / 2 : ℝ) • (α + β)⟫_ℝ = ‖α - β‖ ^ 2 / 2 := by
  have : α - (1 / 2 : ℝ) • (α + β) = (1 / 2 : ℝ) • (α - β) := by module
  rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring

lemma Frame.mid_inner (hF : Frame S c a ε) (hε : 0 < ε) (hε' : ε ≤ 1 / 40) (hα : α ∈ S) (hβ : β ∈ S)
    (hab : a β = -a α) {s : E4} (hs : s ∈ S) (ho : ⟪a α, a s⟫_ℝ = 0) :
    -(10 * ε) ≤ ⟪α - β, s - (1 / 2 : ℝ) • (α + β)⟫_ℝ := by
  set m := (1 / 2 : ℝ) • (α + β) with hm
  have h2 := sqrt_two_bounds
  set d1 := s - m - a s with hd1
  set d2 := α - β - (2 : ℝ) • a α with hd2
  have n1 : ‖d1‖ ≤ 2 * ε := by
    have : d1 = (s - c - a s) - (m - c) := by rw [hd1]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith [hF.near s hs, hF.mid_near hα hβ hab]
  have n2 : ‖d2‖ ≤ 2 * ε := by
    have : d2 = (α - c - a α) - (β - c - a β) := by rw [hd2, hab]; module
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith [hF.near α hα, hF.near β hβ]
  have e1 : s - m = a s + d1 := by rw [hd1]; abel
  have e2 : α - β = (2 : ℝ) • a α + d2 := by rw [hd2]; abel
  rw [e1, e2, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left, ho]
  have k1 := (abs_le.mp (abs_real_inner_le_norm (a α) d1)).1
  have k2 := (abs_le.mp (abs_real_inner_le_norm d2 (a s))).1
  have k3 := (abs_le.mp (abs_real_inner_le_norm d2 d1)).1
  rw [hF.norm_a hα] at k1
  rw [hF.norm_a hs] at k2
  have k4 : √2 * ‖d1‖ ≤ 1.42 * (2 * ε) := by nlinarith [norm_nonneg d1]
  have k5 : ‖d2‖ * √2 ≤ 1.42 * (2 * ε) := by nlinarith [norm_nonneg d2]
  have k6 : ‖d2‖ * ‖d1‖ ≤ 2 * ε * (2 * ε) := mul_le_mul n2 n1 (norm_nonneg _) (by positivity)
  nlinarith

lemma Frame.dist_opp (hF : Frame S c a ε) (hε' : ε ≤ 1 / 40) (hα : α ∈ S) (hβ : β ∈ S)
    (hab : a β = -a α) : 1 ≤ ‖α - β‖ := by
  have h2 := sqrt_two_bounds
  have e : (2 : ℝ) • a α = (α - β) - ((α - c - a α) - (β - c - a β)) := by rw [hab]; module
  have k := norm_sub_le (α - β) ((α - c - a α) - (β - c - a β))
  rw [← e, norm_smul, hF.norm_a hα, Real.norm_eq_abs, abs_of_pos two_pos] at k
  linarith [norm_sub_le (α - c - a α) (β - c - a β), hF.near α hα, hF.near β hβ]

lemma half_slab {s : Fin 4 → E4} (hF : Frame S c a ε) (hε : 0 < ε) (hε' : ε ≤ 1 / 40) (hα : α ∈ S)
    (hβ : β ∈ S) (hab : a β = -a α) (hs : ∀ i, s i ∈ S)
    (ho : ∀ i, s i ≠ α → ⟪a α, a (s i)⟫_ℝ = 0) {x : E4} (hx : x ∈ simp4 s ((1 / 2 : ℝ) • (α + β))) :
    -(10 * ε) ≤ ⟪α - β, x - (1 / 2 : ℝ) • (α + β)⟫_ℝ := by
  obtain ⟨w, hw, h1, rfl⟩ := hx
  rw [add_sub_cancel_left, inner_sum]
  have key : ∀ i ∈ Finset.univ, w i * -(10 * ε) ≤ ⟪α - β, w i • (s i - (1 / 2 : ℝ) • (α + β))⟫_ℝ := by
    intro i _
    rw [real_inner_smul_right]
    refine mul_le_mul_of_nonneg_left ?_ (hw i).le
    by_cases h : s i = α
    · rw [h, mid_inner_self]
      nlinarith [sq_nonneg ‖α - β‖]
    · exact hF.mid_inner hε hε' hα hβ hab (hs i) (ho i h)
  refine le_trans ?_ (Finset.sum_le_sum key)
  rw [← Finset.sum_mul]
  nlinarith

lemma opp_nearer (x α β : E4) (h : ‖x - β‖ < ‖x - α‖) : ⟪α - β, x - (1 / 2 : ℝ) • (α + β)⟫_ℝ ≤ 0 := by
  have h1 : ‖x - β‖ ^ 2 < ‖x - α‖ ^ 2 := by nlinarith [norm_nonneg (x - β)]
  have e1 : x - β = (x - (1 / 2 : ℝ) • (α + β)) + (1 / 2 : ℝ) • (α - β) := by module
  have e2 : x - α = (x - (1 / 2 : ℝ) • (α + β)) - (1 / 2 : ℝ) • (α - β) := by module
  rw [e1, e2] at h1
  generalize x - (1 / 2 : ℝ) • (α + β) = y at h1 ⊢
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_comm] at h1
  linarith

/-- The half of a five point label on the side of `α`. -/
theorem half_piece : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset E4) (c p α β : E4) (a : E4 → E4) (ε : ℝ), 0 < ε → ε ≤ 1 / 40 →
    S.card = 5 → α ∈ S → β ∈ S → α ≠ β → a β = -a α → p ∈ S.erase β → Frame S c a ε →
      (∀ s ∈ S.erase β, ∀ t ∈ S.erase β, s ≠ t → ⟪a s, a t⟫_ℝ = 0) →
        -(C * ε) ≤ wscore (positive (S.erase β) {(1 / 2 : ℝ) • (α + β)}) S (S.erase β) p := by
  obtain ⟨C1, hC1, h1⟩ := good_piece
  obtain ⟨C2, hC2, h2⟩ := slab_real
  refine ⟨C1 + C2 * 10, by positivity, fun S c p α β a ε hε hε' hS hα hβ hαβ hab hp hF ho => ?_⟩
  set m := (1 / 2 : ℝ) • (α + β) with hm
  have hα' : α ∈ S.erase β := Finset.mem_erase.mpr ⟨hαβ, hα⟩
  have hc : (S.erase β).card = 4 := by rw [Finset.card_erase_of_mem hβ, hS]
  have hF' := hF.mono (Finset.erase_subset β S)
  have k1 := h1 (S.erase β) c p m a ε hε hε' hc hp hF' ho (hF.mid_near hα hβ hab)
  obtain ⟨f1, f2⟩ := h2 (α - β) m (10 * ε) (hF.dist_opp hε' hα hβ hab) (by positivity)
  obtain ⟨s, hs, h0, hi⟩ := enum_four hc hp
  have hmem : ∀ i, s i ∈ S.erase β := fun i => hi ▸ Finset.mem_image_of_mem s (Finset.mem_univ i)
  obtain ⟨u, hu⟩ := frame_corner (z := m) hs (hi ▸ hF') (hF.mid_near hα hβ hab)
    fun i j hij => ho _ (hmem i) _ (hmem j) (hs.ne hij)
  have hK : positive (S.erase β) {m} = simp4 s m := by rw [← hi, positive_image hs]
  have hsub : positive (S.erase β) {m} ∩ nearSet (S.erase β) p ⊆ (positive (S.erase β) {m} ∩ nearSet S p) ∪
      {x : E4 | ‖x - m‖ ≤ 2 ∧ -(10 * ε) ≤ ⟪α - β, x - m⟫_ℝ ∧ ⟪α - β, x - m⟫_ℝ ≤ 0} := by
    rintro x ⟨hx, hn⟩
    by_cases hb : ‖x - p‖ ≤ ‖x - β‖
    · refine Or.inl ⟨hx, fun t ht => ?_⟩
      by_cases htb : t = β
      · rw [htb]; exact hb
      · exact hn t (Finset.mem_erase.mpr ⟨htb, ht⟩)
    · rw [hK] at hx
      refine Or.inr ⟨hu.simp4_norm (by linarith) hx, ?_, ?_⟩
      · exact half_slab hF hε hε' hα hβ hab (fun i => Finset.mem_of_mem_erase (hmem i))
          (fun i hne => ho _ hα' _ (hmem i) (Ne.symm hne)) hx
      · exact opp_nearer x α β ((not_le.mp hb).trans_le (hn α hα'))
  have hfin : volume (positive (S.erase β) {m} ∩ nearSet S p) ≠ ∞ := by
    refine measure_ne_top_of_subset Set.inter_subset_left ?_
    rw [hK]; exact hu.simp4_ne_top (by linarith)
  have k2 := (measureReal_mono hsub (by
    simp only [ne_eq, measure_union_eq_top_iff, not_or]; exact ⟨hfin, f1⟩)).trans (measureReal_union_le _ _)
  unfold wscore at k1 ⊢
  linarith

end D4Crystallization.MixedSector
