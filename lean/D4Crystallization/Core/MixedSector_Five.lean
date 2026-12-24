-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.MixedSector_Pieces
public import D4Crystallization.Core.MixedSector_Lattice

/-!
# Labels with five points
-/

@[expose] public section
noncomputable section
namespace D4Crystallization.MixedSector

open Real MeasureTheory Filter Metric
open scoped ENNReal Classical InnerProductSpace
open _root_.D4.Cell

variable {S : Finset E4} {c α β p : E4} {a : E4 → E4} {ε : ℝ}

/-! ## The splitting of the simplex -/

lemma sum_five {M : Type*} [AddCommMonoid M] (hα : α ∈ S) (hβ : β ∈ S) (hαβ : α ≠ β) (f : E4 → M) :
    ∑ s ∈ S, f s = f β + (f α + ∑ s ∈ (S.erase β).erase α, f s) := by
  rw [Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hαβ, hα⟩), Finset.add_sum_erase _ f hβ]

lemma sum_four {M : Type*} [AddCommMonoid M] (hα : α ∈ S) (hαβ : α ≠ β) (f : E4 → M) :
    ∑ s ∈ S.erase β, f s = f α + ∑ s ∈ (S.erase β).erase α, f s := by
  rw [Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hαβ, hα⟩)]

/-- The half simplex lies in the simplex. -/
lemma half_sub (hα : α ∈ S) (hβ : β ∈ S) (hαβ : α ≠ β) :
    positive (S.erase β) {(1 / 2 : ℝ) • (α + β)} ⊆ stalled S := by
  rintro x ⟨w, t, z, hw, ht, h1, hz, rfl⟩
  have hz : z = (1 / 2 : ℝ) • (α + β) := hz
  have ht : 0 < t := ht
  subst hz
  rw [sum_four hα hαβ] at h1 ⊢
  let w' : E4 → ℝ := fun s => if s = α then w α + t / 2 else if s = β then t / 2 else w s
  have ha : w' α = w α + t / 2 := by simp [w']
  have hb : w' β = t / 2 := by simp [w', hαβ.symm]
  have hr : ∀ s ∈ (S.erase β).erase α, w' s = w s := by
    intro s hs
    rw [Finset.mem_erase, Finset.mem_erase] at hs
    simp [w', hs.1, hs.2.1]
  refine ⟨w', 0, 0, ?_, rfl, ?_, trivial, ?_⟩
  · intro s hs
    simp only [w']
    have := hw α (Finset.mem_erase.mpr ⟨hαβ, hα⟩)
    split_ifs with h1 h2
    · positivity
    · positivity
    · exact hw s (Finset.mem_erase.mpr ⟨h2, hs⟩)
  · rw [sum_five hα hβ hαβ, ha, hb, Finset.sum_congr rfl hr]
    linarith
  · have hrs : ∑ s ∈ (S.erase β).erase α, w' s • s = ∑ s ∈ (S.erase β).erase α, w s • s :=
      Finset.sum_congr rfl fun s hs => by rw [hr s hs]
    rw [sum_five hα hβ hαβ, ha, hb, hrs]
    module

/-- The points of the simplex with a larger coordinate at `α` lie in the half simplex at `α`. -/
lemma mem_half (hα : α ∈ S) (hβ : β ∈ S) (hαβ : α ≠ β) {w : E4 → ℝ} (hw : ∀ s ∈ S, 0 < w s) (h1 : ∑ s ∈ S, w s = 1)
    (h : w β < w α) : ∑ s ∈ S, w s • s ∈ positive (S.erase β) {(1 / 2 : ℝ) • (α + β)} := by
  rw [sum_five hα hβ hαβ] at h1 ⊢
  let w' : E4 → ℝ := fun s => if s = α then w α - w β else w s
  have ha : w' α = w α - w β := by simp [w']
  have hr : ∀ s ∈ (S.erase β).erase α, w' s = w s := by
    intro s hs
    rw [Finset.mem_erase] at hs
    simp [w', hs.1]
  refine ⟨w', 2 * w β, _, ?_, ?_, ?_, rfl, ?_⟩
  · intro s hs
    simp only [w']
    split_ifs with h1
    · linarith
    · exact hw s (Finset.mem_of_mem_erase hs)
  · exact mul_pos two_pos (hw β hβ)
  · rw [sum_four hα hαβ, ha, Finset.sum_congr rfl hr]
    linarith
  · have hrs : ∑ s ∈ (S.erase β).erase α, w' s • s = ∑ s ∈ (S.erase β).erase α, w s • s :=
      Finset.sum_congr rfl fun s hs => by rw [hr s hs]
    rw [sum_four hα hαβ, ha, hrs]
    module

lemma stalled_iff {x : E4} : x ∈ stalled S ↔ ∃ w : E4 → ℝ, (∀ s ∈ S, 0 < w s) ∧ ∑ s ∈ S, w s = 1 ∧ x = ∑ s ∈ S, w s • s := by
  constructor
  · rintro ⟨w, t, z, hw, ht, h1, _, rfl⟩
    have ht : t = 0 := ht
    subst ht
    exact ⟨w, hw, by simpa using h1, by simp⟩
  · rintro ⟨w, hw, h1, rfl⟩
    exact ⟨w, 0, 0, hw, rfl, by simpa using h1, trivial, by simp⟩

/-- At the vertex `α` the simplex and its half have the same directions. -/
lemma half_cone (hα : α ∈ S) (hβ : β ∈ S) (hαβ : α ≠ β) :
    coneAt (stalled S) α ⊆ coneAt (positive (S.erase β) {(1 / 2 : ℝ) • (α + β)}) α := by
  rintro v ⟨r, hr, hv⟩
  obtain ⟨w, hw, h1, hx⟩ := stalled_iff.mp hv
  refine ⟨r / 2, by positivity, ?_⟩
  let w' : E4 → ℝ := fun s => (if s = α then 1 / 2 else 0) + w s / 2
  have e1 : ∑ s ∈ S, w' s = 1 := by
    simp only [w', Finset.sum_add_distrib, Finset.sum_ite_eq', hα, if_true, ← Finset.sum_div, h1]
    norm_num
  have e2 : ∑ s ∈ S, w' s • s = α + (r / 2) • v := by
    have : ∑ s ∈ S, w' s • s = (1 / 2 : ℝ) • α + (1 / 2 : ℝ) • ∑ s ∈ S, w s • s := by
      simp only [w', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', hα, if_true,
        Finset.smul_sum, smul_smul]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by congr 1; ring
    rw [this, ← hx]; module
  rw [← e2]
  have hle : w β < 1 := by
    rw [sum_five hα hβ hαβ] at h1
    have h2 : 0 ≤ ∑ s ∈ (S.erase β).erase α, w s := Finset.sum_nonneg fun s hs =>
      (hw s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))).le
    linarith [hw α hα]
  refine mem_half hα hβ hαβ (fun s hs => ?_) e1 ?_
  · have := hw s hs
    simp only [w']
    split_ifs <;> positivity
  · simp only [w', if_true, hαβ.symm, if_false]
    linarith [hw α hα]

/-- The plane through the middle of the edge `α β` and the other vertices. -/
lemma split_normal (hF : Frame S c a ε) (hε' : ε ≤ 1 / 40) (hS : S.card = 5) (hα : α ∈ S) (hβ : β ∈ S)
    (hαβ : α ≠ β) (hab : a β = -a α) (ho : ∀ s ∈ S.erase β, ∀ t ∈ S.erase β, s ≠ t → ⟪a s, a t⟫_ℝ = 0) :
    ∃ n : E4, ⟪n, α - (1 / 2 : ℝ) • (α + β)⟫_ℝ = 1 ∧
      ∀ s ∈ (S.erase β).erase α, ⟪n, s - (1 / 2 : ℝ) • (α + β)⟫_ℝ = 0 := by
  have hα' : α ∈ S.erase β := Finset.mem_erase.mpr ⟨hαβ, hα⟩
  have hc : (S.erase β).card = 4 := by rw [Finset.card_erase_of_mem hβ, hS]
  have hF' := hF.mono (Finset.erase_subset β S)
  obtain ⟨s, hs, h0, hi⟩ := enum_four hc hα'
  have hmem : ∀ i, s i ∈ S.erase β := fun i => hi ▸ Finset.mem_image_of_mem s (Finset.mem_univ i)
  obtain ⟨u, hu⟩ := frame_corner hs (hi ▸ hF') (hF.mid_near hα hβ hab)
    fun i j hij => ho _ (hmem i) _ (hmem j) (hs.ne hij)
  obtain ⟨d, hd⟩ := hu.exists_dual (by linarith)
  refine ⟨d 0, ?_, fun t ht => ?_⟩
  · have := hd.dual 0 0
    rwa [h0, if_pos rfl] at this
  · rw [Finset.mem_erase] at ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hi ▸ ht.2)
    rw [hd.dual, if_neg]
    rintro rfl
    exact ht.1 h0

/-! ## The score -/

lemma ortho_swap (hF : Frame S c a ε) (hαβ : α ≠ β) (hα : α ∈ S) (hab : a β = -a α)
    (ho : ∀ s ∈ S.erase β, ∀ t ∈ S.erase β, s ≠ t → ⟪a s, a t⟫_ℝ = 0) :
    ∀ s ∈ S.erase α, ∀ t ∈ S.erase α, s ≠ t → ⟪a s, a t⟫_ℝ = 0 := by
  have hα' : α ∈ S.erase β := Finset.mem_erase.mpr ⟨hαβ, hα⟩
  intro s hs t ht hst
  rw [Finset.mem_erase] at hs ht
  by_cases h1 : s = β
  · subst h1
    rw [hab, inner_neg_left, ho α hα' t (Finset.mem_erase.mpr ⟨Ne.symm hst, ht.2⟩) (Ne.symm ht.1), neg_zero]
  · by_cases h2 : t = β
    · subst h2
      rw [hab, inner_neg_right, ho s (Finset.mem_erase.mpr ⟨hst, hs.2⟩) α hα' hs.1, neg_zero]
    · exact ho s (Finset.mem_erase.mpr ⟨h1, hs.2⟩) t (Finset.mem_erase.mpr ⟨h2, ht.2⟩) hst

/-- All four axes occur: the simplex is the union of its two halves. -/
theorem five_good : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset E4) (c p α β : E4) (a : E4 → E4) (ε : ℝ), 0 < ε → ε ≤ 1 / 40 →
    S.card = 5 → α ∈ S → β ∈ S → α ≠ β → a β = -a α → p ∈ S → Frame S c a ε → volume (stalled S) ≠ ∞ →
      (∀ s ∈ S.erase β, ∀ t ∈ S.erase β, s ≠ t → ⟪a s, a t⟫_ℝ = 0) → -(C * ε) ≤ wscore (stalled S) S S p := by
  obtain ⟨C, hC, h⟩ := half_piece
  refine ⟨C * 2, by positivity, fun S c p α β a ε hε hε' hS hα hβ hαβ hab hp hF hfin ho => ?_⟩
  have hCε : 0 ≤ C * ε := by positivity
  have hab' : a α = -a β := by rw [hab, neg_neg]
  have ho' := ortho_swap hF hαβ hα hab ho
  have hcomm : (1 / 2 : ℝ) • (β + α) = (1 / 2 : ℝ) • (α + β) := by rw [add_comm]
  by_cases p1 : p = β
  · subst p1
    have k := h S c p p α a ε hε hε' hS hβ hα hαβ.symm hab' (Finset.mem_erase.mpr ⟨hαβ.symm, hβ⟩) hF ho'
    have k2 := wscore_mono (V := S) (S1 := S.erase α) hfin (half_sub hβ hα hαβ.symm) (Finset.erase_subset _ _)
      (half_cone hβ hα hαβ.symm)
    linarith
  have kα := h S c p α β a ε hε hε' hS hα hβ hαβ hab (Finset.mem_erase.mpr ⟨p1, hp⟩) hF ho
  by_cases p2 : p = α
  · subst p2
    have k2 := wscore_mono (V := S) (S1 := S.erase β) hfin (half_sub hα hβ hαβ) (Finset.erase_subset _ _)
      (half_cone hα hβ hαβ)
    linarith
  have kβ := h S c p β α a ε hε hε' hS hβ hα hαβ.symm hab' (Finset.mem_erase.mpr ⟨p2, hp⟩) hF ho'
  obtain ⟨n, n1, n0⟩ := split_normal hF hε' hS hα hβ hαβ hab ho
  have hn : n ≠ 0 := by rintro rfl; simp at n1
  set m := (1 / 2 : ℝ) • (α + β) with hm
  rw [hcomm] at kβ
  have nβ : ⟪n, β - m⟫_ℝ = -1 := by
    have : β - m = -(α - m) := by rw [hm]; module
    rw [this, inner_neg_right, n1]
  have np := n0 p (Finset.mem_erase.mpr ⟨p2, Finset.mem_erase.mpr ⟨p1, hp⟩⟩)
  have hpm : ∀ x, ⟪n, x - p⟫_ℝ = ⟪n, x - m⟫_ℝ := by
    intro x
    have : x - p = (x - m) - (p - m) := by abel
    rw [this, inner_sub_right, np, sub_zero]
  have er : (S.erase α).erase β = (S.erase β).erase α := Finset.erase_right_comm
  -- the value of `n` on a combination
  have val : ∀ w : E4 → ℝ, ⟪n, ∑ s ∈ (S.erase β).erase α, w s • (s - m)⟫_ℝ = 0 := by
    intro w
    rw [inner_sum]
    exact Finset.sum_eq_zero fun s hs => by rw [real_inner_smul_right, n0 s hs, mul_zero]
  have v1 : ∀ x ∈ positive (S.erase β) {m}, 0 < ⟪n, x - p⟫_ℝ := by
    rintro x ⟨w, t, z, hw, ht, h1, hz, rfl⟩
    have hz : z = m := hz
    subst hz
    have e : (∑ s ∈ S.erase β, w s • s) + t • m - m = w α • (α - m) + ∑ s ∈ (S.erase β).erase α, w s • (s - m) := by
      rw [← sum_four hα hαβ (fun s => w s • (s - m))]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have : ∑ s ∈ S.erase β, w s = 1 - t := by linarith
      rw [this]; module
    rw [hpm, e, inner_add_right, val, real_inner_smul_right, n1]
    linarith [hw α (Finset.mem_erase.mpr ⟨hαβ, hα⟩)]
  have v2 : ∀ x ∈ positive (S.erase α) {m}, ⟪n, x - p⟫_ℝ < 0 := by
    rintro x ⟨w, t, z, hw, ht, h1, hz, rfl⟩
    have hz : z = m := hz
    subst hz
    have e : (∑ s ∈ S.erase α, w s • s) + t • m - m = w β • (β - m) + ∑ s ∈ (S.erase β).erase α, w s • (s - m) := by
      rw [← er, ← sum_four hβ hαβ.symm (fun s => w s • (s - m))]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have : ∑ s ∈ S.erase α, w s = 1 - t := by linarith
      rw [this]; module
    rw [hpm, e, inner_add_right, val, real_inner_smul_right, nβ]
    linarith [hw β (Finset.mem_erase.mpr ⟨hαβ.symm, hβ⟩)]
  have v0 : ∀ x ∈ stalled S, x ∈ positive (S.erase β) {m} ∨ x ∈ positive (S.erase α) {m} ∨ ⟪n, x - p⟫_ℝ = 0 := by
    intro x hx
    obtain ⟨w, hw, h1, rfl⟩ := stalled_iff.mp hx
    rcases lt_trichotomy (w β) (w α) with h | h | h
    · exact Or.inl (mem_half hα hβ hαβ hw h1 h)
    · refine Or.inr (Or.inr ?_)
      have e : (∑ s ∈ S, w s • s) - m = w β • (β - m) + (w α • (α - m) + ∑ s ∈ (S.erase β).erase α, w s • (s - m)) := by
        rw [← sum_five hα hβ hαβ (fun s => w s • (s - m))]
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [h1, one_smul]
      rw [hpm, e, inner_add_right, inner_add_right, val, real_inner_smul_right, real_inner_smul_right, n1, nβ, h]
      ring
    · have := mem_half hβ hα hαβ.symm hw h1 h
      rw [hcomm] at this
      exact Or.inr (Or.inl this)
  have sub2 : positive (S.erase α) {m} ⊆ stalled S := by
    have := half_sub hβ hα hαβ.symm
    rwa [hcomm] at this
  have key := wscore_split (V := S) (S1 := S.erase β) (S2 := S.erase α) hn hfin (half_sub hα hβ hαβ) sub2
    (Finset.erase_subset _ _) (Finset.erase_subset _ _) v1 v2 v0 (fun q q1 q2 => by
      rw [hpm]
      exact n0 q (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp q2).1, q1⟩))
  linarith

/-- The score of a five point label in a frame with an opposite pair. -/
theorem five_score : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset E4) (c p α β : E4) (a : E4 → E4) (ε : ℝ), 0 < ε → ε ≤ 1 / 40 →
    S.card = 5 → α ∈ S → β ∈ S → α ≠ β → a β = -a α → p ∈ S → Frame S c a ε → volume (stalled S) ≠ ∞ →
      -(C * ε) ≤ wscore (stalled S) S S p := by
  obtain ⟨C1, hC1, h1⟩ := five_good
  obtain ⟨C2, hC2, h2⟩ := bad_angle
  refine ⟨C1 + 12 * C2, by positivity, fun S c p α β a ε hε hε' hS hα hβ hαβ hab hp hF hfin => ?_⟩
  have p1 : 0 ≤ C1 * ε := by positivity
  have p2 : 0 ≤ C2 * ε := by positivity
  by_cases ho : ∀ s ∈ S.erase β, ∀ t ∈ S.erase β, s ≠ t → ⟪a s, a t⟫_ℝ = 0
  · have := h1 S c p α β a ε hε hε' hS hα hβ hαβ hab hp hF hfin ho
    linarith
  · push Not at ho
    obtain ⟨s, hs, t, ht, hst, hne⟩ := ho
    have hs' := Finset.mem_erase.mp hs
    have ht' := Finset.mem_erase.mp ht
    have hts : a t = -a s := (hF.ortho s hs'.2 t ht'.2 hst).resolve_left hne
    have hcard : (((S.erase β).erase t).image a).card ≤ 3 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem hβ, hS]
    obtain ⟨e, he, hperp⟩ := exists_perp _ hcard
    have k1 : ∀ x ∈ S, x ≠ β → x ≠ t → ⟪e, a x⟫_ℝ = 0 := fun x hx h1 h2 =>
      hperp _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩))
    have k2 : ⟪e, a t⟫_ℝ = 0 := by rw [hts, inner_neg_right, k1 s hs'.2 hs'.1 hst, neg_zero]
    have k3 : ⟪e, a β⟫_ℝ = 0 := by
      rw [hab, inner_neg_right, neg_eq_zero]
      by_cases h : α = t
      · rw [h]; exact k2
      · exact k1 α hα hαβ h
    have key := h2 S a c e p ∅ (stalled S) ε hε.le (by linarith) hp hF he (fun x hx => by
      by_cases h1 : x = β
      · rw [h1]; exact k3
      · by_cases h2 : x = t
        · rw [h2]; exact k2
        · exact k1 x hx h1 h2) (fun z hz => hz.elim) (by rw [mixed_eq]; exact Set.subset_union_left)
    have := wscore_ge_of_angle (stalled S) S S p
    linarith

/-! ## The frame of a label with five points -/

lemma enum_five (h : S.card = 5) : ∃ s : Fin 5 → E4, Function.Injective s ∧ ∀ i, s i ∈ S := by
  let e : Fin 5 ≃ S := (S.equivFinOfCardEq h).symm
  exact ⟨fun i => (e i : E4), Subtype.val_injective.comp e.injective, fun i => (e i).2⟩

variable {Y : Finset E4} {O : E4 ≃ₗᵢ[ℝ] E4} {h : ℝ}

theorem five_frame (hY : IsPacking (Y : Set E4)) (hP : Patch Y p O h) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 1000)
    (hS : legal Y S) (hp : p ∈ S) (hc : S.card = 5) :
    ∃ (c : E4) (a : E4 → E4) (α β : E4), α ∈ S ∧ β ∈ S ∧ α ≠ β ∧ a β = -a α ∧ Frame S c a h := by
  have h2 := sqrt_two_bounds
  have h2' := sqrt_two_mul
  obtain ⟨hSY, _, x, r, hr, hx⟩ := hS
  obtain ⟨q, hq, hqd⟩ := exists_partner hP hSY hr.le hx hp
  have hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 2 ≤ ‖s - t‖ := fun s hs t ht hst => by
    rw [← dist_eq_norm]; exact hY (hSY hs) (hSY ht) hst
  have hr0 : 0 ≤ r := by rw [← hx p hp]; exact dist_nonneg
  -- norms of differences of partners
  have hk : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ‖q s - q t‖ ^ 2 = 4 ∨ ‖q s - q t‖ ^ 2 = 8 := by
    intro s hs t ht hst
    obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 _ (sec1_1_H_lattice_covolume_proof.2.1 _ (hq s hs) _ (hq t ht))
    have e1 : O (q s - q t) = (s - t) - ((s - p - O (q s)) - (t - p - O (q t))) := by rw [map_sub]; abel
    have e2 : s - t = O (q s - q t) + ((s - p - O (q s)) - (t - p - O (q t))) := by rw [e1]; abel
    have b0 := norm_sub_le (s - p - O (q s)) (t - p - O (q t))
    have b1 : ‖q s - q t‖ ≤ ‖s - t‖ + 2 * h := by
      rw [← O.norm_map, e1]
      refine (norm_sub_le _ _).trans ?_
      linarith [hqd s hs, hqd t ht]
    have b2 : ‖s - t‖ ≤ ‖q s - q t‖ + 2 * h := by
      rw [← O.norm_map (q s - q t), e2, ← e2]
      nth_rewrite 1 [e2]
      refine (norm_add_le _ _).trans ?_
      linarith [hqd s hs, hqd t ht]
    have b3 : ‖s - t‖ ≤ 2 * √2 := by
      have := dist_triangle s x t
      rw [dist_comm s x, hx s hs, hx t ht, dist_eq_norm] at this
      linarith
    have b4 := hsep s hs t ht hst
    have b5 : (0 : ℝ) < k := by nlinarith [norm_nonneg (q s - q t)]
    have b6 : (k : ℝ) < 3 := by nlinarith [norm_nonneg (q s - q t)]
    have b7 : 0 < k := by exact_mod_cast b5
    have b8 : k < 3 := by exact_mod_cast b6
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · left; rw [hk]; norm_num
    · right; rw [hk]; norm_num
  have hex : ∃ α ∈ S, ∃ β ∈ S, α ≠ β ∧ ‖q α - q β‖ ^ 2 = 8 := by
    by_contra! hno
    obtain ⟨s, hs, hm⟩ := enum_five hc
    exact no_regular_five (fun i => q (s i)) (fun i => hq _ (hm i)) fun i j hij =>
      (hk _ (hm i) _ (hm j) (hs.ne hij)).resolve_right (hno _ (hm i) _ (hm j) (hs.ne hij))
  obtain ⟨α, hα, β, hβ, hαβ, h8⟩ := hex
  set v : E4 := (1 / 2 : ℝ) • (q α + q β) with hv
  -- the parallelogram identity
  have par : ∀ s, ‖q s - v‖ ^ 2 = (‖q s - q α‖ ^ 2 + ‖q s - q β‖ ^ 2) / 2 - 2 := by
    intro s
    have e1 : q s - v = (1 / 2 : ℝ) • ((q s - q α) + (q s - q β)) := by rw [hv]; module
    have e2 := parallelogram_law_with_norm ℝ (q s - q α) (q s - q β)
    have e3 : q s - q α - (q s - q β) = -(q α - q β) := by abel
    rw [e3, norm_neg] at e2
    rw [e1, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  -- the centre is near the midpoint
  have hmid : ‖x - (1 / 2 : ℝ) • (α + β)‖ ^ 2 ≤ 3 * h := by
    have e1 : x - (1 / 2 : ℝ) • (α + β) = (1 / 2 : ℝ) • ((x - α) + (x - β)) := by module
    have e2 := parallelogram_law_with_norm ℝ (x - α) (x - β)
    have e3 : x - α - (x - β) = -(α - β) := by abel
    rw [e3, norm_neg, ← dist_eq_norm x α, ← dist_eq_norm x β, hx α hα, hx β hβ] at e2
    rw [e1, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have b1 : ‖q α - q β‖ ≤ ‖α - β‖ + 2 * h := by
      have e4 : O (q α - q β) = (α - β) - ((α - p - O (q α)) - (β - p - O (q β))) := by rw [map_sub]; abel
      rw [← O.norm_map, e4]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_sub_le (α - p - O (q α)) (β - p - O (q β)), hqd α hα, hqd β hβ]
    have b2 : ‖q α - q β‖ = 2 * √2 := by
      have : (2 * √2) ^ 2 = 8 := by nlinarith
      rw [← this] at h8
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h8
    have b3 : r * r ≤ 2 := by nlinarith
    have b4 : 2 * √2 - 2 * h ≤ ‖α - β‖ := by linarith
    have b5 : 8 - 12 * h ≤ ‖α - β‖ * ‖α - β‖ := by nlinarith [norm_nonneg (α - β)]
    nlinarith
  have hall : ∀ s ∈ S, ‖q s - v‖ ^ 2 = 2 := by
    intro s hs
    by_cases s1 : s = α
    · rw [par, s1, sub_self, norm_zero, h8]; norm_num
    by_cases s2 : s = β
    · rw [par, s2, sub_self, norm_zero, norm_sub_rev, h8]; norm_num
    have e : O (q s - v) = ((s - x) + (x - (1 / 2 : ℝ) • (α + β))) - (s - p - O (q s)) +
        (1 / 2 : ℝ) • ((α - p - O (q α)) + (β - p - O (q β))) := by
      rw [hv, map_sub, map_smul, map_add]; module
    have b1 : ‖x - (1 / 2 : ℝ) • (α + β)‖ ≤ 1 / 10 := by nlinarith [norm_nonneg (x - (1 / 2 : ℝ) • (α + β))]
    have b2 : ‖q s - v‖ ≤ 1.6 := by
      rw [← O.norm_map, e]
      refine (norm_add_le _ _).trans ?_
      have c1 := norm_sub_le ((s - x) + (x - (1 / 2 : ℝ) • (α + β))) (s - p - O (q s))
      have c2 := norm_add_le (s - x) (x - (1 / 2 : ℝ) • (α + β))
      have c3 : ‖s - x‖ = r := by rw [← dist_eq_norm, dist_comm]; exact hx s hs
      have c4 : ‖(1 / 2 : ℝ) • ((α - p - O (q α)) + (β - p - O (q β)))‖ ≤ h := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith [norm_add_le (α - p - O (q α)) (β - p - O (q β)), hqd α hα, hqd β hβ]
      linarith [hqd s hs]
    have b3 : ‖q s - v‖ ^ 2 < 4 := by nlinarith [norm_nonneg (q s - v)]
    rw [par] at b3 ⊢
    rcases hk s hs α hα s1 with k1 | k1 <;> rcases hk s hs β hβ s2 with k2 | k2 <;> rw [k1, k2] at b3 ⊢ <;>
      linarith
  refine ⟨p + O v, fun s => O (q s - v), α, β, hα, hβ, hαβ, ?_, frame_of_partner hsep (by linarith) hq hqd hall⟩
  change O (q β - v) = -O (q α - v)
  rw [← map_neg]
  congr 1
  rw [hv]; module

end D4Crystallization.MixedSector
