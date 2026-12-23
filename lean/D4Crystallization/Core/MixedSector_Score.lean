-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.SectorScore

/-!
# Scores of pieces of a sector

The score of an arbitrary set `K` with labels, and its behaviour when `K` is cut by a hyperplane.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization.MixedSector

open Real MeasureTheory Filter Metric
open scoped ENNReal Classical InnerProductSpace
open _root_.D4.Cell

/-- The volume of the unit ball. -/
def unitB : ℝ := volume.real (closedBall (0 : E4) 1)

lemma unitB_pos : 0 < unitB := ball_volume_pos 0 one_pos

lemma angleAt_nonneg (K : Set E4) (p : E4) : 0 ≤ angleAt K p :=
  div_nonneg measureReal_nonneg measureReal_nonneg

lemma cone_ball_ne_top (K : Set E4) (p : E4) : volume (coneAt K p ∩ closedBall 0 1) ≠ ∞ :=
  measure_ne_top_of_subset Set.inter_subset_right measure_closedBall_lt_top.ne

lemma angleAt_le_of_subset {K P : Set E4} {p : E4} (hP : volume P ≠ ∞)
    (h : coneAt K p ∩ closedBall 0 1 ⊆ P) : angleAt K p ≤ volume.real P / unitB :=
  div_le_div_of_nonneg_right (measureReal_mono h hP) unitB_pos.le

lemma le_angleAt_of_subset {K P : Set E4} {p : E4}
    (h : P ⊆ coneAt K p ∩ closedBall 0 1) : volume.real P / unitB ≤ angleAt K p :=
  div_le_div_of_nonneg_right (measureReal_mono h (cone_ball_ne_top K p)) unitB_pos.le

lemma angleAt_le_of_cone {K L : Set E4} {p q : E4} (h : coneAt K p ⊆ coneAt L q) :
    angleAt K p ≤ angleAt L q :=
  le_angleAt_of_subset (Set.inter_subset_inter_left _ h)

lemma coneAt_mono {K L : Set E4} (h : K ⊆ L) (p : E4) : coneAt K p ⊆ coneAt L p :=
  fun _ ⟨r, hr, hv⟩ => ⟨r, hr, h hv⟩

lemma angleAt_mono {K L : Set E4} (h : K ⊆ L) (p : E4) : angleAt K p ≤ angleAt L p :=
  angleAt_le_of_cone (coneAt_mono h p)

lemma plane_null {n : E4} (hn : n ≠ 0) : volume {v : E4 | ⟪n, v⟫_ℝ = 0} = 0 := by
  have h : {v : E4 | ⟪n, v⟫_ℝ = 0} = ((ℝ ∙ n)ᗮ : Submodule ℝ E4) := by
    ext v
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [h]
  apply Measure.addHaar_submodule
  intro ht
  have : n ∈ (ℝ ∙ n)ᗮ := by rw [ht]; trivial
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  exact hn (inner_self_eq_zero.mp this)

/-- Upper bound of an angle by two pieces and a plane. -/
lemma angleAt_le_add {K K1 K2 : Set E4} {p q1 q2 n : E4} (hn : n ≠ 0)
    (h : ∀ v ∈ coneAt K p, v ∈ coneAt K1 q1 ∨ v ∈ coneAt K2 q2 ∨ ⟪n, v⟫_ℝ = 0) :
    angleAt K p ≤ angleAt K1 q1 + angleAt K2 q2 := by
  have hs : coneAt K p ∩ closedBall 0 1 ⊆ (coneAt K1 q1 ∩ closedBall 0 1) ∪ (coneAt K2 q2 ∩ closedBall 0 1) ∪
      {v : E4 | ⟪n, v⟫_ℝ = 0} := by
    rintro v ⟨hv, hb⟩
    rcases h v hv with h | h | h
    · exact Or.inl (Or.inl ⟨h, hb⟩)
    · exact Or.inl (Or.inr ⟨h, hb⟩)
    · exact Or.inr h
  have h1 := cone_ball_ne_top K1 q1
  have h2 := cone_ball_ne_top K2 q2
  have hm : volume.real (coneAt K p ∩ closedBall 0 1) ≤ volume.real (coneAt K1 q1 ∩ closedBall 0 1) +
      volume.real (coneAt K2 q2 ∩ closedBall 0 1) := by
    refine (measureReal_mono hs ?_).trans ((measureReal_union_le _ _).trans ?_)
    · simp only [ne_eq, measure_union_eq_top_iff, not_or]
      exact ⟨⟨h1, h2⟩, by rw [plane_null hn]; simp⟩
    · have h0 : volume.real {v : E4 | ⟪n, v⟫_ℝ = 0} = 0 := by rw [measureReal_def, plane_null hn]; rfl
      rw [h0, add_zero]
      exact measureReal_union_le _ _
  unfold angleAt
  rw [← add_div]
  exact div_le_div_of_nonneg_right hm unitB_pos.le

/-- Two sets on the two sides of a plane have additive volume inside a larger set. -/
lemma volume_split {A A1 A2 : Set E4} {q n : E4} (hA : volume A ≠ ∞) (h1 : A1 ⊆ A) (h2 : A2 ⊆ A)
    (hp1 : ∀ x ∈ A1, 0 < ⟪n, x - q⟫_ℝ) (hp2 : ∀ x ∈ A2, ⟪n, x - q⟫_ℝ < 0) :
    volume.real A1 + volume.real A2 ≤ volume.real A := by
  set U : Set E4 := {x | 0 < ⟪n, x - q⟫_ℝ} with hU
  have mU : MeasurableSet U := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have e := measureReal_inter_add_diff (μ := volume) (s := A) mU hA
  rw [← e]
  refine add_le_add (measureReal_mono (fun x hx => ⟨h1 hx, hp1 x hx⟩) ?_)
    (measureReal_mono (fun x hx => ⟨h2 hx, fun hu => (hp2 x hx).not_gt hu⟩) ?_)
  · exact measure_ne_top_of_subset Set.inter_subset_left hA
  · exact measure_ne_top_of_subset Set.diff_subset hA

lemma angleAt_add_le {K K1 K2 : Set E4} {q n : E4} (h1 : K1 ⊆ K) (h2 : K2 ⊆ K)
    (hp1 : ∀ x ∈ K1, 0 < ⟪n, x - q⟫_ℝ) (hp2 : ∀ x ∈ K2, ⟪n, x - q⟫_ℝ < 0) :
    angleAt K1 q + angleAt K2 q ≤ angleAt K q := by
  have key := volume_split (A := coneAt K q ∩ closedBall 0 1) (A1 := coneAt K1 q ∩ closedBall 0 1)
    (A2 := coneAt K2 q ∩ closedBall 0 1) (q := 0) (n := n) (cone_ball_ne_top K q)
    (Set.inter_subset_inter_left _ (coneAt_mono h1 q)) (Set.inter_subset_inter_left _ (coneAt_mono h2 q))
    (by
      rintro v ⟨⟨r, hr, hv⟩, _⟩
      have := hp1 _ hv
      rw [add_sub_cancel_left, real_inner_smul_right] at this
      rw [sub_zero]
      exact pos_of_mul_pos_right this hr.le)
    (by
      rintro v ⟨⟨r, hr, hv⟩, _⟩
      have := hp2 _ hv
      rw [add_sub_cancel_left, real_inner_smul_right] at this
      rw [sub_zero]
      exact neg_of_mul_neg_right this hr.le)
  unfold angleAt
  rw [← add_div]
  exact div_le_div_of_nonneg_right key unitB_pos.le

/-- The points that are nearest to `p` among the points of `S`. -/
def nearSet (S : Finset E4) (p : E4) : Set E4 := {x | ∀ s ∈ S, ‖x - p‖ ≤ ‖x - s‖}

/-- The score of a set `K` at `p`: nearest region with respect to `V`, edges to the points of `S`. -/
def wscore (K : Set E4) (V S : Finset E4) (p : E4) : ℝ :=
  volume.real (K ∩ nearSet V p) - 12 * angleAt K p +
    1 / 6 * ∑ q ∈ S.erase p, cubicWeight ‖q - p‖ * angleAt K ((1 / 2 : ℝ) • (p + q))

lemma cubicWeight_nonneg (d : ℝ) : 0 ≤ cubicWeight d := by
  unfold cubicWeight
  have h2 : (2 : ℝ) < √8 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have : 0 < √8 - 2 := by linarith
  positivity

lemma edge_sum_nonneg (K : Set E4) (S : Finset E4) (p : E4) :
    0 ≤ ∑ q ∈ S.erase p, cubicWeight ‖q - p‖ * angleAt K ((1 / 2 : ℝ) • (p + q)) :=
  Finset.sum_nonneg fun q _ => mul_nonneg (cubicWeight_nonneg _) (angleAt_nonneg _ _)

/-- A set with a small angle at `p` has a score that is not very negative. -/
lemma wscore_ge_of_angle (K : Set E4) (V S : Finset E4) (p : E4) : -(12 * angleAt K p) ≤ wscore K V S p := by
  have h1 : 0 ≤ volume.real (K ∩ nearSet V p) := measureReal_nonneg
  have h2 := edge_sum_nonneg K S p
  unfold wscore
  linarith

lemma edge_split {K K1 K2 : Set E4} {S S1 S2 : Finset E4} {p n : E4}
    (h1 : K1 ⊆ K) (h2 : K2 ⊆ K) (hS1 : S1 ⊆ S) (hS2 : S2 ⊆ S)
    (hp1 : ∀ x ∈ K1, 0 < ⟪n, x - p⟫_ℝ) (hp2 : ∀ x ∈ K2, ⟪n, x - p⟫_ℝ < 0)
    (hq : ∀ q ∈ S1, q ∈ S2 → ⟪n, q - p⟫_ℝ = 0) :
    (∑ q ∈ S1.erase p, cubicWeight ‖q - p‖ * angleAt K1 ((1 / 2 : ℝ) • (p + q))) +
      (∑ q ∈ S2.erase p, cubicWeight ‖q - p‖ * angleAt K2 ((1 / 2 : ℝ) • (p + q))) ≤
        ∑ q ∈ S.erase p, cubicWeight ‖q - p‖ * angleAt K ((1 / 2 : ℝ) • (p + q)) := by
  have ext (T : Finset E4) (hT : T ⊆ S) (L : Set E4) :
      (∑ q ∈ T.erase p, cubicWeight ‖q - p‖ * angleAt L ((1 / 2 : ℝ) • (p + q))) =
        ∑ q ∈ S.erase p, if q ∈ T then cubicWeight ‖q - p‖ * angleAt L ((1 / 2 : ℝ) • (p + q)) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext q
    simp only [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, hT h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [ext S1 hS1, ext S2 hS2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have hw := cubicWeight_nonneg ‖q - p‖
  have a1 := angleAt_mono h1 ((1 / 2 : ℝ) • (p + q))
  have a2 := angleAt_mono h2 ((1 / 2 : ℝ) • (p + q))
  have a0 := angleAt_nonneg K ((1 / 2 : ℝ) • (p + q))
  by_cases q1 : q ∈ S1 <;> by_cases q2 : q ∈ S2 <;> simp only [q1, q2, if_true, if_false, add_zero, zero_add]
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (angleAt_add_le (n := n) h1 h2 ?_ ?_) hw
    all_goals
      intro x hx
      have e : x - (1 / 2 : ℝ) • (p + q) = (x - p) - (1 / 2 : ℝ) • (q - p) := by module
      rw [e, inner_sub_right, real_inner_smul_right, hq q q1 q2, mul_zero, sub_zero]
    · exact hp1 x hx
    · exact hp2 x hx
  · exact mul_le_mul_of_nonneg_left a1 hw
  · exact mul_le_mul_of_nonneg_left a2 hw
  · positivity

/-- Scores add up when a set is cut by a plane through `p`. -/
lemma wscore_split {K K1 K2 : Set E4} {V S S1 S2 : Finset E4} {p n : E4} (hn : n ≠ 0) (hK : volume K ≠ ∞)
    (h1 : K1 ⊆ K) (h2 : K2 ⊆ K) (hS1 : S1 ⊆ S) (hS2 : S2 ⊆ S)
    (hp1 : ∀ x ∈ K1, 0 < ⟪n, x - p⟫_ℝ) (hp2 : ∀ x ∈ K2, ⟪n, x - p⟫_ℝ < 0)
    (h0 : ∀ x ∈ K, x ∈ K1 ∨ x ∈ K2 ∨ ⟪n, x - p⟫_ℝ = 0)
    (hq : ∀ q ∈ S1, q ∈ S2 → ⟪n, q - p⟫_ℝ = 0) :
    wscore K1 V S1 p + wscore K2 V S2 p ≤ wscore K V S p := by
  have e1 := edge_split h1 h2 hS1 hS2 hp1 hp2 hq
  have e2 : volume.real (K1 ∩ nearSet V p) + volume.real (K2 ∩ nearSet V p) ≤ volume.real (K ∩ nearSet V p) :=
    volume_split (measure_ne_top_of_subset Set.inter_subset_left hK) (Set.inter_subset_inter_left _ h1)
      (Set.inter_subset_inter_left _ h2) (fun x hx => hp1 x hx.1) (fun x hx => hp2 x hx.1)
  have e3 : angleAt K p ≤ angleAt K1 p + angleAt K2 p := by
    refine angleAt_le_add hn ?_
    rintro v ⟨r, hr, hv⟩
    rcases h0 _ hv with h | h | h
    · exact Or.inl ⟨r, hr, h⟩
    · exact Or.inr (Or.inl ⟨r, hr, h⟩)
    · rw [add_sub_cancel_left, real_inner_smul_right] at h
      exact Or.inr (Or.inr ((mul_eq_zero.mp h).resolve_left hr.ne'))
  unfold wscore
  linarith

/-- A piece that has the same directions at `p` bounds the score from below. -/
lemma wscore_mono {K K1 : Set E4} {V S S1 : Finset E4} {p : E4} (hK : volume K ≠ ∞)
    (h1 : K1 ⊆ K) (hS1 : S1 ⊆ S) (hc : coneAt K p ⊆ coneAt K1 p) :
    wscore K1 V S1 p ≤ wscore K V S p := by
  have e1 : (∑ q ∈ S1.erase p, cubicWeight ‖q - p‖ * angleAt K1 ((1 / 2 : ℝ) • (p + q))) ≤
      ∑ q ∈ S.erase p, cubicWeight ‖q - p‖ * angleAt K ((1 / 2 : ℝ) • (p + q)) := by
    refine (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (angleAt_mono h1 _) (cubicWeight_nonneg _)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase p hS1)
      fun q _ _ => mul_nonneg (cubicWeight_nonneg _) (angleAt_nonneg _ _)
  have e2 : volume.real (K1 ∩ nearSet V p) ≤ volume.real (K ∩ nearSet V p) :=
    measureReal_mono (Set.inter_subset_inter_left _ h1) (measure_ne_top_of_subset Set.inter_subset_left hK)
  have e3 := angleAt_le_of_cone hc
  unfold wscore
  linarith

/-- The nearest points of a point of the sector lie in the label. -/
lemma sector_inter_voronoi {Y S : Finset E4} (hY : IsPacking (Y : Set E4)) (hS : legal Y S) (p : E4) :
    sector Y S ∩ voronoiCell (Y : Set E4) p = sector Y S ∩ nearSet S p := by
  ext x
  constructor
  · rintro ⟨hx, hv⟩
    exact ⟨hx, fun s hs => hv s (hS.1 hs)⟩
  · rintro ⟨hx, hv⟩
    refine ⟨hx, fun q hq => ?_⟩
    obtain ⟨m, hm, hmin⟩ := Y.exists_min_image (dist x) ⟨q, hq⟩
    have hmS := sector_nearest hY hS hx hm hmin
    refine (hv m hmS).trans ?_
    simpa [dist_eq_norm] using hmin q hq

lemma siteScore_eq {Y S : Finset E4} (hY : IsPacking (Y : Set E4)) (hS : legal Y S) (p : E4) :
    siteScore Y S p = wscore (sector Y S) S S p := by
  unfold siteScore wscore
  rw [sector_inter_voronoi hY hS]

lemma sector_ne_top {Y S : Finset E4} (hY : IsPacking (Y : Set E4)) (hS : legal Y S) : volume (sector Y S) ≠ ∞ :=
  measure_ne_top_of_subset (sector_subset_full _ _) (full_finite hS hY)

end D4Crystallization.MixedSector
