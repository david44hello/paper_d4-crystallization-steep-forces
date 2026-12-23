-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellRay

@[expose] public section

/-!
# Exact partition of the open neighbourhood of radius √2

A stalled ray is assigned to its own nearest label. The inductive step
retains all strictly positive site weights of the terminal sector.
Paper: coverage, `partition:coverage`.
-/

noncomputable section
open Metric
namespace D4.Cell

variable {X J S : Finset E} {x c y p : E} {r a t : ℝ}

lemma Centre.stall (hc : Centre J c r) (X : Finset E) : c ∈ sector X J := by
  obtain ⟨w,hp,hs,hv⟩ := hc.interior
  exact ⟨w,0,c,hp,le_rfl,by simpa,by simp,by simpa using hv⟩

lemma Centre.stop (hc : Centre J c r) (hy : y ∈ visible X J)
    (he : x = t • c + (1-t) • y) (ht : 0 < t) (ht1 : t < 1) : x ∈ sector X J := by
  obtain ⟨w,hp,hs,hv⟩ := hc.interior
  refine ⟨fun p => t * w p, 1-t, y,fun p h => mul_pos ht (hp p h),
    (sub_pos.mpr ht1).le, ?_,fun _ => hy,?_⟩
  · rw [← Finset.mul_sum,hs]
    ring
  simp_rw [mul_smul, ← Finset.smul_sum, ← hv]
  exact he

lemma Centre.pull (hc : Centre J c r) (hjs : J ⊆ S)
    (hy : y ∈ sector X S) (he : x = t • c + (1-t) • y)
    (ht : 0 < t) (ht1 : t < 1) : x ∈ sector X S := by
  classical
  obtain ⟨u,hp,hs,hv⟩ := hc.interior
  let w (s : E) := if s ∈ J then u s else 0
  have hw : ∀ s, 0 ≤ w s := by
    intro s
    by_cases h : s ∈ J
    · simpa [w,h] using (hp s h).le
    simp [w,h]
  have hm : (∑ s ∈ S, w s) = 1 := by
    rw [← Finset.sum_subset hjs (by intro s _ hn; simp [w,hn]),← hs]
    exact Finset.sum_congr rfl fun s h => by simp [w,h]
  have hb : ∑ s ∈ S, w s • s = c := by
    rw [← Finset.sum_subset hjs (by intro s _ hn; simp [w,hn]),hv]
    exact Finset.sum_congr rfl fun s h => by simp [w,h]
  obtain ⟨v,b,z,hvp,hb0,h1,hz,hvy⟩ := hy
  have hd := sub_pos.mpr ht1
  refine ⟨fun s => t * w s + (1-t) * v s, (1-t)*b,z,
    fun s h => add_pos_of_nonneg_of_pos (mul_nonneg ht.le (hw s)) (mul_pos hd (hvp s h)),
    mul_nonneg hd.le hb0, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm]
    linarith [congrArg ((1-t) * ·) h1]
  · intro h
    exact hz (pos_of_mul_pos_right h hd.le)
  simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hb,
    add_assoc, ← smul_add, ← hvy]
  exact he

/-- Every nearest site belongs to the returned terminal label. -/
theorem cover_from (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    {J : Finset E} {x : E} {a : ℝ} (h : Near X J x a) : ∃ S, legal X S ∧ J ⊆ S ∧ x ∈ sector X S := by
  obtain ⟨c,r,hc⟩ := h.legal_label.centre hX
  by_cases he : x = c
  · exact ⟨J,h.legal_label,Finset.Subset.refl _,he.symm ▸ hc.stall X⟩
  obtain ⟨t,y,ht,ht1,hxy,hl | ⟨K,d,hjk,hK⟩⟩ := h.advance hc hX he
  · exact ⟨J,h.legal_label,Finset.Subset.refl _,hc.stop hl hxy ht ht1⟩
  obtain ⟨S,hS,hks,hy⟩ := cover_from hX hK
  have hjs := hjk.1.trans hks
  exact ⟨S,hS,hjs,hc.pull hjs hy hxy ht ht1⟩
termination_by X.card - J.card
decreasing_by
  have := Finset.card_lt_card hjk
  have := Finset.card_le_card hK.sub
  omega

theorem sector_cover (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (h : ∃ p ∈ X, dist x p < Real.sqrt 2) : ∃ S, legal X S ∧ x ∈ sector X S := by
  obtain ⟨J,a,hJ⟩ := nearest_exists h
  obtain ⟨S,hS,_,hs⟩ := cover_from hX hJ
  exact ⟨S,hS,hs⟩

theorem sector_nearest (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hS : legal X S) (hx : x ∈ sector X S) (hp : p ∈ X)
    (hm : ∀ q ∈ X, dist x p ≤ dist x q) : p ∈ S := by
  obtain ⟨q,hq,hq'⟩ := sector_sublevel hX hS hx
  obtain ⟨J,hJ⟩ := nearest_of_min hp ((hm q hq).trans_lt hq') hm
  obtain ⟨T,hT,hjt,ht⟩ := cover_from hX hJ
  rw [sector_unique hX hS hT hx ht]
  exact hjt (hJ.all_ties hp rfl)

theorem sector_unit (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hS : legal X S) (hx : x ∈ sector X S) (hp : p ∈ X) (hb : x ∈ ball p 1) :
    p ∈ S := by
  apply sector_nearest hX hS hx hp
  intro q hq
  by_cases he : p = q
  · exact he ▸ le_rfl
  have h := dist_triangle p x q
  rw [dist_comm p x] at h
  linarith [hX hp hq he,mem_ball.mp hb]

open Classical in
def labels (X : Finset E) : Finset (Finset E) := X.powerset.filter (legal X)

@[simp] lemma mem_labels : S ∈ labels X ↔ legal X S := by
  classical
  simp only [labels,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem sectors_eq (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) :
    (⋃ S ∈ labels X, sector X S) = ⋃ p ∈ X, ball p (Real.sqrt 2) := by
  ext x
  simp only [Set.mem_iUnion, mem_labels,mem_ball,exists_prop]
  exact ⟨fun ⟨_,hS,hx⟩ => sector_sublevel hX hS hx, sector_cover hX⟩

theorem sectors_pairwise (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) :
    (labels X : Set (Finset E)).PairwiseDisjoint (sector X) := by
  intro S hs T ht ne
  exact sector_disjoint hX (mem_labels.mp hs) (mem_labels.mp ht) ne

theorem vertex_cover (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (hp : p ∈ X) :
    ball p 1 ⊆ ⋃ S ∈ labels X, ⋃ (_ : p ∈ S), sector X S := by
  intro x hx
  have h1 : (1:ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  obtain ⟨S,hS,he⟩ := sector_cover hX ⟨p,hp,(mem_ball.mp hx).trans h1⟩
  exact Set.mem_iUnion₂.mpr ⟨S,mem_labels.mpr hS,
    Set.mem_iUnion.mpr ⟨sector_unit hX hS he hp hx,he⟩⟩


end D4.Cell
