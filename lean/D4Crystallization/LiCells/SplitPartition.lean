-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SplitBody
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-! Distinct children occupy disjoint open sets. Their measured volumes
exhaust the original, so arbitrary measurable windows split as well.
Paper: cells as unions of simplices, `signs:split` and `signs:double`.
-/
noncomputable section
namespace D4.Cell.Flag.Split
open MeasureTheory Deformation Finset
open scoped Classical ENNReal

theorem body_finite (A : Finset E) : volume (stalled A) ≠ ∞ := by
  have h : stalled A ⊆ convexHull ℝ (A : Set E) := by
    rintro x ⟨w,t,z,hw,ht,hs,_,hx⟩
    have t0 : t = 0 := ht
    rw [t0,zero_smul,add_zero] at hx
    rw [t0,add_zero] at hs
    exact mem_convexHull'.mpr ⟨w,fun y hy => (hw y hy).le,hs,hx.symm⟩
  exact measure_ne_top_of_subset h
    (A.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne

variable {B : Basis4} {A S : Finset E} {c p q x : E} {r : ℝ}

lemma after_move (fr : points B = A) (sub : S ⊆ A) (ctr : Centre S c r)
    (hp : p ∈ S) (hq : q ∈ A) (hx : x ∈ stalled (replaceAt A p c)) :
    ∃ t : ℝ, 0 < t ∧ coord B p x = t * bary S c p ∧
      (q ≠ p → t * (if q ∈ S then bary S c q else 0) < coord B q x) := by
  rw [← (body_move fr sub ctr hp).2] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have h := (mem_body fr).mp hy
  refine ⟨coord B p y,h p (sub hp),?_,?_⟩
  · rw [move_coord,coord_centre fr sub ctr (sub hp),if_pos hp,coord_site fr (sub hp) (sub hp),
      if_pos rfl]
    ring
  · intro ne
    rw [move_coord,coord_centre fr sub ctr hq,coord_site fr hq (sub hp),if_neg ne,sub_zero]
    exact lt_add_of_pos_left _ (h q hq)

lemma child_sub (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r) (hp : p ∈ S) :
    stalled (replaceAt A p c) ⊆ stalled A := by
  obtain ⟨B,hB⟩ := fr
  intro x hx
  apply (mem_body hB).mpr
  intro q hq
  obtain ⟨t,ht,ep,eq⟩ := after_move hB sub ctr hp hq hx
  by_cases qp : q = p
  · rw [qp,ep]
    exact mul_pos ht ((bary_spec ctr).1 _ hp)
  apply lt_of_le_of_lt _ (eq qp)
  refine mul_nonneg ht.le ?_
  split
  · exact ((bary_spec ctr).1 _ (by assumption)).le
  exact le_rfl

lemma child_cmp (fr : points B = A) (sub : S ⊆ A) (ctr : Centre S c r)
    (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) (hx : x ∈ stalled (replaceAt A p c)) :
    coord B p x * bary S c q < coord B q x * bary S c p := by
  obtain ⟨t,_,ep,eq⟩ := after_move fr sub ctr hp (sub hq) hx
  specialize eq ne.symm
  rw [if_pos hq] at eq
  rw [ep,mul_right_comm]
  exact mul_lt_mul_of_pos_right eq ((bary_spec ctr).1 p hp)

lemma children_disjoint (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r) :
    (S : Set E).PairwiseDisjoint (fun p => stalled (replaceAt A p c)) := by
  obtain ⟨B,hB⟩ := fr
  intro p hp q hq ne
  apply Set.disjoint_left.mpr
  intro x hxp hxq
  exact (child_cmp hB sub ctr hp hq ne hxp).not_ge
    (child_cmp hB sub ctr hq hp ne.symm hxq).le

lemma children_volume (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r) :
    volume.real (stalled A) = ∑ p ∈ S, volume.real (stalled (replaceAt A p c)) := by
  rw [sum_congr rfl (fun p hp => fr.volume sub ctr hp),← sum_mul,(bary_spec ctr).2.1,one_mul]

lemma children_ae (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r) :
    stalled A =ᵐ[volume] ⋃ p ∈ S, stalled (replaceAt A p c) := by
  have ms : MeasurableSet (⋃ p ∈ S, stalled (replaceAt A p c)) :=
    MeasurableSet.biUnion S.countable_toSet fun _ _ => stalled_measurable _
  have sb : (⋃ p ∈ S, stalled (replaceAt A p c)) ⊆ stalled A :=
    Set.iUnion₂_subset fun p hp => child_sub fr sub ctr hp
  have fin := body_finite A
  apply Filter.EventuallyEq.symm
  refine ae_eq_of_subset_of_measure_ge sb ?_ ms.nullMeasurableSet fin
  apply le_of_eq
  rw [← measureReal_eq_measureReal_iff fin (measure_ne_top_of_subset sb fin),
    measureReal_biUnion_finset (children_disjoint fr sub ctr)
      (fun _ _ => stalled_measurable _) (fun _ _ => body_finite _)]
  exact children_volume fr sub ctr

lemma children_window (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r)
    {W : Set E} (hw : MeasurableSet W) :
    volume.real (stalled A ∩ W) = ∑ p ∈ S, volume.real (stalled (replaceAt A p c) ∩ W) := by
  let f (p : E) := stalled (replaceAt A p c) ∩ W
  have hd : (S : Set E).PairwiseDisjoint f := by
    intro p hp q hq ne
    exact (children_disjoint fr sub ctr hp hq ne).mono Set.inter_subset_left Set.inter_subset_left
  have hm (p : E) (_ : p ∈ S) : MeasurableSet (f p) := (stalled_measurable _).inter hw
  have hf (p : E) (_ : p ∈ S) : volume (f p) ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_left (body_finite _)
  rw [← measureReal_biUnion_finset hd hm hf]
  apply measureReal_congr
  simp only [f,← Set.iUnion_inter]
  exact ae_eq_set_inter (children_ae fr sub ctr) (ae_eq_refl _)

end D4.Cell.Flag.Split
