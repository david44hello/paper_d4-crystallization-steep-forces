-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.StabilityBasis
public import D4Crystallization.Core.ShellField
public import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Finite rearrangements
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

open LJUpperAux (Φ Φ_apply Φ_mem Φ_surj)

/-! ## Interaction sums of the rearranged lattice -/

theorem pairTerm_neg (W : ℝ → ℝ) (z : E4) : pairTerm W (-z) = pairTerm W z := by
  simp only [pairTerm, neg_eq_zero, norm_neg]

theorem pairEnergy_pairTerm (W : ℝ → ℝ) (X : Finset E4) : pairEnergy W X = ∑ x ∈ X, ∑ y ∈ X, pairTerm W (x - y) := by
  rw [pairEnergy]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_erase X (f := fun y => pairTerm W (x - y)) (a := x) (by simp [pairTerm])]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [pairTerm, if_neg (sub_ne_zero.2 (Finset.mem_erase.1 hy).1.symm)]

theorem H_site_facts {W : ℝ → ℝ} (hd : LatticeDecay W) (x : E4) :
    (Summable fun y : {y : E4 // y ∈ H ∧ y ≠ x} => |W ‖(y : E4) - x‖|) ∧ siteSum W H x = latSum W 1 one_pos x := by
  have h := tsum_periodic (hBasis 1 one_pos) hd H_periodic x
  refine ⟨h.1, ?_⟩
  rw [siteSum, h.2, Finset.sum_singleton, sub_zero, latSum]

theorem siteSum_indicator (W : ℝ → ℝ) (C : Set E4) (x : E4) : siteSum W C x = ∑' y, C.indicator (fun y => pairTerm W (y - x)) y := by
  have h1 : siteSum W C x = ∑' y, Set.indicator {y : E4 | y ∈ C ∧ y ≠ x} (fun y => W ‖y - x‖) y := tsum_subtype {y : E4 | y ∈ C ∧ y ≠ x} fun y => W ‖y - x‖
  rw [h1]
  refine tsum_congr fun y => ?_
  by_cases hyC : y ∈ C
  · rw [Set.indicator_of_mem hyC]
    by_cases hyx : y = x
    · rw [Set.indicator_of_notMem fun h => h.2 hyx, pairTerm, if_pos (sub_eq_zero.2 hyx)]
    · rw [Set.indicator_of_mem (s := {y : E4 | y ∈ C ∧ y ≠ x}) ⟨hyC, hyx⟩, pairTerm, if_neg (sub_ne_zero.2 hyx)]
  · rw [Set.indicator_of_notMem hyC, Set.indicator_of_notMem fun h => hyC h.1]

theorem summable_indicator (W : ℝ → ℝ) (C : Set E4) (x : E4) :
    (Summable fun y : {y : E4 // y ∈ C ∧ y ≠ x} => |W ‖(y : E4) - x‖|) ↔ Summable (C.indicator fun y => |pairTerm W (y - x)|) := by
  have h1 : (Summable fun y : {y : E4 // y ∈ C ∧ y ≠ x} => |W ‖(y : E4) - x‖|) ↔
      Summable (Set.indicator {y : E4 | y ∈ C ∧ y ≠ x} fun y => |W ‖y - x‖|) := summable_subtype_iff_indicator (f := fun y : E4 => |W ‖y - x‖|) (s := {y : E4 | y ∈ C ∧ y ≠ x})
  rw [h1]
  refine summable_congr fun y => ?_
  by_cases hyC : y ∈ C
  · rw [Set.indicator_of_mem hyC]
    by_cases hyx : y = x
    · rw [Set.indicator_of_notMem fun h => h.2 hyx, pairTerm, if_pos (sub_eq_zero.2 hyx), abs_zero]
    · rw [Set.indicator_of_mem (s := {y : E4 | y ∈ C ∧ y ≠ x}) ⟨hyC, hyx⟩, pairTerm, if_neg (sub_ne_zero.2 hyx)]
  · rw [Set.indicator_of_notMem hyC, Set.indicator_of_notMem fun h => hyC h.1]

theorem tsum_sdiff_finset (C : Set E4) (B : Finset E4) (hB : ∀ y ∈ B, y ∈ C) (w : E4 → ℝ) (hs : Summable ((C \ (B : Set E4)).indicator w)) :
    ∑' y, (C \ (B : Set E4)).indicator w y = ∑' y, C.indicator w y - ∑ y ∈ B, w y := by
  have hfin : ∀ y ∉ B, (if y ∈ B then w y else 0) = 0 := fun y hy => if_neg hy
  have s3 : Summable fun y => if y ∈ B then w y else 0 := summable_of_ne_finset_zero hfin
  have e3 : ∑' y, (if y ∈ B then w y else 0) = ∑ y ∈ B, w y := by
    rw [tsum_eq_sum hfin]
    exact Finset.sum_congr rfl fun y hy => if_pos hy
  have e4 : ∑' y, C.indicator w y = ∑' y, ((C \ (B : Set E4)).indicator w y + if y ∈ B then w y else 0) := by
    refine tsum_congr fun y => ?_
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem (hB y hyB), Set.indicator_of_notMem fun h => h.2 (Finset.mem_coe.2 hyB), if_pos hyB, zero_add]
    · by_cases hyC : y ∈ C
      · rw [Set.indicator_of_mem hyC, Set.indicator_of_mem (s := C \ (B : Set E4)) ⟨hyC, fun h => hyB (Finset.mem_coe.1 h)⟩, if_neg hyB, add_zero]
      · rw [Set.indicator_of_notMem hyC, Set.indicator_of_notMem fun h => hyC h.1, if_neg hyB, add_zero]
  rw [e4, hs.tsum_add s3, e3]
  ring

theorem siteSum_sdiff {W : ℝ → ℝ} (hd : LatticeDecay W) (B : Finset E4) (hB : ∀ y ∈ B, y ∈ H) (x : E4) :
    (Summable fun y : {y : E4 // y ∈ H \ (B : Set E4) ∧ y ≠ x} => |W ‖(y : E4) - x‖|) ∧
      siteSum W (H \ (B : Set E4)) x = latSum W 1 one_pos x - ∑ y ∈ B, pairTerm W (y - x) := by
  obtain ⟨hs, hv⟩ := H_site_facts hd x
  have h1 := (summable_indicator W H x).1 hs
  have h2 : Summable ((H \ (B : Set E4)).indicator fun y => |pairTerm W (y - x)|) := by
    refine Summable.of_nonneg_of_le (fun y => Set.indicator_nonneg (fun _ _ => abs_nonneg _) y) (fun y => ?_) h1
    exact Set.indicator_le_indicator_of_subset Set.diff_subset (fun _ => abs_nonneg _) y
  refine ⟨(summable_indicator W _ x).2 h2, ?_⟩
  have h3 : Summable ((H \ (B : Set E4)).indicator fun y => pairTerm W (y - x)) := by
    refine Summable.of_norm_bounded h2 fun y => ?_
    by_cases hy : y ∈ H \ (B : Set E4)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.norm_eq_abs]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]
  rw [siteSum_indicator, tsum_sdiff_finset H B hB _ h3, ← siteSum_indicator, hv]

/-- The energy change of a rearrangement of `H` in closed form. -/
theorem energyChange_formula {W : ℝ → ℝ} (hd : LatticeDecay W) (A B : Finset E4) (hB : ∀ y ∈ B, y ∈ H) {e : ℝ}
    (he : ∑' v : Hnz, W ‖(v : E4)‖ = e) :
    energyChange W H A B = -(2 * B.card * e) + 2 * ∑ a ∈ A, latSum W 1 one_pos a +
      (∑ x ∈ B, ∑ y ∈ B, pairTerm W (x - y) - ∑ x ∈ B, ∑ y ∈ A, pairTerm W (x - y) - ∑ x ∈ A, ∑ y ∈ B, pairTerm W (x - y) +
        ∑ x ∈ A, ∑ y ∈ A, pairTerm W (x - y)) := by
  have hbe : ∑ x ∈ B, latSum W 1 one_pos x = B.card * e := by
    rw [Finset.sum_congr rfl fun x hx => (latSum_H W (hB x hx)).trans he, Finset.sum_const, nsmul_eq_mul]
  have hflip : ∀ X Y : Finset E4, ∑ x ∈ X, ∑ y ∈ Y, pairTerm W (y - x) = ∑ x ∈ X, ∑ y ∈ Y, pairTerm W (x - y) := by
    intro X Y
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← pairTerm_neg, neg_sub]
  have hAB : ∑ x ∈ B, ∑ y ∈ A, pairTerm W (x - y) = ∑ x ∈ A, ∑ y ∈ B, pairTerm W (x - y) := by
    rw [Finset.sum_comm]
    exact hflip A B
  rw [energyChange, pairEnergy_pairTerm, pairEnergy_pairTerm, Finset.sum_congr rfl fun x _ => (siteSum_sdiff hd B hB x).2,
    Finset.sum_congr (s₁ := B) rfl fun x _ => (siteSum_sdiff hd B hB x).2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hbe, hflip, hflip, hAB]
  ring

/-! ## A site with a defect -/

theorem isometry_combination (f : E4 ≃ᵢ E4) (x y z : E4) : f (x - y + z) = f x - f y + f z := by
  have h1 : ∀ v, f v = f.toRealAffineIsometryEquiv v := fun v => rfl
  have h2 := f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.map_vadd z (x - y)
  have h3 : (f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.linear) (x - y) = f x - f y := by
    have := f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.linearMap_vsub x y
    exact this
  rw [h3] at h2
  exact h2

/-- There are vectors of `H` outside every ball. -/
theorem H_far (ρ : ℝ) : ∃ u ∈ H, ρ < ‖u‖ := by
  refine ⟨axisVec 0 (⌈|ρ|⌉ + 1), axisVec_mem 0 _, ?_⟩
  rw [axisVec_norm]
  push_cast
  have h1 := Int.le_ceil |ρ|
  have h2 := le_abs_self ρ
  have h3 : (0 : ℝ) ≤ |ρ| := abs_nonneg ρ
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- If `H` is changed in finitely many points, some site has a defect. -/
theorem exists_defect (hLi : LiLocalCount) (A B : Finset E4) (hA : ∀ a ∈ A, a ∉ H) (hB : ∀ y ∈ B, y ∈ H) (hne : (A ∪ B).Nonempty) :
    ∃ x ∈ (H \ (B : Set E4)) ∪ (A : Set E4), 0 < defectCost ((H \ (B : Set E4)) ∪ (A : Set E4)) x := by
  by_contra hcon
  push Not at hcon
  set X : Set E4 := (H \ (B : Set E4)) ∪ (A : Set E4) with hX
  set S : ℝ := ∑ x ∈ A ∪ B, ‖x‖ with hS
  have hSle : ∀ x ∈ A ∪ B, ‖x‖ ≤ S := fun x hx => Finset.single_le_sum (f := fun x : E4 => ‖x‖) (fun _ _ => norm_nonneg _) hx
  have hfarB : ∀ u ∈ H, S < ‖u‖ → u ∈ X := fun u hu hn => Or.inl ⟨hu, fun h => by
    linarith [hSle u (Finset.mem_union_right _ (Finset.mem_coe.1 h))]⟩
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hfin : LocallyFiniteSet X := by
    intro ρ
    have h1 : (H ∩ Metric.ball 0 ρ).Finite := by
      rw [← coe_ballPts (hBasis 1 one_pos) H_periodic]
      exact Finset.finite_toSet _
    refine (h1.union A.finite_toSet).subset ?_
    rintro x ⟨hx | hx, hd⟩
    · exact Or.inl ⟨hx.1, hd⟩
    · exact Or.inr hx
  obtain ⟨u0, hu0, hu0n⟩ := H_far S
  obtain ⟨f, hf⟩ := rigid_of_no_defect hLi X hfin ⟨u0, hfarB u0 hu0 hu0n⟩ fun x hx => le_antisymm (hcon x hx) (defectCost_nonneg X x)
  have hclosed : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x - y + z ∈ X := by
    intro x hx y hy z hz
    rw [hf] at hx hy hz ⊢
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨z', hz', rfl⟩ := hz
    exact ⟨x' - y' + z', H_add (H_sub hx' hy') hz', isometry_combination f x' y' z'⟩
  have hHX : ∀ h ∈ H, h ∈ X := by
    intro h hh
    obtain ⟨u, hu, hun⟩ := H_far (S + ‖h‖)
    have h1 : h = (h + u) - (u + u) + u := by abel
    rw [h1]
    have hn1 : S < ‖h + u‖ := by
      have := norm_sub_norm_le u (-h)
      rw [sub_neg_eq_add, add_comm u h, norm_neg] at this
      linarith
    have hn2 : S < ‖u + u‖ := by
      have h2 : u + u = (2 : ℝ) • u := by module
      rw [h2, norm_smul]
      norm_num
      linarith [norm_nonneg h, norm_nonneg u]
    exact hclosed _ (hfarB _ (H_add hh hu) hn1) _ (hfarB _ (H_add hu hu) hn2) _ (hfarB _ hu (by linarith [norm_nonneg h]))
  obtain ⟨x, hx⟩ := hne
  rcases Finset.mem_union.1 hx with hxA | hxB
  · obtain ⟨u, hu, hun⟩ := H_far (S + ‖x‖)
    have h1 : x - 0 + u ∈ X := hclosed x (Or.inr (Finset.mem_coe.2 hxA)) 0 (hHX 0 sec1_1_H_lattice_covolume_proof.1) u (hHX u hu)
    rw [sub_zero] at h1
    rcases h1 with h2 | h2
    · refine hA x hxA ?_
      have := H_sub h2.1 hu
      rwa [add_sub_cancel_right] at this
    · have h3 := hSle _ (Finset.mem_union_left B (Finset.mem_coe.1 h2))
      have h4 := norm_sub_norm_le u (-x)
      rw [sub_neg_eq_add, add_comm u x, norm_neg] at h4
      linarith
  · rcases hHX x (hB x hxB) with h2 | h2
    · exact h2.2 (Finset.mem_coe.2 hxB)
    · exact hA x (Finset.mem_coe.1 h2) (hB x hxB)

/-! ## The periodic rearrangement -/

/-- The representatives of `H` modulo `K H` as points. -/
def repPts (K M : ℕ) : Finset E4 := (repBox K M).image fun n => per (hBasis 1 one_pos) n

/-- The representatives of the periodic rearrangement. -/
def rearranged (A B : Finset E4) (K M : ℕ) : Finset E4 := (repPts K M \ B) ∪ A

theorem repPts_mem_H {K M : ℕ} {x : E4} (hx : x ∈ repPts K M) : x ∈ H := by
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
  exact (mem_H_iff_per _).2 ⟨n, rfl⟩

theorem sum_repPts (K M : ℕ) (f : E4 → ℝ) : ∑ x ∈ repPts K M, f x = ∑ n ∈ repBox K M, f (per (hBasis 1 one_pos) n) := by
  rw [repPts, Finset.sum_image fun a _ c _ h => per_injective _ h]

theorem card_repPts (K M : ℕ) : (repPts K M).card = K ^ 4 := by
  rw [repPts, Finset.card_image_of_injective _ (per_injective _), card_repBox]

theorem sum_rearranged {A B : Finset E4} (hA : ∀ a ∈ A, a ∉ H) {K M : ℕ} (hBK : B ⊆ repPts K M) (f : E4 → ℝ) :
    ∑ x ∈ rearranged A B K M, f x = ∑ x ∈ repPts K M, f x - ∑ x ∈ B, f x + ∑ x ∈ A, f x := by
  have hdis : Disjoint (repPts K M \ B) A := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    exact hA x hxA (repPts_mem_H (Finset.mem_sdiff.1 hx).1)
  rw [rearranged, Finset.sum_union hdis, ← Finset.sum_sdiff hBK]
  ring

/-- A difference of two representatives in `K H` vanishes. -/
theorem repPts_unique {K M : ℕ} (hK' : (0 : ℝ) < K) {x y : E4} (hx : x ∈ repPts K M) (hy : y ∈ repPts K M) {d : Fin 4 → ℤ}
    (h : x - y = per (hBasis K hK') d) : x = y := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨n', hn', rfl⟩ := Finset.mem_image.1 hy
  have h1 : per (hBasis 1 one_pos) (n - n') = per (hBasis 1 one_pos) ((K : ℤ) • d) := by
    rw [per_sub, h, per_hBasis, per_one]
    ext i
    simp [Φ_apply]
    ring
  rw [rep_unique hn hn' (per_injective _ h1)]

theorem per_large {K : ℕ} (hK' : (0 : ℝ) < K) {d : Fin 4 → ℤ} (hn : ‖per (hBasis K hK') d‖ < 2 * K) : per (hBasis K hK') d = 0 := by
  rw [per_hBasis] at hn ⊢
  by_contra h
  have h1 : Φ d ≠ 0 := fun h2 => h (by rw [h2, smul_zero])
  have h2 := sec1_1_H_norms_proof.1 _ (Φ_mem d) h1
  rw [norm_smul, Real.norm_of_nonneg hK'.le] at hn
  nlinarith

theorem rearranged_periodic {A B : Finset E4} (hA : ∀ a ∈ A, a ∉ H) {K M : ℕ} (hK' : (0 : ℝ) < K)
    (hbig : ∀ a ∈ A, ∀ a' ∈ A, ‖a - a'‖ < 2 * K) (hne : (rearranged A B K M).Nonempty) :
    IsPeriodicWith {x | ∃ a ∈ rearranged A B K M, x - a ∈ Submodule.span ℤ (Set.range (hBasis K hK'))} (hBasis K hK') (rearranged A B K M) where
  nonempty := hne
  eq := rfl
  distinct := by
    intro x hx y hy h
    obtain ⟨d, hd⟩ := (mem_span_iff_per _ _).1 h
    have hdH : per (hBasis K hK') d ∈ H := by
      have h1 : per (hBasis K hK') d = per (hBasis 1 one_pos) ((K : ℤ) • d) := by
        rw [per_hBasis, per_one]
        ext i
        simp [Φ_apply]
        ring
      rw [h1]
      exact (mem_H_iff_per _).2 ⟨_, rfl⟩
    rcases Finset.mem_union.1 hx with hx1 | hx1 <;> rcases Finset.mem_union.1 hy with hy1 | hy1
    · exact repPts_unique hK' (Finset.mem_sdiff.1 hx1).1 (Finset.mem_sdiff.1 hy1).1 hd
    · exfalso
      refine hA y hy1 ?_
      have h1 : y = x - per (hBasis K hK') d := by rw [← hd]; abel
      rw [h1]
      exact H_sub (repPts_mem_H (Finset.mem_sdiff.1 hx1).1) hdH
    · exfalso
      refine hA x hx1 ?_
      have h1 : x = per (hBasis K hK') d + y := by rw [← hd]; abel
      rw [h1]
      exact H_add hdH (repPts_mem_H (Finset.mem_sdiff.1 hy1).1)
    · have h1 := hbig x hx1 y hy1
      rw [hd] at h1
      rw [per_large hK' h1] at hd
      exact sub_eq_zero.1 hd

/-- The energy of one period of the rearrangement. -/
theorem rearranged_energy {W : ℝ → ℝ} (hd : LatticeDecay W) {A B : Finset E4} (hA : ∀ a ∈ A, a ∉ H) (hB : ∀ y ∈ B, y ∈ H) {e : ℝ}
    (he : ∑' v : Hnz, W ‖(v : E4)‖ = e) {K M : ℕ} (hK : 0 < K) (hK' : (0 : ℝ) < K) (hBK : B ⊆ repPts K M) :
    ∑ x ∈ rearranged A B K M, ∑ y ∈ rearranged A B K M, latSum W K hK' (x - y) = (K : ℝ) ^ 4 * e - 2 * B.card * e + 2 * ∑ a ∈ A, latSum W 1 one_pos a +
      (∑ x ∈ B, ∑ y ∈ B, latSum W K hK' (x - y) - ∑ x ∈ B, ∑ y ∈ A, latSum W K hK' (x - y) - ∑ x ∈ A, ∑ y ∈ B, latSum W K hK' (x - y) +
        ∑ x ∈ A, ∑ y ∈ A, latSum W K hK' (x - y)) := by
  have hfold : ∀ z, ∑ x ∈ repPts K M, latSum W K hK' (x - z) = latSum W 1 one_pos z := fun z => by
    rw [sum_repPts]
    exact latSum_fold hd K M hK hK' z
  have hfold' : ∀ z, ∑ x ∈ repPts K M, latSum W K hK' (z - x) = latSum W 1 one_pos z := fun z => by
    rw [← hfold z]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← latSum_neg, neg_sub]
  have hH : ∀ x ∈ H, latSum W 1 one_pos x = e := fun x hx => (latSum_H W hx).trans he
  have hrep : ∑ x ∈ repPts K M, latSum W 1 one_pos x = (K : ℝ) ^ 4 * e := by
    rw [Finset.sum_congr rfl fun x hx => hH x (repPts_mem_H hx), Finset.sum_const, nsmul_eq_mul, card_repPts]
    push_cast
    ring
  have hbe : ∑ x ∈ B, latSum W 1 one_pos x = B.card * e := by
    rw [Finset.sum_congr rfl fun x hx => hH x (hB x hx), Finset.sum_const, nsmul_eq_mul]
  have hinner : ∀ x, ∑ y ∈ rearranged A B K M, latSum W K hK' (x - y) =
      latSum W 1 one_pos x - ∑ y ∈ B, latSum W K hK' (x - y) + ∑ y ∈ A, latSum W K hK' (x - y) := by
    intro x
    rw [sum_rearranged hA hBK, hfold']
  simp only [hinner]
  rw [sum_rearranged hA hBK]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ x ∈ repPts K M, ∑ y ∈ B, latSum W K hK' (x - y) = B.card * e := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => hfold y, hbe]
  have h2 : ∑ x ∈ repPts K M, ∑ y ∈ A, latSum W K hK' (x - y) = ∑ a ∈ A, latSum W 1 one_pos a := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => hfold y]
  rw [h1, h2, hrep, hbe]
  ring

/-- Near `x` the periodic rearrangement is the rearrangement of `H`, if the period is large. -/
theorem rearranged_near {A B : Finset E4} (hB : ∀ y ∈ B, y ∈ H) {K M : ℕ} (hK : 0 < K) (hK' : (0 : ℝ) < K) (hBK : B ⊆ repPts K M) (x : E4)
    (hbigA : ∀ a ∈ A, ‖x‖ + ‖a‖ + 5 / 2 < 2 * K) (hbigB : ∀ y ∈ B, ‖x‖ + ‖y‖ + 5 / 2 < 2 * K) (d : E4) (hd : ‖d‖ < 5 / 2) :
    (x + d ∈ {x | ∃ a ∈ rearranged A B K M, x - a ∈ Submodule.span ℤ (Set.range (hBasis K hK'))}) ↔ x + d ∈ (H \ (B : Set E4)) ∪ (A : Set E4) := by
  have hKH : ∀ n, per (hBasis K hK') n ∈ H := by
    intro n
    have h1 : per (hBasis K hK') n = per (hBasis 1 one_pos) ((K : ℤ) • n) := by
      rw [per_hBasis, per_one]
      ext i
      simp [Φ_apply]
      ring
    rw [h1]
    exact (mem_H_iff_per _).2 ⟨_, rfl⟩
  have hsmall : ∀ z : E4, ‖x‖ + ‖z‖ + 5 / 2 < 2 * K → ‖x + d - z‖ < 2 * K := by
    intro z hz
    have h1 := norm_sub_le (x + d) z
    have h2 := norm_add_le x d
    linarith
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨n, hn⟩ := (mem_span_iff_per _ _).1 h
    rcases Finset.mem_union.1 ha with ha1 | ha1
    · obtain ⟨har, haB⟩ := Finset.mem_sdiff.1 ha1
      have hy : x + d = per (hBasis K hK') n + a := by rw [← hn]; abel
      refine Or.inl ⟨by rw [hy]; exact H_add (hKH n) (repPts_mem_H har), fun hyB => haB ?_⟩
      have h1 := repPts_unique hK' (hBK (Finset.mem_coe.1 hyB)) har hn
      rw [← h1]
      exact Finset.mem_coe.1 hyB
    · have h1 := hsmall a (hbigA a ha1)
      rw [hn] at h1
      rw [per_large hK' h1] at hn
      rw [sub_eq_zero.1 hn]
      exact Or.inr (Finset.mem_coe.2 ha1)
  · rintro (⟨hy, hyB⟩ | hyA)
    · obtain ⟨m, hm⟩ := (mem_H_iff_per _).1 hy
      obtain ⟨⟨n, c⟩, hnc⟩ := (rep_bijective (K := K) (M := M) hK).2 m
      change (n : Fin 4 → ℤ) - (K : ℤ) • c = m at hnc
      have h0 : per (hBasis 1 one_pos) ((K : ℤ) • c) = per (hBasis K hK') c := by
        rw [per_one, per_hBasis]
        ext i
        simp [Φ_apply]
        ring
      have h1 : x + d = per (hBasis 1 one_pos) n - per (hBasis K hK') c := by rw [hm, ← hnc, per_sub, h0]
      have hnr : per (hBasis 1 one_pos) n ∈ repPts K M := Finset.mem_image_of_mem _ n.2
      refine ⟨per (hBasis 1 one_pos) n, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hnr, fun hnB => hyB ?_⟩), ?_⟩
      · have h2 := hsmall _ (hbigB _ hnB)
        have h3 : x + d - per (hBasis 1 one_pos) n = -per (hBasis K hK') c := by rw [h1]; abel
        rw [h3, norm_neg] at h2
        rw [per_large hK' h2, sub_zero] at h1
        rw [h1]
        exact Finset.mem_coe.2 hnB
      · refine (mem_span_iff_per _ _).2 ⟨-c, ?_⟩
        have h4 : per (hBasis K hK') (-c) = -per (hBasis K hK') c := by
          have := per_sub (hBasis K hK') 0 c
          have h0' : per (hBasis K hK') 0 = 0 := by simp [per]
          rwa [zero_sub, h0', zero_sub] at this
        rw [h4, h1]
        abel
    · exact ⟨x + d, Finset.mem_union_right _ (Finset.mem_coe.1 hyA), by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- A finite subset of `H` lies among the representatives for all large periods. -/
theorem repPts_large (T : Finset E4) (hT : ∀ y ∈ T, y ∈ H) : ∃ M : ℕ, ∀ K : ℕ, 2 * M + 1 ≤ K → T ⊆ repPts K M := by
  choose! n hn using fun y hy => (mem_H_iff_per y).1 (hT y hy)
  refine ⟨∑ y ∈ T, ∑ i, (n y i).natAbs, fun K hK y hy => ?_⟩
  refine Finset.mem_image.2 ⟨n y, mem_repBox.2 fun i => ?_, (hn y hy).symm⟩
  have h1 : (n y i).natAbs ≤ ∑ i, (n y i).natAbs := Finset.single_le_sum (f := fun i => (n y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∑ i, (n y i).natAbs ≤ ∑ y ∈ T, ∑ i, (n y i).natAbs :=
    Finset.single_le_sum (f := fun y => ∑ i, (n y i).natAbs) (fun _ _ => Nat.zero_le _) hy
  omega

/-- Corollary 1.6 for every potential with a window inequality whose value `e` is the energy of `H`. -/
theorem stable_of_windowCoercive (hLi : LiLocalCount) (W : ℝ → ℝ) (P e κ : ℝ) (hκ : 0 < κ) (hP : 0 ≤ P)
    (hW : WindowCoercive W P e κ) (hd : LatticeDecay W) (he : ∑' v : Hnz, W ‖(v : E4)‖ = e) :
    StrictlyStable W H (e + 8 * P) := by
  intro A B hA hB hne
  refine ⟨fun x => (siteSum_sdiff hd B hB x).1, ?_⟩
  obtain ⟨x, hx, hg⟩ := exists_defect hLi A B hA hB hne
  set X : Set E4 := (H \ (B : Set E4)) ∪ (A : Set E4) with hX
  set g := defectCost X x with hgdef
  -- the representatives contain `B` and, if it is a lattice point, `x`
  obtain ⟨M, hM⟩ := repPts_large (if x ∈ H then insert x B else B) (by
    intro y hy
    split_ifs at hy with h
    · rcases Finset.mem_insert.1 hy with rfl | h1
      · exact h
      · exact hB y h1
    · exact hB y hy)
  set S : ℝ := ‖x‖ + ∑ y ∈ A ∪ B, ‖y‖ + 5 / 2 with hS
  have hSle : ∀ y ∈ A ∪ B, ‖y‖ ≤ ∑ y ∈ A ∪ B, ‖y‖ := fun y hy => Finset.single_le_sum (f := fun x : E4 => ‖x‖) (fun _ _ => norm_nonneg _) hy
  have hlim : Tendsto (fun k : ℕ => -(2 * B.card * e) + 2 * ∑ a ∈ A, latSum W 1 one_pos a +
      (∑ x ∈ B, ∑ y ∈ B, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y) - ∑ x ∈ B, ∑ y ∈ A, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y) -
        ∑ x ∈ A, ∑ y ∈ B, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y) + ∑ x ∈ A, ∑ y ∈ A, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y)))
      atTop (nhds (energyChange W H A B)) := by
    rw [energyChange_formula hd A B hB he]
    have h1 : ∀ X Y : Finset E4, Tendsto (fun k : ℕ => ∑ x ∈ X, ∑ y ∈ Y, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y)) atTop
        (nhds (∑ x ∈ X, ∑ y ∈ Y, pairTerm W (x - y))) := fun X Y =>
      tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun y _ => latSum_limit hd (x - y)
    exact ((((h1 B B).sub (h1 B A)).sub (h1 A B)).add (h1 A A)).const_add _
  have hev : ∀ᶠ k : ℕ in atTop, (e + 8 * P) * ((A.card : ℝ) - B.card) + κ * g ≤ -(2 * B.card * e) + 2 * ∑ a ∈ A, latSum W 1 one_pos a +
      (∑ x ∈ B, ∑ y ∈ B, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y) - ∑ x ∈ B, ∑ y ∈ A, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y) -
        ∑ x ∈ A, ∑ y ∈ B, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y) + ∑ x ∈ A, ∑ y ∈ A, latSum W ((k + 1 : ℕ) : ℝ) (by positivity) (x - y)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 * M + ⌈S⌉₊ + 1)] with k hk
    set K : ℕ := k + 1 with hKdef
    have hK : 0 < K := Nat.succ_pos k
    have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hKS : S < K := by
      have h1 := Nat.le_ceil S
      have h2 : ((⌈S⌉₊ : ℕ) : ℝ) < K := by exact_mod_cast (by omega : ⌈S⌉₊ < K)
      linarith
    have hT := hM K (by omega)
    have hBK : B ⊆ repPts K M := by
      split_ifs at hT with h
      · exact (Finset.subset_insert x B).trans hT
      · exact hT
    have hxF : x ∈ rearranged A B K M := by
      rcases hx with ⟨hxH, hxB⟩ | hxA
      · rw [if_pos hxH] at hT
        exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hT (Finset.mem_insert_self x B), fun h => hxB (Finset.mem_coe.2 h)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_coe.1 hxA)
    have hbig : ∀ a ∈ A, ∀ a' ∈ A, ‖a - a'‖ < 2 * K := by
      intro a ha a' ha'
      have h1 := norm_sub_le a a'
      have h2 := hSle a (Finset.mem_union_left B ha)
      have h3 := hSle a' (Finset.mem_union_left B ha')
      linarith [norm_nonneg x]
    have hsum0 : 0 ≤ ∑ y ∈ A ∪ B, ‖y‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hΛ := rearranged_periodic (B := B) (M := M) hA hK' hbig ⟨x, hxF⟩
    have hmain := periodic_window (hBasis K hK') hP hκ.le hW hd hΛ
    have hvol : (volume (ZSpan.fundamentalDomain (hBasis (K : ℝ) hK'))).toReal = 8 * (K : ℝ) ^ 4 := cellVol_hBasis K hK'
    have hcost : g ≤ ∑ a ∈ rearranged A B K M, defectCost {x | ∃ a ∈ rearranged A B K M, x - a ∈ Submodule.span ℤ (Set.range (hBasis K hK'))} a := by
      have h1 : g = defectCost {x | ∃ a ∈ rearranged A B K M, x - a ∈ Submodule.span ℤ (Set.range (hBasis K hK'))} x := by
        refine (defectCost_translate fun d hdn => ?_).symm
        refine rearranged_near hB hK hK' hBK x (fun a ha => ?_) (fun y hy => ?_) d hdn
        · linarith [hSle a (Finset.mem_union_left B ha)]
        · linarith [hSle y (Finset.mem_union_right A hy)]
      rw [h1]
      exact Finset.single_le_sum (f := fun a => defectCost _ a) (fun _ _ => defectCost_nonneg _ _) hxF
    have hen : (rearranged A B K M).card * periodEnergy W {x | ∃ a ∈ rearranged A B K M, x - a ∈ Submodule.span ℤ (Set.range (hBasis K hK'))}
        (rearranged A B K M) = ∑ x ∈ rearranged A B K M, ∑ y ∈ rearranged A B K M, latSum W K hK' (x - y) := by
      have hN : ((rearranged A B K M).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨x, hxF⟩).ne'
      rw [periodEnergy, mul_inv_cancel_left₀ hN]
      exact Finset.sum_congr rfl fun a _ => (tsum_periodic (hBasis K hK') hd hΛ a).2
    have hcard : ((rearranged A B K M).card : ℝ) = (K : ℝ) ^ 4 - B.card + A.card := by
      have h1 := sum_rearranged (M := M) hA hBK fun _ => (1 : ℝ)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_repPts] at h1
      rw [h1]
      push_cast
      ring
    rw [hen, rearranged_energy hd hA hB he hK hK' hBK, hvol, hcard] at hmain
    have h2 := mul_le_mul_of_nonneg_left hcost hκ.le
    linarith
  have hfin := ge_of_tendsto hlim hev
  have h3 : 0 < κ * g := mul_pos hκ hg
  linarith

end D4Crystallization
