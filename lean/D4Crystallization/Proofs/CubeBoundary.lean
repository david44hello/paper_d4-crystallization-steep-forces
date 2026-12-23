-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.LatticeSum
public import Mathlib.Tactic.GCongr

/-! # Missing nearest neighbors in a finite lattice cluster

Sum the first coordinate over all sites that have a forward neighbor.
Translation by twice the first unit vector raises that coordinate by
two and its image stays in the cluster. The complementary sites must
supply the entire increase, so their number is at least `N/(1+L/2)`.
-/

public section
noncomputable section
namespace D4Crystallization
open Real Finset
open scoped Classical


private def stepVec : E4 := WithLp.toLp 2 fun i => if i = 0 then 2 else 0

private theorem step_zero : stepVec 0 = 2 := by simp [stepVec]

private theorem step_norm : ‖stepVec‖ = 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2), EuclideanSpace.real_norm_sq_eq]
  norm_num [stepVec, Fin.sum_univ_succ]

private theorem step_mem : stepVec ∈ H := by
  left
  refine ⟨fun i => if i = 0 then 1 else 0, fun i => ?_⟩
  by_cases hi : i = 0 <;> simp [stepVec, hi]

private def interiorPts (S : Finset E4) := S.filter (fun y => y + stepVec ∈ S)

private theorem boundary_count {S : Finset E4} {L : ℝ} (hL : 0 ≤ L)
    (hbox : ∀ v ∈ S, ∀ i, 0 ≤ v i ∧ v i ≤ L) :
    (S.card:ℝ) / (1 + L/2) ≤ ((S \ interiorPts S).card:ℝ) := by
  let A := interiorPts S
  have hA : A ⊆ S := filter_subset _ _
  have him : A.image (fun y => y + stepVec) ⊆ S := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hy).2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun z : E4 => z 0) him
    (fun z hz _ => (hbox z hz 0).1)
  rw [sum_image (fun _ _ _ _ h => add_right_cancel h)] at hsum
  have heq (x : E4) : (x + stepVec) 0 = x 0 + 2 := by
    change x 0 + stepVec 0 = _
    rw [step_zero]
  simp_rw [heq] at hsum
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_sdiff hA] at hsum
  have hbd := sum_le_sum (s := S \ A) (f := fun v : E4 => v 0) (g := fun _ => L)
    (fun v hv => (hbox v (mem_sdiff.mp hv).1 0).2)
  rw [sum_const, nsmul_eq_mul] at hbd
  have hc : ((S \ A).card:ℝ) + A.card = S.card := by
    rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA), sub_add_cancel]
  rw [div_le_iff₀ (by positivity : 0 < 1 + L/2)]
  change _ ≤ ((S \ A).card:ℝ) * _
  linarith

/-- A finite partial sum over distinct nonzero displacement vectors is bounded
by the full ordered lattice sum at the site. -/
private theorem partial_at_site {s : ℝ} (hs : 4 < s) {y : E4} (T : Finset E4)
    (hT : ∀ z ∈ T, z - y ∈ Hnz) :
    ∑ z ∈ T, ‖y - z‖ ^ (-s) ≤ Estar (fun r => r ^ (-s)) := by
  let f : ↥T → Hnz := fun z => ⟨z.val - y, hT z z.property⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (sub_left_inj.mp (congrArg (fun z : Hnz => z.val) h))
  have hsum := (summable_H_subset (S := Hnz) (fun _ hv => hv.1) hs).sum_le_tsum
    (T.attach.image f) (fun _ _ => by positivity)
  rw [sum_image hf.injOn] at hsum
  rw [← T.sum_attach (fun z => ‖y - z‖ ^ (-s))]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hsum
  intro z _
  change ‖y - z.val‖ ^ (-s) = ‖z.val - y‖ ^ (-s)
  rw [norm_sub_rev]

theorem cluster_deficit (hsub : ∀ v ∈ H, ∀ w ∈ H, v - w ∈ H)
    {s L : ℝ} (hs : 4 < s) (hL : 0 ≤ L) {S : Finset E4} (hS : (S : Set E4) ⊆ H)
    (hbox : ∀ v ∈ S, ∀ i, 0 ≤ v i ∧ v i ≤ L) :
    pairEnergy (fun r => r ^ (-s)) S ≤
      S.card * Estar (fun r => r ^ (-s)) - (2:ℝ)^(-s) * (S.card / (1+L/2)) := by
  let B := S \ interiorPts S
  let E := Estar (fun r => r ^ (-s))
  let term := fun y : E4 => ∑ z ∈ S.erase y, ‖y - z‖ ^ (-s)
  have hpt (y : E4) (hy : y ∈ S) :
      term y + (if y ∈ B then (2:ℝ)^(-s) else 0) ≤ E := by
    have hT : ∀ z ∈ S.erase y, z-y ∈ Hnz := by
      intro z hz
      obtain ⟨hne,hz'⟩ := mem_erase.mp hz
      exact ⟨hsub _ (hS hz') _ (hS hy), sub_ne_zero.mpr hne⟩
    split_ifs with hb
    · have hmiss : y + stepVec ∉ S := by
        intro h
        exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hy,h⟩)
      have hne : stepVec ≠ 0 := by
        intro h
        have := step_norm
        rw [h, norm_zero] at this
        norm_num at this
      have h := partial_at_site (y := y) hs (insert (y+stepVec) (S.erase y)) (by
        intro z hz
        rcases mem_insert.mp hz with rfl|h
        · rw [add_sub_cancel_left]
          exact ⟨step_mem,hne⟩
        · exact hT z h)
      rw [sum_insert (fun hz => hmiss (mem_erase.mp hz).2), norm_sub_rev, add_sub_cancel_left,
        step_norm, add_comm] at h
      exact h
    · rw [add_zero]
      exact partial_at_site hs _ hT
  have htotal := sum_le_sum hpt
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at htotal
  have hfilter : (S.filter (fun y => y ∈ B)) = B := by
    ext y
    simp [B]
  rw [hfilter] at htotal
  apply le_sub_iff_add_le.mpr
  refine le_trans (add_le_add le_rfl ?_) htotal
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (boundary_count hL hbox) (by positivity)

end D4Crystallization

