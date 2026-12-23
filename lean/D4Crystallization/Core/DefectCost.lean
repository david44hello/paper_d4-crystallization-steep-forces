-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Core.Patch
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import Mathlib.Tactic

/-!
# The local defect cost
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- The points of `X` at distance less than `5/2` from `x`, without `x`. -/
def nearPoints (X : Set E4) (x : E4) : Set E4 := {y | y ∈ X ∧ y ≠ x ∧ ‖y - x‖ < 5 / 2}

/-- The local defect cost at `x`: it vanishes exactly if `x` has 24 points at distance `2` and no other point nearer than `5/2`. -/
def defectCost (X : Set E4) (x : E4) : ℝ :=
  min 1 (|((nearPoints X x).ncard : ℝ) - 24| + ∑' y : nearPoints X x, (‖(y : E4) - x‖ - 2) ^ 2)

/-- The window form of the coercive inequalities: energy, pressure `P` times the excess volume, and `κ` times all local defect costs. -/
def WindowCoercive (W : ℝ → ℝ) (P e κ : ℝ) : Prop :=
  ∀ X : Finset E4, e * X.card + κ * ∑ x ∈ X, defectCost (X : Set E4) x ≤ pairEnergy W X + P * (unionVolume X - 8 * X.card)

private lemma defect_H_add {u v : E4} (hu : u ∈ H) (hv : v ∈ H) :
    u + v ∈ H := by
  have hsub := sec1_1_H_lattice_covolume_proof.2.1
  have hneg : -v ∈ H := by
    simpa only [zero_sub] using
      hsub 0 sec1_1_H_lattice_covolume_proof.1 v hv
  simpa only [sub_neg_eq_add] using hsub u hu (-v) hneg

private lemma defect_short_H_norm {v : E4} (hv : v ∈ H) (hne : v ≠ 0)
    (hlt : ‖v‖ < 5 / 2) : ‖v‖ = 2 := by
  have hlo := sec1_1_H_norms_proof.1 v hv hne
  obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 v hv
  have hbound :
      0 < ((5 / 2 : ℝ) - ‖v‖) * ((5 / 2 : ℝ) + ‖v‖) :=
    mul_pos (by linarith) (by linarith [norm_nonneg v])
  have hkltR : (k : ℝ) < 2 := by
    nlinarith
  have hklt : k < 2 := by
    exact_mod_cast hkltR
  have hkcases : k = 0 ∨ k = 1 := by omega
  rcases hkcases with rfl | rfl
  · norm_num at hk
    exact (hne hk).elim
  · norm_num at hk
    nlinarith [sq_nonneg (‖v‖ - 2)]

private lemma defect_isometry_norm_sub (f : E4 ≃ᵢ E4) (u v : E4) :
    ‖f u - f v‖ = ‖u - v‖ := by
  simpa only [dist_eq_norm] using f.dist_eq u v

private lemma defect_nearPoints_H_image (f : E4 ≃ᵢ E4) (v : E4) (hv : v ∈ H) :
    nearPoints (f '' H) (f v) = (fun r : E4 => f (r + v)) '' R := by
  ext y
  change
    (y ∈ f '' H ∧ y ≠ f v ∧ ‖y - f v‖ < 5 / 2) ↔
      y ∈ (fun r : E4 => f (r + v)) '' R
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hne, hlt⟩
    have hsub : w - v ∈ H :=
      sec1_1_H_lattice_covolume_proof.2.1 w hw v hv
    have hsub_ne : w - v ≠ 0 := by
      intro heq
      exact hne (congrArg f (sub_eq_zero.mp heq))
    have hsub_lt : ‖w - v‖ < 5 / 2 := by
      rwa [defect_isometry_norm_sub f w v] at hlt
    have hroot : w - v ∈ R :=
      ⟨hsub, defect_short_H_norm hsub hsub_ne hsub_lt⟩
    exact ⟨w - v, hroot, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    have hnorm : ‖f (r + v) - f v‖ = 2 := by
      rw [defect_isometry_norm_sub f (r + v) v]
      simpa using hr.2
    refine ⟨⟨r + v, defect_H_add hr.1 hv, rfl⟩, ?_, ?_⟩
    · intro heq
      change f (r + v) = f v at heq
      rw [heq, sub_self, norm_zero] at hnorm
      norm_num at hnorm
    · rw [hnorm]
      norm_num

private lemma defect_nearPoints_finite (X : Set E4) (hfin : LocallyFiniteSet X)
    (x : E4) : (nearPoints X x).Finite := by
  apply (hfin (‖x‖ + 5 / 2)).subset
  intro y hy
  refine ⟨hy.1, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ < ‖x‖ + 5 / 2 := by linarith [hy.2.2]

private lemma defect_closeNeighbors_finite (X : Set E4) (hfin : LocallyFiniteSet X)
    (x : E4) : (closeNeighbors X x).Finite := by
  apply (hfin (‖x‖ + √8)).subset
  intro y hy
  refine ⟨hy.1, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hlt : ‖y - x‖ < √8 := by
    simpa only [dist_eq_norm] using hy.2.2
  calc
    ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ < ‖x‖ + √8 := by linarith

private lemma defect_zero_data (X : Set E4) (hfin : LocallyFiniteSet X)
    (x : E4) (hx : defectCost X x = 0) :
    (nearPoints X x).ncard = 24 ∧
      ∀ y ∈ nearPoints X x, ‖y - x‖ = 2 := by
  classical
  have hsum_nonneg :
      0 ≤ ∑' y : nearPoints X x, (‖(y : E4) - x‖ - 2) ^ 2 :=
    tsum_nonneg (fun _ => sq_nonneg _)
  have hzero :
      |((nearPoints X x).ncard : ℝ) - 24| +
        (∑' y : nearPoints X x, (‖(y : E4) - x‖ - 2) ^ 2) = 0 := by
    unfold defectCost at hx
    by_cases hle :
        1 ≤ |((nearPoints X x).ncard : ℝ) - 24| +
          (∑' y : nearPoints X x, (‖(y : E4) - x‖ - 2) ^ 2)
    · rw [min_eq_left hle] at hx
      norm_num at hx
    · rwa [min_eq_right (le_of_lt (lt_of_not_ge hle))] at hx
  have habs : |((nearPoints X x).ncard : ℝ) - 24| = 0 := by
    apply le_antisymm
    · linarith
    · exact abs_nonneg _
  have hcardR : ((nearPoints X x).ncard : ℝ) = 24 := by
    have habs' := abs_eq_zero.mp habs
    linarith
  have hsum :
      (∑' y : nearPoints X x, (‖(y : E4) - x‖ - 2) ^ 2) = 0 := by
    linarith
  refine ⟨?_, ?_⟩
  · exact_mod_cast hcardR
  · intro y hy
    letI : Fintype (nearPoints X x) :=
      (defect_nearPoints_finite X hfin x).fintype
    have hsum_fin :
        (∑ z : nearPoints X x, (‖(z : E4) - x‖ - 2) ^ 2) = 0 := by
      simpa only [tsum_fintype] using hsum
    have hle := Finset.single_le_sum
      (f := fun z : nearPoints X x => (‖(z : E4) - x‖ - 2) ^ 2)
      (s := Finset.univ)
      (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (⟨y, hy⟩ : nearPoints X x))
    rw [hsum_fin] at hle
    have hsq : (‖y - x‖ - 2) ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    have hprod : (‖y - x‖ - 2) * (‖y - x‖ - 2) = 0 := by
      simpa only [pow_two] using hsq
    rcases mul_eq_zero.mp hprod with hz | hz <;> linarith

private lemma defect_regular_cell (hLi : LiLocalCount) (X : Set E4)
    (hfin : LocallyFiniteSet X) (hpack : IsPacking X) (x : E4) (hx : x ∈ X)
    (hcard : (nearPoints X x).ncard = 24)
    (hexact : ∀ y ∈ nearPoints X x, ‖y - x‖ = 2) :
    IsRegular24Cell (closeNeighbors X x) x := by
  classical
  have hsqrt : (2 : ℝ) < √8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
      Real.sqrt_nonneg (8 : ℝ)]
  have hweight : cubicWeight 2 = 1 := by
    unfold cubicWeight
    rw [max_eq_right (by linarith : 0 ≤ √8 - (2 : ℝ))]
    rw [div_self (by linarith : √8 - (2 : ℝ) ≠ 0)]
    norm_num
  have hweight_nonneg (d : ℝ) : 0 ≤ cubicWeight d := by
    unfold cubicWeight
    exact pow_nonneg
      (div_nonneg (le_max_left _ _) (by linarith)) 3
  let C : Finset E4 := (defect_closeNeighbors_finite X hfin x).toFinset
  let N : Finset E4 := (defect_nearPoints_finite X hfin x).toFinset
  have hout (y : E4) (hy : y ∉ C) :
      (if y ∈ X ∧ y ≠ x then cubicWeight (dist y x) else 0) = 0 := by
    by_cases hmem : y ∈ X ∧ y ≠ x
    · rw [if_pos hmem]
      have hdist : √8 ≤ dist y x := by
        by_contra! hlt
        apply hy
        change y ∈ (defect_closeNeighbors_finite X hfin x).toFinset
        simp only [Set.Finite.mem_toFinset]
        exact ⟨hmem.1, hmem.2, hlt⟩
      unfold cubicWeight
      rw [max_eq_left (by linarith : √8 - dist y x ≤ 0)]
      norm_num
    · rw [if_neg hmem]
  have hcount :
      cubicCount X x = ∑ y ∈ C, cubicWeight (dist y x) := by
    unfold cubicCount
    rw [tsum_eq_sum (s := C) hout]
    apply Finset.sum_congr rfl
    intro y hy
    have hyC : y ∈ closeNeighbors X x := by
      simpa only [C, Set.Finite.mem_toFinset] using hy
    exact if_pos ⟨hyC.1, hyC.2.1⟩
  have hNC : N ⊆ C := by
    intro y hy
    have hyN : y ∈ nearPoints X x := by
      simpa only [N, Set.Finite.mem_toFinset] using hy
    have hyC : y ∈ closeNeighbors X x := by
      refine ⟨hyN.1, hyN.2.1, ?_⟩
      rw [dist_eq_norm, hexact y hyN]
      exact hsqrt
    simpa only [C, Set.Finite.mem_toFinset] using hyC
  have hNcard : N.card = 24 := by
    have hNset : (N : Set E4) = nearPoints X x := by
      ext y
      simp [N]
    have hc : (N : Set E4).ncard = 24 := by
      rw [hNset]
      exact hcard
    simpa using hc
  have hsumN : (∑ y ∈ N, cubicWeight (dist y x)) = 24 := by
    calc
      (∑ y ∈ N, cubicWeight (dist y x)) = ∑ _y ∈ N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro y hy
        have hyN : y ∈ nearPoints X x := by
          simpa only [N, Set.Finite.mem_toFinset] using hy
        rw [dist_eq_norm, hexact y hyN, hweight]
      _ = 24 := by simp [hNcard]
  have hlower : (24 : ℝ) ≤ cubicCount X x := by
    rw [hcount, ← hsumN]
    exact Finset.sum_le_sum_of_subset_of_nonneg hNC
      (fun y _ _ => hweight_nonneg (dist y x))
  have hcount_eq : cubicCount X x = 24 :=
    le_antisymm (hLi X hpack x hx).1 hlower
  exact (hLi X hpack x hx).2.mp hcount_eq

private lemma defect_lattice_isometry :
    ∃ T : E4 ≃ₗᵢ[ℝ] E4,
      (fun z : E4 => T ((√2 : ℝ) • z)) '' D4 = H := by
  let L : E4 →ₗ[ℝ] E4 := Matrix.toEuclideanLin Q0
  have hcoords (x : E4) :
      L x = WithLp.toLp 2
        ![(x 0 + x 1) / √2, (x 0 - x 1) / √2,
          (x 2 + x 3) / √2, (x 2 - x 3) / √2] := by
    ext i
    change Matrix.mulVec Q0 (WithLp.ofLp x) i =
      (![(x 0 + x 1) / √2, (x 0 - x 1) / √2,
        (x 2 + x 3) / √2, (x 2 - x 3) / √2] : Fin 4 → ℝ) i
    fin_cases i <;>
      simp [Q0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnormsq (x : E4) :
      ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    change (∑ i : Fin 4, x i * x i) =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    simp only [Fin.sum_univ_four, pow_two]
  have hinv (a b : ℝ) :
      ((a + b) / √2 + (a - b) / √2) / √2 = a ∧
      ((a + b) / √2 - (a - b) / √2) / √2 = b := by
    constructor
    · rw [← add_div, div_div, ← pow_two, hs]
      ring
    · rw [← sub_div, div_div, ← pow_two, hs]
      ring
  have hLL (x : E4) : L (L x) = x := by
    ext i
    fin_cases i
    · simpa [hcoords] using (hinv (x 0) (x 1)).1
    · simpa [hcoords] using (hinv (x 0) (x 1)).2
    · simpa [hcoords] using (hinv (x 2) (x 3)).1
    · simpa [hcoords] using (hinv (x 2) (x 3)).2
  let LI : E4 →ₗᵢ[ℝ] E4 :=
    { toLinearMap := L
      norm_map' := by
        intro x
        have hpres : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [hnormsq (L x), hnormsq x]
          simp only [hcoords]
          change
            ((x 0 + x 1) / √2) ^ 2 + ((x 0 - x 1) / √2) ^ 2 +
              ((x 2 + x 3) / √2) ^ 2 + ((x 2 - x 3) / √2) ^ 2 =
            x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
          simp only [div_pow, hs]
          ring
        nlinarith [norm_nonneg (L x), norm_nonneg x] }
  have hsurj : Function.Surjective LI := by
    intro y
    exact ⟨L y, hLL y⟩
  refine ⟨LinearIsometryEquiv.ofSurjective LI hsurj, ?_⟩
  change (fun z : E4 => Matrix.toEuclideanLin Q0 ((√2 : ℝ) • z)) '' D4 = H
  exact eq_1_2_Q0_orthogonal_image_proof.2

private lemma defect_exact_frame (hLi : LiLocalCount) (X : Set E4)
    (hfin : LocallyFiniteSet X) (hpack : IsPacking X) (x : E4) (hx : x ∈ X)
    (hcard : (nearPoints X x).ncard = 24)
    (hexact : ∀ y ∈ nearPoints X x, ‖y - x‖ = 2) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame X x O 0 := by
  have hreg := defect_regular_cell hLi X hfin hpack x hx hcard hexact
  rcases hreg with ⟨_, _, U, hU⟩
  obtain ⟨T, hT⟩ := defect_lattice_isometry
  refine ⟨T.symm.trans U, ?_⟩
  intro r hr
  have hnorm : ‖T.symm r‖ = 2 := by
    calc
      ‖T.symm r‖ = ‖r‖ := T.symm.norm_map r
      _ = 2 := hr.2
  have hpre : ∃ z ∈ D4, T.symm r = (√2 : ℝ) • z := by
    have hrange :
        r ∈ (fun z : E4 => T ((√2 : ℝ) • z)) '' D4 := by
      rw [hT]
      exact hr.1
    rcases hrange with ⟨z, hz, heq⟩
    refine ⟨z, hz, ?_⟩
    simpa using congrArg T.symm heq.symm
  obtain ⟨q, hq, hdisp⟩ := (hU (T.symm r) hnorm).2 hpre
  refine ⟨q, hq.1, ?_⟩
  change ‖q - x - U (T.symm r)‖ ≤ 0
  simp only [hdisp, sub_self, norm_zero, le_refl]

/-- A nonempty locally finite set without defect cost is a rigid motion of `H`. -/
theorem rigid_of_no_defect (hLi : LiLocalCount) (Λ : Set E4) (hfin : LocallyFiniteSet Λ) (hne : Λ.Nonempty)
    (h : ∀ x ∈ Λ, defectCost Λ x = 0) : ∃ f : E4 ≃ᵢ E4, Λ = f '' H := by
  have hdata : ∀ p ∈ Λ, (nearPoints Λ p).ncard = 24 ∧
      ∀ q ∈ nearPoints Λ p, ‖q - p‖ = 2 := by
    intro p hp
    exact defect_zero_data Λ hfin p (h p hp)
  have hsep : ∀ p ∈ Λ, ∀ q ∈ Λ, p ≠ q → 2 ≤ ‖q - p‖ := by
    intro p hp q hq hpq
    by_cases hlt : ‖q - p‖ < 5 / 2
    · have heq := (hdata p hp).2 q ⟨hq, Ne.symm hpq, hlt⟩
      linarith
    · linarith [le_of_not_gt hlt]
  have hpack : IsPacking Λ := by
    intro p hp q hq hpq
    rw [dist_eq_norm, norm_sub_rev]
    exact hsep p hp q hq hpq
  have hnbr : ∀ p ∈ Λ, nbrs Λ p = nearPoints Λ p := by
    intro p hp
    ext q
    constructor
    · intro hq
      exact ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩
    · intro hq
      refine ⟨hq.1, hq.2.1, ?_⟩
      rw [(hdata p hp).2 q hq]
      norm_num
  have hlocal : LocalCrystal 1 1 Λ Λ := by
    refine {
      subset := fun _ hp => hp
      sep := ?_
      card := ?_
      frame := ?_
    }
    · intro p hp q hq hpq
      have htwo := hsep p hp q hq hpq
      linarith
    · intro p hp
      rw [hnbr p hp]
      exact (hdata p hp).1
    · intro p hp t ht ht1 hcalm
      obtain ⟨O, hO⟩ := defect_exact_frame hLi Λ hfin hpack p hp
        (hdata p hp).1 (hdata p hp).2
      refine ⟨O, ?_⟩
      intro r hr
      obtain ⟨q, hq, herr⟩ := hO r hr
      exact ⟨q, hq, herr.trans (by simpa only [one_mul] using ht)⟩
  apply rigid_of_exact 1 1 (by norm_num) (by norm_num) Λ hlocal hne
  intro p hp q hq
  rw [hnbr p hp] at hq
  exact (hdata p hp).2 q hq

theorem defectCost_H (f : E4 ≃ᵢ E4) (x : E4) (hx : x ∈ f '' H) : defectCost (f '' H) x = 0 := by
  rcases hx with ⟨v, hv, rfl⟩
  have hnear := defect_nearPoints_H_image f v hv
  have hinj : Function.Injective (fun r : E4 => f (r + v)) := by
    intro r s hrs
    exact add_right_cancel (f.injective hrs)
  have hcard : (nearPoints (f '' H) (f v)).ncard = 24 := by
    rw [hnear]
    calc
      ((fun r : E4 => f (r + v)) '' R).ncard = R.ncard :=
        Set.ncard_image_of_injective R hinj
      _ = 24 := eq_1_3_root_shell_proof.2
  have hexact : ∀ y ∈ nearPoints (f '' H) (f v), ‖y - f v‖ = 2 := by
    intro y hy
    rw [hnear] at hy
    rcases hy with ⟨r, hr, rfl⟩
    rw [defect_isometry_norm_sub f (r + v) v]
    simpa using hr.2
  have hsum :
      (∑' y : nearPoints (f '' H) (f v), (‖(y : E4) - f v‖ - 2) ^ 2) = 0 := by
    calc
      (∑' y : nearPoints (f '' H) (f v), (‖(y : E4) - f v‖ - 2) ^ 2) =
          ∑' _y : nearPoints (f '' H) (f v), (0 : ℝ) := by
            apply tsum_congr
            intro y
            rw [hexact (y : E4) y.property]
            norm_num
      _ = 0 := by simp
  norm_num [defectCost, hcard, hsum]

end D4Crystallization
