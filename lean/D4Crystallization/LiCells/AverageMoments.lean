-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AverageWeights

@[expose] public section

/-! Exact first moments of edge excess under deletion of one vertex.
Weights may be different in every face.
Paper: averages over faces, `signs:averages`.
-/

noncomputable section
namespace D4.Cell.Flag
open scoped Classical
open Finset

def excess (i j : E) : ℝ := if i = j then 0 else dist i j ^ 2 / 4 - 1
def star (S : Finset E) (i : E) := ∑ j ∈ S, excess i j
def surplus (S : Finset E) := (∑ i ∈ S, star S i)/2
def moment (S : Finset E) (x : ℝ) := 1 - S.card*(2-x)/2

variable {S F : Finset E} {i c z : E} {r a : ℝ}

theorem separated_sub (p : Separated S) (h : F ⊆ S) : Separated F :=
  fun _ hi _ hj ne => p (h hi) (h hj) ne

theorem excess_symm (i j : E) : excess i j = excess j i := by
  by_cases h : i = j
  · rw [h]
  simp [excess,h,Ne.symm h,dist_comm]

theorem excess_nonneg (p : Separated S) {i j : E} (hi : i ∈ S) (hj : j ∈ S) :
    0 ≤ excess i j := by
  rw [excess]
  split
  · exact le_rfl
  · rename_i e
    nlinarith only [p hi hj e]

theorem surplus_nonneg (p : Separated S) : 0 ≤ surplus S :=
  div_nonneg (sum_nonneg fun _ hi => sum_nonneg fun _ hj => excess_nonneg p hi hj) (by norm_num)

theorem sum_stars (S : Finset E) : (∑ i ∈ S, star S i) = 2*surplus S := by
  unfold surplus
  ring

theorem weight_eq (h : Centre S c r) (hi : i ∈ S) :
    bary S c i = (2-r^2)/2 + ∑ j ∈ S, bary S c j * excess j i := by
  have e := average h i
  rw [h.eqdist i hi] at e
  have v (j : E) : bary S c j * excess j i =
      bary S c j * dist j i ^ 2 / 4 - bary S c j + if j = i then bary S c j else 0 := by
    by_cases q : j = i
    · simp [q,excess]
    · simp only [excess,q,if_false]; ring
  simp_rw [v]
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,e,(bary_spec h).2.1,sum_ite_eq',if_pos hi]
  ring

theorem weight_floor (h : Centre S c r) (p : Separated S) (hi : i ∈ S) :
    (2-r^2)/2 ≤ bary S c i := by
  rw [weight_eq h hi]
  exact le_add_of_nonneg_right (sum_nonneg fun j hj =>
    mul_nonneg ((bary_spec h).1 j hj).le (excess_nonneg p hj hi))

theorem moment_eq (h : Centre S c r) :
    (∑ i ∈ S, bary S c i * star S i) = moment S (r^2) := by
  have g := sum_congr (s₁:=S) (s₂:=S) rfl (fun i hi => weight_eq h hi)
  rw [(bary_spec h).2.1,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm] at g
  simp only [← mul_sum] at g
  unfold moment star
  linarith only [g]

theorem moment_nonneg (h : Centre S c r) (p : Separated S) : 0 ≤ moment S (r^2) := by
  rw [← moment_eq h]
  exact sum_nonneg fun i hi => mul_nonneg ((bary_spec h).1 i hi).le
    (sum_nonneg fun _ hj => excess_nonneg p hi hj)

theorem erased (hi : i ∈ S) : surplus (S.erase i) = surplus S - star S i := by
  have t : (∑ j ∈ S.erase i, star S j) + star S i = ∑ j ∈ S, star S j :=
    sum_erase_add _ _ hi
  have k : (∑ j ∈ S.erase i, excess i j) = star S i := by
    have e := sum_erase_add S (excess i) hi
    rw [show excess i i = 0 by simp [excess],add_zero] at e
    exact e
  have q (j : E) : star S j = star (S.erase i) j + excess i j := by
    rw [excess_symm i j]
    exact (sum_erase_add S (excess j) hi).symm
  rw [sum_congr rfl (fun j _ => q j),sum_add_distrib,k] at t
  rw [sum_stars,sum_stars] at t
  linarith only [t]

theorem raw_sum (S : Finset E) :
    (∑ i ∈ S, surplus (S.erase i)) = ((S.card:ℝ)-2) * surplus S := by
  rw [sum_congr rfl fun _ hi => erased hi, sum_sub_distrib, sum_const,nsmul_eq_mul,sum_stars]
  ring

theorem weighted_sum (h : Centre S c r) :
    (∑ i ∈ S, bary S c i * surplus (S.erase i)) = surplus S - moment S (r^2) := by
  rw [sum_congr rfl (fun i hi => congrArg (bary S c i * ·) (erased hi))]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,(bary_spec h).2.1,moment_eq h,one_mul]

theorem surplus_two (h : Centre S c r) (n : S.card = 2) : surplus S = r^2 - 1 := by
  have k : (∑ i ∈ S, bary S c i * surplus (S.erase i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨j,e⟩ := card_eq_one.mp
      (show (S.erase i).card = 1 by rw [card_erase_of_mem hi,n])
    simp [e,surplus,star,excess]
  rw [weighted_sum h,moment,n] at k
  push_cast at k
  linarith only [k]

end D4.Cell.Flag
