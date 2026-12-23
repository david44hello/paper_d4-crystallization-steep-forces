-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellCentre

@[expose] public section

/-! Positive weights at the circumcentre of a strict cell.
The variance identity also applies to arbitrary points outside a face.
Paper: the positive circumcenter weights, `signs:weights`.
-/

noncomputable section
namespace D4.Cell.Flag
open scoped Classical RealInnerProductSpace
open Finset

abbrev Separated (S : Finset E) := (S : Set E).Pairwise fun i j => 2 ≤ dist i j

def Mass (S : Finset E) (c : E) (w : E → ℝ) : Prop :=
  (∀ i ∈ S, 0 < w i) ∧ (∑ i ∈ S, w i) = 1 ∧ c = ∑ i ∈ S, w i • i

def bary (S : Finset E) (c : E) : E → ℝ :=
  if h : ∃ w, Mass S c w then h.choose else fun _ => 0

variable {S F : Finset E} {i c z : E} {r a : ℝ}

theorem bary_spec (h : Centre S c r) :
    (∀ i ∈ S, 0 < bary S c i) ∧ (∑ i ∈ S, bary S c i) = 1 ∧
      c = ∑ i ∈ S, bary S c i • i := by
  have e : ∃ w, Mass S c w := h.interior
  rw [bary,dif_pos e]
  exact e.choose_spec

theorem average (h : Centre S c r) (z : E) :
    (∑ i ∈ S, bary S c i * dist i z ^ 2) = r^2 + dist c z ^ 2 := by
  obtain ⟨_,mass,ctr⟩ := bary_spec h
  have e : (∑ i ∈ S, bary S c i * (2 * ⟪i-c,z-c⟫)) = 0 := by
    simp_rw [mul_left_comm (bary S c _) 2, ← Finset.mul_sum,
      ← real_inner_smul_left, ← sum_inner, balanced mass ctr, inner_zero_left, mul_zero]
  have q (i : E) (hi : i ∈ S) :
      2 * ⟪i-c,z-c⟫ = (r^2 + dist c z ^ 2) - dist i z ^ 2 := by
    rw [dist_inner,h.eqdist i hi]
  rw [sum_congr rfl (fun i hi => congrArg (bary S c i * ·) (q i hi))] at e
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul] at e
  linarith only [e]

theorem small (h : Centre S c r) : r^2 < 2 := by
  have q := pow_lt_pow_left₀ h.small h.nonneg (by decide : 2 ≠ 0)
  rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at q

theorem erased_centre (h : Centre S c r) (k : Centre (S.erase i) z a) :
    r^2 = a^2 + dist c z ^ 2 := by
  rw [dist_comm]
  exact pyth k.mem k.eqdist (fun j hj => h.eqdist j (mem_erase.mp hj).2)

theorem omitted (h : Centre S c r) (k : Centre (S.erase i) z a) (hi : i ∈ S) :
    bary S c i * (dist i z ^ 2 - a^2) = 2 * dist c z ^ 2 := by
  have e := average h z
  have m := (bary_spec h).2.1
  rw [← sum_erase_add _ _ hi] at e m
  have d (j : E) (hj : j ∈ S.erase i) :
      bary S c j * dist j z ^ 2 = bary S c j * a^2 := by
    rw [dist_comm j z,k.eqdist j hj]
  rw [sum_congr rfl d,← sum_mul] at e
  linear_combination e - (a^2)*m + erased_centre h k

theorem gap_linear (h : Centre S c r) (k : Centre (S.erase i) z a)
    (pack : Separated S) (hi : i ∈ S) : 2 - r^2 ≤ r * dist c z := by
  have d (j : E) (hj : j ∈ S.erase i) : 4 ≤ dist j i ^ 2 := by
    have q := mem_erase.mp hj
    nlinarith only [pack q.2 hi q.1]
  have e := sum_le_sum (s:=S.erase i) fun j hj =>
    mul_le_mul_of_nonneg_left (d j hj) ((bary_spec k).1 j hj).le
  rw [← sum_mul,(bary_spec k).2.1,average k i,one_mul] at e
  have t := dist_triangle z c i
  rw [dist_comm z c,h.eqdist i hi] at t
  nlinarith only [e,erased_centre h k, pow_le_pow_left₀ dist_nonneg t 2]

theorem gap_pos (h : Centre S c r) (k : Centre (S.erase i) z a)
    (pack : Separated S) (hi : i ∈ S) : 0 < dist c z := by
  have t := (sub_pos.mpr (small h)).trans_le (gap_linear h k pack hi)
  exact pos_of_mul_pos_right t h.nonneg

theorem gap_bound (h : Centre S c r) (k : Centre (S.erase i) z a)
    (pack : Separated S) (hi : i ∈ S) : a^2 * r^2 ≤ 4*r^2-4 := by
  have e := pow_le_pow_left₀ (sub_pos.mpr (small h)).le (gap_linear h k pack hi) 2
  rw [mul_pow] at e
  linear_combination e - (r^2)*erased_centre h k

theorem gap_strict (h : Centre S c r) (k : Centre (S.erase i) z a)
    (pack : Separated S) (hi : i ∈ S) : a^2 < r^2 := by
  rw [erased_centre h k]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (gap_pos h k pack hi))

theorem height_le (h : Centre S c r) (k : Centre (S.erase i) z a)
    (pack : Separated S) (hi : i ∈ S) :
    dist c z ≤ bary S c i * (r + dist c z) := by
  have t := dist_triangle i c z
  rw [dist_comm i c,h.eqdist i hi] at t
  have e : dist i z ^ 2 - a^2 ≤ 2 * dist c z * (r + dist c z) := by
    nlinarith only [erased_centre h k, pow_le_pow_left₀ dist_nonneg t 2]
  have q := mul_le_mul_of_nonneg_left e ((bary_spec h).1 i hi).le
  rw [omitted h k hi] at q
  apply le_of_mul_le_mul_left _ (show 0 < 2 * dist c z from mul_pos (by norm_num) (gap_pos h k pack hi))
  linarith only [q]

end D4.Cell.Flag
