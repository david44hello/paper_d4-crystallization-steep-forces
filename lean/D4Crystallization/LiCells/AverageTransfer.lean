-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AverageChord

@[expose] public section

/-! The same identity applies first to the three edges of a triangle,
then to the four triangles of a tetrahedron. The coefficients of the
affine term may have either sign.
Paper: averages over faces, `signs:averages`.
-/
noncomputable section
namespace D4.Cell.Flag
open scoped Classical
open Finset

variable {S : Finset E} {c : E} {r : ℝ}

def localTerm (S : Finset E) (i : E) (x y : ℝ) : ℝ :=
  offset (S.erase i) x y * surplus (S.erase i) -
    ((S.card:ℝ)-2)*(2-x)*moment S x

theorem merge (h : Centre S c r) (pack : Separated S) (sz : 3 ≤ S.card)
    (M : E → E) (A : E → ℝ) (sub : ∀ i ∈ S, Centre (S.erase i) (M i) (A i))
    (a b l : ℝ) (hl : 0 ≤ l) (f : E → ℝ)
    (bound : ∀ i ∈ S, a + b*(surplus (S.erase i) + moment S (r^2)) +
      l*localTerm S i (r^2) (A i ^ 2) ≤ f i) :
    a + b * surplus S ≤ ∑ i ∈ S, bary S c i * f i := by
  let K := ((S.card:ℝ)-2)*(2-r^2)*moment S (r^2)
  let g (i : E) := offset (S.erase i) (r^2) (A i ^ 2) * surplus (S.erase i)
  have e (i : E) (hi : i ∈ S) :
      bary S c i * (a + b*moment S (r^2) - l*K) +
        b * (bary S c i * surplus (S.erase i)) + l * (bary S c i * g i)
        ≤ bary S c i * f i := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (bound i hi) ((bary_spec h).1 i hi).le)
    unfold localTerm g K
    exact le_of_eq (by ring)
  have t := sum_le_sum e
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,
    (bary_spec h).2.1,weighted_sum h] at t
  have p : K ≤ ∑ i ∈ S, bary S c i * g i := transfer h pack sz M A sub
  linarith only [t,mul_le_mul_of_nonneg_left p hl]

def compensation (S : Finset E) (d : ℝ) :=
  -((2-d)*(5*d-8))/80 + (3*d-4)*surplus S/120

theorem compensation_nonneg_sum (h : Centre S c r) (p : Separated S) (n : S.card = 5) :
    0 ≤ ∑ i ∈ S, bary S c i * compensation (S.erase i) (r^2) := by
  have q (i) (hi : i ∈ S) :
      (2-r^2)/2 * surplus (S.erase i) ≤ bary S c i * surplus (S.erase i) :=
    mul_le_mul_of_nonneg_right (weight_floor h p hi)
      (surplus_nonneg (separated_sub p (erase_subset _ _)))
  have a := sum_le_sum q
  rw [← mul_sum,raw_sum,weighted_sum h,moment,n] at a
  push_cast at a
  have e (i : E) :
      bary S c i * compensation (S.erase i) (r^2) =
        bary S c i * (-((2-r^2)*(5*r^2-8))/80) +
        (3*r^2-4)/120 * (bary S c i * surplus (S.erase i)) := by
    unfold compensation
    ring
  rw [sum_congr rfl fun i _ => e i,sum_add_distrib,← sum_mul,← mul_sum,
    (bary_spec h).2.1,weighted_sum h,moment,n]
  push_cast
  linarith only [a]

end D4.Cell.Flag
