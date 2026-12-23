-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AverageMoments

@[expose] public section

/-! A linear upper bound for the height ratio, followed by its
weighted sum. The only division is by a strictly positive height.
Paper: the chord bound, `signs:chord`.
-/
noncomputable section
namespace D4.Cell.Flag
open scoped Classical
open Finset

theorem chord_scalar {x y z m : ℝ} (hm : 2 ≤ m)
    (lx : 0 ≤ x) (hx : x ≤ 2)
    (ht : 0 ≤ 1-m*(2-y)/2) (rel : (x-y)*z^2 = x)
    (gap : (2-x)*z ≤ x) :
    (2-x)*z ≤ m*(2-x)+x*(1-m*(2-y)/2) := by
  rcases le_total z m with small|large
  · have q := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr hx)
    linarith only [q,mul_nonneg lx ht]
  have pm : 0 < m := by linarith
  have pz := pm.trans_le large
  have q : 0 ≤ z^2-m*(x+(2-x)*z)/2 := by
    have r := mul_le_mul_of_nonneg_left
      (show x+(2-x)*z ≤ 4 by linarith only [gap,hx]) pm.le
    nlinarith only [pow_le_pow_left₀ pm.le large 2, r, mul_le_mul_of_nonneg_right hm pm.le]
  have eq : z^2 * (m*(2-x)+x*(1-m*(2-y)/2) - (2-x)*z) =
      (x-(2-x)*z) * (z^2-m*(x+(2-x)*z)/2) := by
    linear_combination -(m*x/2) * rel
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (eq.symm ▸ mul_nonneg (sub_nonneg.mpr gap) q) (sq_pos_of_pos pz))

variable {S : Finset E} {i c z : E} {r a : ℝ}

theorem chord (h : Centre S c r) (k : Centre (S.erase i) z a)
    (pack : Separated S) (hi : i ∈ S) (sz : 3 ≤ S.card) :
    (2-r^2) ≤ bary S c i *
      ((S.card:ℝ)*(2-r^2)+r^2*moment (S.erase i) (a^2)) := by
  let t := dist c z
  have pt : 0 < t := gap_pos h k pack hi
  have m : (2:ℝ) ≤ (S.erase i).card := by
    exact_mod_cast (show 2 ≤ (S.erase i).card by rw [card_erase_of_mem hi]; omega)
  have mn := moment_nonneg k (separated_sub pack (erase_subset _ _))
  have rel : (r^2-a^2)*(r/t)^2 = r^2 := by
    rw [show r^2-a^2 = t^2 from by linarith only [erased_centre h k]]
    field_simp
  have gap : (2-r^2)*(r/t) ≤ r^2 := by
    rw [← mul_div_assoc,div_le_iff₀ pt]
    linarith only [mul_le_mul_of_nonneg_right (gap_linear h k pack hi) h.nonneg]
  have q := chord_scalar m (sq_nonneg r) (small h).le mn rel gap
  have m' : ((S.erase i).card : ℝ) + 1 = (S.card : ℝ) := by
    exact_mod_cast (show (S.erase i).card + 1 = S.card by rw [card_erase_of_mem hi]; omega)
  have u : 1 ≤ bary S c i * (1+r/t) := by
    field_simp
    linarith only [height_le h k pack hi]
  apply le_trans (show 2-r^2 ≤ (2-r^2)*(bary S c i*(1+r/t)) from
    le_mul_of_one_le_right (sub_nonneg.mpr (small h).le) u)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((bary_spec h).1 i hi).le
  change _ ≤ (S.card:ℝ)*(2-r^2)+r^2*(1-((S.erase i).card:ℝ)*(2-a^2)/2)
  rw [← m']
  linarith only [q]

def offset (S : Finset E) (x y : ℝ) : ℝ := 2*(2-x)+x*moment S y

theorem transfer (h : Centre S c r) (pack : Separated S) (sz : 3 ≤ S.card)
    (M : E → E) (A : E → ℝ) (sub : ∀ i ∈ S, Centre (S.erase i) (M i) (A i)) :
    ((S.card:ℝ)-2)*(2-r^2)*moment S (r^2) ≤
      ∑ i ∈ S, bary S c i * (offset (S.erase i) (r^2) (A i ^ 2) * surplus (S.erase i)) := by
  let f (i : E) := surplus (S.erase i)
  let g (i : E) := offset (S.erase i) (r^2) (A i ^ 2)
  have q (i) (hi : i ∈ S) :
      (2-r^2)*f i ≤ ((S.card:ℝ)-2)*(2-r^2)*(bary S c i * f i) +
        bary S c i * (g i * f i) := by
    have v := mul_le_mul_of_nonneg_right (chord h (sub i hi) pack hi sz)
      (surplus_nonneg (separated_sub pack (erase_subset i S)))
    unfold f g offset
    linarith only [v]
  have e := sum_le_sum q
  rw [← mul_sum,sum_add_distrib,← mul_sum] at e
  unfold f at e
  rw [raw_sum,weighted_sum h] at e
  unfold g at e
  linarith only [e]

end D4.Cell.Flag
