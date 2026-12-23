-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PivotSums

@[expose] public section

/-! Positive semidefiniteness via an approximate square root and an
    exact, diagonally dominant remainder. The square root can be any
    integer table. Its method of construction plays no role. -/
noncomputable section
namespace D4
namespace Dominance
open Finset
variable {ι : Type*} [DecidableEq ι]

def charge (A : ι → ι → ℝ) (i j : ι) :=
  if i = j then A i j else -|A i j|

omit [DecidableEq ι] in
lemma cross (x y z : ℝ) : (x^2+y^2)*(-|z|) ≤ 2*(x*y*z) := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h]
    linarith only [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x-y))]

lemma step (A : ι → ι → ℝ) (x : ι → ℝ) (i j : ι) :
    ((x i)^2+(x j)^2)*charge A i j ≤ 2*(x i*x j*A i j) := by
  unfold charge
  split
  · rename_i eq
    subst j
    exact le_of_eq (by ring)
  · exact cross _ _ _

theorem psd {S : Finset ι} {A : ι → ι → ℝ}
    (sym : ∀ i ∈ S, ∀ j ∈ S, A i j = A j i)
    (h : ∀ i ∈ S, 0 ≤ ∑ j ∈ S, charge A i j) : Zonal.PSD S A := by
  intro x
  have row : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (x i)^2*charge A i j :=
    sum_nonneg fun i hi => by rw [← mul_sum]; exact mul_nonneg (sq_nonneg _) (h i hi)
  have col : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (x j)^2*charge A i j := by
    rw [sum_comm]
    apply row.trans
    apply le_of_eq
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [charge,sym i hi j hj,eq_comm (a:=i) (b:=j)]
  have z := sum_le_sum (s:=S) fun i _ => sum_le_sum (s:=S) fun j _ => step A x i j
  simp only [add_mul,sum_add_distrib,← mul_sum] at row z
  linarith only [row,col,z]

omit [DecidableEq ι] in
lemma scaled {S : Finset ι} {A B E : ι → ι → ℝ} {c : ℝ}
    (pos : 0 < c) (sq : Zonal.PSD S B) (rest : Zonal.PSD S E)
    (id : ∀ i ∈ S, ∀ j ∈ S, c*A i j = B i j + E i j) : Zonal.PSD S A := by
  intro a
  apply nonneg_of_mul_nonneg_right _ pos
  apply (sq.add rest a).trans
  apply le_of_eq
  simp only [mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [← id i hi j hj]
  ring

end Dominance
end D4
