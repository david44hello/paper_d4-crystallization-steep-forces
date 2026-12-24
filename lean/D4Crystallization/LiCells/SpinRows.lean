-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinBern

@[expose] public section

/-!
# Exact power to Bernstein conversion at a rational cap

For an input monomial of degree k, multiply k copies of the linear
coordinate and n-k copies of the constant one. The row denominator is
n! d^n for a cap c/d. Integer elevation requires no rounding.
-/

namespace D4.Six.Box
open Finset

noncomputable section
variable (z : ℝ) (n : ℕ)

theorem bern_sum (m : ℕ) (f : ℕ → ℕ → ℝ) :
    bern z n (fun i => ∑ j ∈ range m, f j i) =
      ∑ j ∈ range m, bern z n (f j) := by
  induction m with
  | zero => simp [const]
  | succ m ih => simp only [sum_range_succ,plus,ih]

def weights (z : ℝ) (i : ℕ) := bern z 16 (fun j => if i=j then 1 else 0)

def linear (w f : ℕ → ℝ) := ∑ i ∈ range 17, w i * f i

theorem linear_eq (f : ℕ → ℝ) : linear (weights z) f = bern z 16 f := by
  have a := bern_sum z 16 17 (fun i j => f i * (if i=j then 1 else 0))
  simp only [mul z 16] at a
  rw [linear]
  simp_rw [mul_comm (weights z _) (f _)]
  unfold weights
  rw [← a]
  apply congr
  intro i hi
  have i17 : i ∈ range 17 := mem_range.mpr (by omega)
  simp [mul_ite,i17]

end
end D4.Six.Box
