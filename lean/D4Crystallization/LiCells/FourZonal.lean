-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AngularBase

@[expose] public section
/-! Normalized dimension-four zonal polynomials. -/
noncomputable section
namespace D4
namespace Short
open Finset

def U : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2*x
  | n+2, x => 2*x*U (n+1) x - U n x

def zonal (n : ℕ) (x : ℝ) : ℝ := U n x / ((n : ℝ)+1)

theorem U_zero (x : ℝ) : U 0 x = 1 := by rw [U]
theorem U_one (x : ℝ) : U 1 x = 2*x := by rw [U]
theorem U_step (n : ℕ) (x : ℝ) : U (n+2) x = 2*x*U (n+1) x - U n x := by rw [U]

theorem U_diag : ∀ n : ℕ, U n 1 = (n : ℝ)+1
  | 0 => by norm_num [U_zero]
  | 1 => by norm_num [U_one]
  | n+2 => by
    rw [U_step,U_diag (n+1),U_diag n]
    push_cast
    ring

theorem zonal_diag (n : ℕ) : zonal n 1 = 1 := by
  rw [zonal,U_diag]
  exact div_self (by positivity)

variable {ι : Type*}
def Positive (S : Finset ι) (t : ι → ι → ℝ) : Prop :=
  ∀ n (a : ι → ℝ), 0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i * a j * zonal n (t i j)

lemma Positive.simple {S : Finset ι} {t : ι → ι → ℝ} (p : Positive S t) (n : ℕ) :
    0 ≤ harm S t (zonal n) := by
  simpa only [one_mul,harm] using p n (fun _ => 1)

end Short
end D4
