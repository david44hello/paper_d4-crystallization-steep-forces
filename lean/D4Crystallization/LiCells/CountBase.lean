-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FourZonal

@[expose] public section

/-! Count definitions used both by the certificate trees and by the
    argument. The argument modules above may change without rebuilding
    the certificates. -/
noncomputable section
namespace D4
namespace Short
open Finset

/-- The dimension-four normalizations U_j(t)/(j+1), j = 1, ..., 5, with
    the five coefficients in sharp-count/team/holes/s3joint.json. -/
def kernel (x : ℝ) : ℝ :=
  7636774326155519/576460752303423488*x +
  1332883534079027/36028797018963968*((4*x^2-1)/3) +
  4661735095876931/144115188075855872*((8*x^3-4*x)/4) +
  2449687917271515/72057594037927936*((16*x^4-12*x^2+1)/5) +
  8156984935013927/576460752303423488*((32*x^5-32*x^3+6*x)/6)

variable {ι : Type*} {S : Finset ι} {t : ι → ι → ℝ} {b : ι → ℝ}

/-- Feasible sites have mutual cosines at most 3/4. -/
theorem globalCap (f : Feasible S t b) : between S t (3/4) := by
  intro i hi j hj ne
  have x := radRange (f.pos i hi).le (f.top i hi)
  have y := radRange (f.pos j hj).le (f.top j hj)
  refine (f.sep i hi j hj ne).trans ((capBoth x.1 y.1 x.2 y.2 y.2 le_rfl).trans ?_)
  have hr : 0 < R := by linarith only [radLow]
  unfold cap
  field_simp
  linarith only [radSquare]

variable [DecidableEq ι]

/-- The small-excess pairing step, as an assumption on a star. -/
def SmallPairing (S : Finset ι) (t : ι → ι → ℝ) (regular : Prop) : Prop :=
  ∀ b P Q, Split S P Q t b →
    between P t (20001/40000) → energy P t ≤ 9*sigma P b/4 →
    sigma P b < 0.0001 →
    S.card = 24 ∧ (∀ i ∈ S, b i = 1) ∧ regular

end Short
end D4
