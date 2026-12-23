-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The two rational endpoints for π used in the contact and edge signs.
They follow from Mathlib's twenty-digit bounds `Real.pi_gt_d20` and `Real.pi_lt_d20`.
Paper: the bounds p₋ and p₊ of `cells:comparison`.
-/
namespace D4.Cell.Flag
open Real

theorem pi_limits : (31415926:ℝ)/10000000 ≤ π ∧ π ≤ (31415927:ℝ)/10000000 := by
  constructor
  · have := pi_gt_d20
    norm_num at this ⊢
    linarith
  · have := pi_lt_d20
    norm_num at this ⊢
    linarith

end D4.Cell.Flag
