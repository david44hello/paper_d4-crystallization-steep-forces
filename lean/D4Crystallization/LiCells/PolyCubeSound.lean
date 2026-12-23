-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyCube
public import D4Crystallization.LiCells.PolyExprSound
public import D4Crystallization.LiCells.WordBernBridge

@[expose] public section

/-! Soundness of the trivariate Bernstein checker: an accepted block gives a
nonnegative polynomial on the unit cube.
Paper: the sign checks of `cells:checks`.
-/

namespace D4.Cell.Flag.Cube
open D4.Credit.Triple D4.BernBlock D4.Six.Box
variable {u v t : ℝ} {w : ℕ}

theorem hit_side (h : 0 ≤ u) (h' : u ≤ 1) : Hit (side.span 1) u u := by
  refine ⟨?_,h,h',?_⟩ <;> norm_num [side,Edge.span,blend]

theorem Block.nonneg {b : Block} {p : Form} (ok : b.check w p = true)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ Form.val u v t p := by
  simp only [check,Bool.and_eq_true] at ok
  exact Bridge.nonneg (Form.valid w p) (by decide : 0 < (1:ℕ))
    (hit_side hu hu') (hit_side hv hv') (hit_side ht ht') ok.2
    (good_total ok.1 hu hu' hv hv' ht ht')

end D4.Cell.Flag.Cube
