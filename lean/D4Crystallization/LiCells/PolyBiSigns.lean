-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyBiSound
public import D4Crystallization.LiCells.PolyBiData
public import D4Crystallization.LiCells.PolyLow
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The two bivariate signs used by the edge comparison: `nonnegG` on
[0,1] × [1/3,1], from the Bernstein form in `PolyLow`, and `nonnegEdge`
for the first variable in [577/1000, 1], from the rectangle data.
Paper: the sign checks of `cells:checks`.
-/

namespace D4.Cell.Flag.Poly
open Bi Form
set_option maxHeartbeats 4000000

theorem nonnegG (u v : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1)
    (lv : (1/3) ≤ v) (hv : v ≤ 1) : 0 ≤ val u v 0 testG := by
  simpa only [testG, val_g, Form.val_x, Form.val_y] using nonnegGBern lo hi lv hv

theorem nonnegEdge (u v : ℝ) (lo : (577/1000) ≤ u) (hi : u ≤ 1)
    (lv : 0 ≤ v) (hv : v ≤ 1) : 0 ≤ val u v 0 testEdge := by
  rcases le_total u ((1577/2000):ℝ) with h0 | h0
  · rcases le_total v ((1/2):ℝ) with h1 | h1
    · apply Rect.nonneg rectEdge_0_ok <;> norm_num [rectEdge_0] <;> linarith
    · rcases le_total u ((2731/4000):ℝ) with h2 | h2
      · rcases le_total v ((3/4):ℝ) with h3 | h3
        · apply Rect.nonneg rectEdge_1_ok <;> norm_num [rectEdge_1] <;> linarith
        · rcases le_total u ((5039/8000):ℝ) with h4 | h4
          · apply Rect.nonneg rectEdge_2_ok <;> norm_num [rectEdge_2] <;> linarith
          · apply Rect.nonneg rectEdge_3_ok <;> norm_num [rectEdge_3] <;> linarith
      · rcases le_total v ((3/4):ℝ) with h3 | h3
        · apply Rect.nonneg rectEdge_4_ok <;> norm_num [rectEdge_4] <;> linarith
        · apply Rect.nonneg rectEdge_5_ok <;> norm_num [rectEdge_5] <;> linarith
  · rcases le_total v ((1/2):ℝ) with h1 | h1
    · apply Rect.nonneg rectEdge_6_ok <;> norm_num [rectEdge_6] <;> linarith
    · rcases le_total u ((3577/4000):ℝ) with h2 | h2
      · rcases le_total v ((3/4):ℝ) with h3 | h3
        · apply Rect.nonneg rectEdge_7_ok <;> norm_num [rectEdge_7] <;> linarith
        · apply Rect.nonneg rectEdge_8_ok <;> norm_num [rectEdge_8] <;> linarith
      · apply Rect.nonneg rectEdge_9_ok <;> norm_num [rectEdge_9] <;> linarith

end D4.Cell.Flag.Poly
