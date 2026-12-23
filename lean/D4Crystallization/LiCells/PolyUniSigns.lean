-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyUniData
public import D4Crystallization.LiCells.PolyUniSound
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The univariate signs used by the edge and contact comparisons, each on
an explicit interval.
Paper: the sign checks of `cells:checks`.
-/

namespace D4.Cell.Flag.Poly
open Uni Form
set_option maxHeartbeats 1500000

theorem nonnegW (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ (207107/500000)) :
    0 ≤ val u 0 0 testW := by
  by_cases t0 : u ≤ (207107/1000000)
  · apply Piece.nonneg pieceW_0_ok <;> norm_num [pieceW_0] <;> linarith
  apply Piece.nonneg pieceW_1_ok <;> norm_num [pieceW_1] <;> linarith

theorem nonnegWpos (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    0 ≤ val u 0 0 testWpos := by
  apply Piece.nonneg pieceWpos_0_ok <;> norm_num [pieceWpos_0] <;> linarith

theorem nonnegB5pos (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    0 ≤ val u 0 0 testB5pos := by
  apply Piece.nonneg pieceB5pos_0_ok <;> norm_num [pieceB5pos_0] <;> linarith

theorem nonnegB5 (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    0 ≤ val u 0 0 testB5 := by
  by_cases t0 : u ≤ (1/16)
  · apply Piece.nonneg pieceB5_0_ok <;> norm_num [pieceB5_0] <;> linarith
  by_cases t1 : u ≤ (1/8)
  · apply Piece.nonneg pieceB5_1_ok <;> norm_num [pieceB5_1] <;> linarith
  by_cases t2 : u ≤ (1/4)
  · apply Piece.nonneg pieceB5_2_ok <;> norm_num [pieceB5_2] <;> linarith
  by_cases t3 : u ≤ (1/2)
  · apply Piece.nonneg pieceB5_3_ok <;> norm_num [pieceB5_3] <;> linarith
  by_cases t4 : u ≤ (3/4)
  · apply Piece.nonneg pieceB5_4_ok <;> norm_num [pieceB5_4] <;> linarith
  apply Piece.nonneg pieceB5_5_ok <;> norm_num [pieceB5_5] <;> linarith

theorem nonnegB8pos (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    0 ≤ val u 0 0 testB8pos := by
  apply Piece.nonneg pieceB8pos_0_ok <;> norm_num [pieceB8pos_0] <;> linarith

theorem nonnegB8 (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    0 ≤ val u 0 0 testB8 := by
  by_cases t0 : u ≤ (1/32)
  · apply Piece.nonneg pieceB8_0_ok <;> norm_num [pieceB8_0] <;> linarith
  by_cases t1 : u ≤ (1/16)
  · apply Piece.nonneg pieceB8_1_ok <;> norm_num [pieceB8_1] <;> linarith
  by_cases t2 : u ≤ (1/8)
  · apply Piece.nonneg pieceB8_2_ok <;> norm_num [pieceB8_2] <;> linarith
  by_cases t3 : u ≤ (1/4)
  · apply Piece.nonneg pieceB8_3_ok <;> norm_num [pieceB8_3] <;> linarith
  by_cases t4 : u ≤ (1/2)
  · apply Piece.nonneg pieceB8_4_ok <;> norm_num [pieceB8_4] <;> linarith
  by_cases t5 : u ≤ (3/4)
  · apply Piece.nonneg pieceB8_5_ok <;> norm_num [pieceB8_5] <;> linarith
  apply Piece.nonneg pieceB8_6_ok <;> norm_num [pieceB8_6] <;> linarith

theorem nonnegB8hi (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    0 ≤ val u 0 0 testB8hi := by
  by_cases t0 : u ≤ (1/8)
  · apply Piece.nonneg pieceB8hi_0_ok <;> norm_num [pieceB8hi_0] <;> linarith
  by_cases t1 : u ≤ (1/4)
  · apply Piece.nonneg pieceB8hi_1_ok <;> norm_num [pieceB8hi_1] <;> linarith
  by_cases t2 : u ≤ (1/2)
  · apply Piece.nonneg pieceB8hi_2_ok <;> norm_num [pieceB8hi_2] <;> linarith
  by_cases t3 : u ≤ (3/4)
  · apply Piece.nonneg pieceB8hi_3_ok <;> norm_num [pieceB8hi_3] <;> linarith
  apply Piece.nonneg pieceB8hi_4_ok <;> norm_num [pieceB8hi_4] <;> linarith

theorem nonnegH0 (u : ℝ) (lo : (577/1000) ≤ u) (hi : u ≤ 1) :
    0 ≤ val u 0 0 testH0 := by
  by_cases t0 : u ≤ (2731/4000)
  · apply Piece.nonneg pieceH0_0_ok <;> norm_num [pieceH0_0] <;> linarith
  by_cases t1 : u ≤ (1577/2000)
  · apply Piece.nonneg pieceH0_1_ok <;> norm_num [pieceH0_1] <;> linarith
  apply Piece.nonneg pieceH0_2_ok <;> norm_num [pieceH0_2] <;> linarith

theorem nonnegH1 (u : ℝ) (lo : (577/1000) ≤ u) (hi : u ≤ 1) :
    0 ≤ val u 0 0 testH1 := by
  by_cases t0 : u ≤ (5039/8000)
  · apply Piece.nonneg pieceH1_0_ok <;> norm_num [pieceH1_0] <;> linarith
  by_cases t1 : u ≤ (2731/4000)
  · apply Piece.nonneg pieceH1_1_ok <;> norm_num [pieceH1_1] <;> linarith
  by_cases t2 : u ≤ (1577/2000)
  · apply Piece.nonneg pieceH1_2_ok <;> norm_num [pieceH1_2] <;> linarith
  apply Piece.nonneg pieceH1_3_ok <;> norm_num [pieceH1_3] <;> linarith

end D4.Cell.Flag.Poly
