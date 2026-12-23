-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.RegularFlag
public import D4Crystallization.LiCells.PyramidFlags
public import D4Crystallization.LiCells.LowerSigns

@[expose] public section

/-! Four sites. The pyramid identity holds (`fanFour`), so `contact = 0`
and every legal four-site cell has nonnegative score (`signs_four`).
Paper: the proof for four and five sites, `signs:proof`.
-/
noncomputable section
namespace D4.Cell.Flag
open Real

theorem fanFour : FanFour := by
  intro S C Z hz
  have eq := pyramid_eq anglePair C (Z:=Z) (R:=√2) hz C.whole.small
  rwa [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at eq

theorem contact_eq_zero : contact = 0 := contact_eq_zero_of_fan fanFour

theorem physical_four (cmp : Comparison) {S : Finset E} (n : S.card = 4)
    (pack : Separated S) (h : legal S S) : 0 ≤ fullScore S :=
  physical_four_of_fan fanFour cmp contact_eq_zero.ge n pack h

theorem signs_four (cmp : Comparison) : signsOn 4 :=
  fun _ pack h n => physical_four cmp n pack h

end D4.Cell.Flag
