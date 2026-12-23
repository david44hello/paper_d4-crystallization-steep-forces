-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FourZonal

@[expose] public section

/-! Exact power expansions of U for the finite signs. -/
noncomputable section
namespace D4
namespace Short

theorem U2 (x : ℝ) : U 2 x = (4:ℝ)*x^2 + (-1:ℝ)*x^0 := by
  rw [U_step 0, U_one, U_zero]
  ring

theorem U3 (x : ℝ) : U 3 x = (8:ℝ)*x^3 + (-4:ℝ)*x^1 := by
  rw [U_step 1, U2, U_one]
  ring

theorem U4 (x : ℝ) : U 4 x = (16:ℝ)*x^4 + (-12:ℝ)*x^2 + (1:ℝ)*x^0 := by
  rw [U_step 2, U3, U2]
  ring

theorem U5 (x : ℝ) : U 5 x = (32:ℝ)*x^5 + (-32:ℝ)*x^3 + (6:ℝ)*x^1 := by
  rw [U_step 3, U4, U3]
  ring

theorem U6 (x : ℝ) : U 6 x = (64:ℝ)*x^6 + (-80:ℝ)*x^4 + (24:ℝ)*x^2 + (-1:ℝ)*x^0 := by
  rw [U_step 4, U5, U4]
  ring

theorem U7 (x : ℝ) : U 7 x = (128:ℝ)*x^7 + (-192:ℝ)*x^5 + (80:ℝ)*x^3 + (-8:ℝ)*x^1 := by
  rw [U_step 5, U6, U5]
  ring

theorem U8 (x : ℝ) : U 8 x = (256:ℝ)*x^8 + (-448:ℝ)*x^6 + (240:ℝ)*x^4 + (-40:ℝ)*x^2 + (1:ℝ)*x^0 := by
  rw [U_step 6, U7, U6]
  ring

theorem U9 (x : ℝ) : U 9 x = (512:ℝ)*x^9 + (-1024:ℝ)*x^7 + (672:ℝ)*x^5 + (-160:ℝ)*x^3 + (10:ℝ)*x^1 := by
  rw [U_step 7, U8, U7]
  ring

theorem U10 (x : ℝ) : U 10 x = (1024:ℝ)*x^10 + (-2304:ℝ)*x^8 + (1792:ℝ)*x^6 + (-560:ℝ)*x^4 + (60:ℝ)*x^2 + (-1:ℝ)*x^0 := by
  rw [U_step 8, U9, U8]
  ring

theorem U11 (x : ℝ) : U 11 x = (2048:ℝ)*x^11 + (-5120:ℝ)*x^9 + (4608:ℝ)*x^7 + (-1792:ℝ)*x^5 + (280:ℝ)*x^3 + (-12:ℝ)*x^1 := by
  rw [U_step 9, U10, U9]
  ring

theorem U12 (x : ℝ) : U 12 x = (4096:ℝ)*x^12 + (-11264:ℝ)*x^10 + (11520:ℝ)*x^8 + (-5376:ℝ)*x^6 + (1120:ℝ)*x^4 + (-84:ℝ)*x^2 + (1:ℝ)*x^0 := by
  rw [U_step 10, U11, U10]
  ring

theorem U13 (x : ℝ) : U 13 x = (8192:ℝ)*x^13 + (-24576:ℝ)*x^11 + (28160:ℝ)*x^9 + (-15360:ℝ)*x^7 + (4032:ℝ)*x^5 + (-448:ℝ)*x^3 + (14:ℝ)*x^1 := by
  rw [U_step 11, U12, U11]
  ring

theorem U14 (x : ℝ) : U 14 x = (16384:ℝ)*x^14 + (-53248:ℝ)*x^12 + (67584:ℝ)*x^10 + (-42240:ℝ)*x^8 + (13440:ℝ)*x^6 + (-2016:ℝ)*x^4 + (112:ℝ)*x^2 + (-1:ℝ)*x^0 := by
  rw [U_step 12, U13, U12]
  ring

theorem U15 (x : ℝ) : U 15 x = (32768:ℝ)*x^15 + (-114688:ℝ)*x^13 + (159744:ℝ)*x^11 + (-112640:ℝ)*x^9 + (42240:ℝ)*x^7 + (-8064:ℝ)*x^5 + (672:ℝ)*x^3 + (-16:ℝ)*x^1 := by
  rw [U_step 13, U14, U13]
  ring

theorem U16 (x : ℝ) : U 16 x = (65536:ℝ)*x^16 + (-245760:ℝ)*x^14 + (372736:ℝ)*x^12 + (-292864:ℝ)*x^10 + (126720:ℝ)*x^8 + (-29568:ℝ)*x^6 + (3360:ℝ)*x^4 + (-144:ℝ)*x^2 + (1:ℝ)*x^0 := by
  rw [U_step 14, U15, U14]
  ring

end Short
end D4
