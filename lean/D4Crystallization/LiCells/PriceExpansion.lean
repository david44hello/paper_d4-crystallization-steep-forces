-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountFloor

@[expose] public section

/-! Exact expansions used by both signed price proofs. -/
noncomputable section
namespace D4
namespace Short

theorem U17 (z : ℝ) : U 17 z = (131072:ℝ)*z^17 + (-524288:ℝ)*z^15 + (860160:ℝ)*z^13 + (-745472:ℝ)*z^11 + (366080:ℝ)*z^9 + (-101376:ℝ)*z^7 + (14784:ℝ)*z^5 + (-960:ℝ)*z^3 + (18:ℝ)*z^1 := by
  rw [U_step 15, U16, U15]
  ring

theorem U18 (z : ℝ) : U 18 z = (262144:ℝ)*z^18 + (-1114112:ℝ)*z^16 + (1966080:ℝ)*z^14 + (-1863680:ℝ)*z^12 + (1025024:ℝ)*z^10 + (-329472:ℝ)*z^8 + (59136:ℝ)*z^6 + (-5280:ℝ)*z^4 + (180:ℝ)*z^2 + (-1:ℝ)*z^0 := by
  rw [U_step 16, U17, U16]
  ring

theorem U19 (z : ℝ) : U 19 z = (524288:ℝ)*z^19 + (-2359296:ℝ)*z^17 + (4456448:ℝ)*z^15 + (-4587520:ℝ)*z^13 + (2795520:ℝ)*z^11 + (-1025024:ℝ)*z^9 + (219648:ℝ)*z^7 + (-25344:ℝ)*z^5 + (1320:ℝ)*z^3 + (-20:ℝ)*z^1 := by
  rw [U_step 17, U18, U17]
  ring

theorem U20 (z : ℝ) : U 20 z = (1048576:ℝ)*z^20 + (-4980736:ℝ)*z^18 + (10027008:ℝ)*z^16 + (-11141120:ℝ)*z^14 + (7454720:ℝ)*z^12 + (-3075072:ℝ)*z^10 + (768768:ℝ)*z^8 + (-109824:ℝ)*z^6 + (7920:ℝ)*z^4 + (-220:ℝ)*z^2 + (1:ℝ)*z^0 := by
  rw [U_step 18, U19, U18]
  ring

theorem U21 (z : ℝ) : U 21 z = (2097152:ℝ)*z^21 + (-10485760:ℝ)*z^19 + (22413312:ℝ)*z^17 + (-26738688:ℝ)*z^15 + (19496960:ℝ)*z^13 + (-8945664:ℝ)*z^11 + (2562560:ℝ)*z^9 + (-439296:ℝ)*z^7 + (41184:ℝ)*z^5 + (-1760:ℝ)*z^3 + (22:ℝ)*z^1 := by
  rw [U_step 19, U20, U19]
  ring

theorem T2 (z : ℝ) : T 2 z = (2:ℝ)*z^2 + (-1:ℝ)*z^0 := by
  rw [T_step 0, T_one, T_zero]
  ring

theorem T3 (z : ℝ) : T 3 z = (4:ℝ)*z^3 + (-3:ℝ)*z^1 := by
  rw [T_step 1, T2, T_one]
  ring

theorem T4 (z : ℝ) : T 4 z = (8:ℝ)*z^4 + (-8:ℝ)*z^2 + (1:ℝ)*z^0 := by
  rw [T_step 2, T3, T2]
  ring

theorem T5 (z : ℝ) : T 5 z = (16:ℝ)*z^5 + (-20:ℝ)*z^3 + (5:ℝ)*z^1 := by
  rw [T_step 3, T4, T3]
  ring

theorem T6 (z : ℝ) : T 6 z = (32:ℝ)*z^6 + (-48:ℝ)*z^4 + (18:ℝ)*z^2 + (-1:ℝ)*z^0 := by
  rw [T_step 4, T5, T4]
  ring

theorem T7 (z : ℝ) : T 7 z = (64:ℝ)*z^7 + (-112:ℝ)*z^5 + (56:ℝ)*z^3 + (-7:ℝ)*z^1 := by
  rw [T_step 5, T6, T5]
  ring

theorem T8 (z : ℝ) : T 8 z = (128:ℝ)*z^8 + (-256:ℝ)*z^6 + (160:ℝ)*z^4 + (-32:ℝ)*z^2 + (1:ℝ)*z^0 := by
  rw [T_step 6, T7, T6]
  ring

theorem T9 (z : ℝ) : T 9 z = (256:ℝ)*z^9 + (-576:ℝ)*z^7 + (432:ℝ)*z^5 + (-120:ℝ)*z^3 + (9:ℝ)*z^1 := by
  rw [T_step 7, T8, T7]
  ring

theorem T10 (z : ℝ) : T 10 z = (512:ℝ)*z^10 + (-1280:ℝ)*z^8 + (1120:ℝ)*z^6 + (-400:ℝ)*z^4 + (50:ℝ)*z^2 + (-1:ℝ)*z^0 := by
  rw [T_step 8, T9, T8]
  ring

theorem T11 (z : ℝ) : T 11 z = (1024:ℝ)*z^11 + (-2816:ℝ)*z^9 + (2816:ℝ)*z^7 + (-1232:ℝ)*z^5 + (220:ℝ)*z^3 + (-11:ℝ)*z^1 := by
  rw [T_step 9, T10, T9]
  ring

theorem T12 (z : ℝ) : T 12 z = (2048:ℝ)*z^12 + (-6144:ℝ)*z^10 + (6912:ℝ)*z^8 + (-3584:ℝ)*z^6 + (840:ℝ)*z^4 + (-72:ℝ)*z^2 + (1:ℝ)*z^0 := by
  rw [T_step 10, T11, T10]
  ring

theorem T13 (z : ℝ) : T 13 z = (4096:ℝ)*z^13 + (-13312:ℝ)*z^11 + (16640:ℝ)*z^9 + (-9984:ℝ)*z^7 + (2912:ℝ)*z^5 + (-364:ℝ)*z^3 + (13:ℝ)*z^1 := by
  rw [T_step 11, T12, T11]
  ring

theorem T14 (z : ℝ) : T 14 z = (8192:ℝ)*z^14 + (-28672:ℝ)*z^12 + (39424:ℝ)*z^10 + (-26880:ℝ)*z^8 + (9408:ℝ)*z^6 + (-1568:ℝ)*z^4 + (98:ℝ)*z^2 + (-1:ℝ)*z^0 := by
  rw [T_step 12, T13, T12]
  ring

theorem T15 (z : ℝ) : T 15 z = (16384:ℝ)*z^15 + (-61440:ℝ)*z^13 + (92160:ℝ)*z^11 + (-70400:ℝ)*z^9 + (28800:ℝ)*z^7 + (-6048:ℝ)*z^5 + (560:ℝ)*z^3 + (-15:ℝ)*z^1 := by
  rw [T_step 13, T14, T13]
  ring

theorem T16 (z : ℝ) : T 16 z = (32768:ℝ)*z^16 + (-131072:ℝ)*z^14 + (212992:ℝ)*z^12 + (-180224:ℝ)*z^10 + (84480:ℝ)*z^8 + (-21504:ℝ)*z^6 + (2688:ℝ)*z^4 + (-128:ℝ)*z^2 + (1:ℝ)*z^0 := by
  rw [T_step 14, T15, T14]
  ring

end Short
end D4
