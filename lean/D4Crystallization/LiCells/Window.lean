-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Account

@[expose] public section
/-! The sharp constant of the ball-window estimates: the volume π²/2 of the
unit ball in dimension four, divided by 8, is π²/16.
Paper: the window bound `eq:window` of `sec:intro`, used in `sec:window`.
-/
noncomputable section
namespace D4
namespace Window

theorem sharp {v π : ℝ} (vol : v = π^2/2) :
    v/8 = π^2/16 := by rw [vol]; ring

end Window
end D4
