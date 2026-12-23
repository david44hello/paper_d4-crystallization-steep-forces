-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.PressureSplit
public import D4Crystallization.Proofs.Shells

/-! # Pressure ratio and cancellation of the dilation term -/

public section
noncomputable section
namespace D4Crystallization

theorem sec5_2_P_div_D_sharp_proof (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hV : SteepClass η u0 K δ0 V) :
    (3 / 2) * Dforce V ≤ Ppress V ∧ Ppress V ≤ (3 / 2 + Xi V / 32) * Dforce V := by
  exact sharp_pressure_of_count eq_1_3_root_shell_proof.2 hV

theorem sec1_1_P_div_D_proof (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hδ : 0 < δ0 ∧ δ0 < 1 / 10)
    (hV : SteepClass η u0 K δ0 V) :
    0 < Dforce V ∧ Dforce V ≤ Ppress V ∧ Ppress V ≤ 2 * Dforce V := by
  have hD : 0 < Dforce V := neg_pos.mpr (hV.deriv_neg _ (by norm_num))
  obtain ⟨hl,hu⟩ := sec5_2_P_div_D_sharp_proof η u0 K δ0 V hV
  exact ⟨hD, by linarith, hu.trans (mul_le_mul_of_nonneg_right
    (by linarith [hV.tail, hδ.2]) hD.le)⟩

theorem eq_5_9_linear_cancel_proof (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hV : SteepClass η u0 K δ0 V) :
    -Dforce V + (1 / 48) * ∑' v : Hfar, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ + (2 / 3) * Ppress V =
        (1 / 48) * ∑' v : Hnz, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ + (2 / 3) * Ppress V ∧
      (1 / 48) * ∑' v : Hnz, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ + (2 / 3) * Ppress V = 0 := by
  have he := split_virial eq_1_3_root_shell_proof.2 hV
  constructor
  · linarith only [he]
  · unfold Ppress
    ring

end D4Crystallization

