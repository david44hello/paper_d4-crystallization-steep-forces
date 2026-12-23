-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.ZetaScale
public import D4Crystallization.Proofs.CubeScale

/-! # The lattice constant and the signed upper bound on the cube -/

public section
noncomputable section
namespace D4Crystallization
open Real Finset
open scoped Classical

theorem eq_6_12_zeta_scale_proof (s : ℝ) (hs : 4 < s) :
    Summable (fun v : {v : E4 // v ∈ D4 ∧ v ≠ 0} => ‖(v : E4)‖ ^ (-s)) ∧
      Estar (fun r => r ^ (-s)) = 2 ^ (-s / 2) * zetaD4 s ∧
        (8 : ℝ) ^ (s / 4) * Estar (fun r => r ^ (-s)) = 2 ^ (s / 4) * zetaD4 s := by
  exact zeta_scale_of_image eq_1_2_Q0_orthogonal_image_proof s hs

theorem theorem_1_4_1_upper_proof (s : ℝ) (hs : 4 < s) (N : ℕ) (hN : 2 ≤ N) :
    minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ≤
      -(2 : ℝ) ^ (-(s + 3) / 4) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  exact cube_upper_of_scale sec1_1_H_lattice_covolume_proof.2.1 s
    (eq_6_12_zeta_scale_proof s hs).2.2 hs N hN

end D4Crystallization

