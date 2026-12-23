-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.RieszLower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The limiting cube constant under the weak pressure bound -/

public section
noncomputable section
namespace D4Crystallization
open Real Filter Topology

theorem theorem_1_4_1_limit_of_weakPressure_proof (s : ℝ) (hs : 4 < s)
    (hP : WeakPressure fun r => r ^ (-s)) :
    Tendsto (fun N : ℕ => minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4)) atTop
      (nhds (2 ^ (s / 4) * zetaD4 s)) := by
  obtain ⟨C, _, hC⟩ := theorem_1_4_1_lower_of_weakPressure_proof s hs hP
  let value := (2:ℝ)^(s/4) * zetaD4 s
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hbound (c : ℝ) : Tendsto (fun N : ℕ => -c * (N:ℝ)^(-(1/4:ℝ)) + value)
      atTop (𝓝 value) := by
    simpa using (hlim.const_mul (-c)).add_const value
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hbound C)
    (hbound ((2:ℝ)^(-(s+3)/4))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact le_sub_iff_add_le.mp (hC N hN)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact sub_le_iff_le_add.mp (theorem_1_4_1_upper_proof s hs N hN)

end D4Crystallization

