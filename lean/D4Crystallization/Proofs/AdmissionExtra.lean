-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Stretched
public import D4Crystallization.Proofs.Yukawa
public import D4Crystallization.Proofs.Lattice

/-! # Admission of the stretched-exponential and Yukawa families -/

public section
noncomputable section
namespace D4Crystallization
open Filter Real

private theorem threshold {η K δ0 : ℝ} (hK : 2 ≤ K) (hδ : 0 < δ0 ∧ δ0 < 1/10)
    (V : ℝ → ℝ → ℝ) (hker : ∀ᶠ a in atTop, ExponentialKernel (V a) a)
    (hp : Tendsto (fun a => V a (2/(1+η)) / Dforce (V a)) atTop atTop) :
    ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a → SteepClass η (1/(4*K)) K δ0 (V a) := by
  apply eventually_atTop.1
  apply eventually_steep sec1_1_H_norms_proof.1 hδ V _ _ hp
  · filter_upwards [hker, eventually_gt_atTop (0:ℝ)] with a ha ha'
    exact ha.bounds ha'
  · filter_upwards [hker, eventually_ge_atTop (8*K)] with a ha ha'
    exact ha.quad hK ha'

theorem lemma_1_1_stretched_yukawa_proof (η K δ0 : ℝ) (hη : 0 < η ∧ η < 1 / 10) (hK : 2 ≤ K)
    (hδ : 0 < δ0 ∧ δ0 < 1 / 10) :
    (∀ β : ℝ, 1 ≤ β → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
        SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ β)) ∧
      ∃ κ0 : ℝ, ∀ κ : ℝ, κ0 ≤ κ →
        SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-κ * r) / r := by
  constructor
  · intro β hb
    exact threshold hK hδ (fun a r => exp (-a * r^β))
      ((eventually_ge_atTop (2*β)).mono fun _ ha => stretched_bounds hb ha)
      (stretched_prune hη hb)
  · exact threshold hK hδ (fun a r => exp (-a*r)/r)
      ((eventually_ge_atTop (1:ℝ)).mono fun _ ha => yukawa_bounds ha)
      (yukawa_prune hη.1)

end D4Crystallization

