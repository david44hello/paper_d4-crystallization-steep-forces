-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Moments
public import D4Crystallization.Proofs.Lattice

/-! # Admission of the Gaussian and Riesz families -/

public section
noncomputable section
namespace D4Crystallization
open D4Steep Filter Real

theorem lemma_1_1_gaussian_riesz_proof (η K δ0 : ℝ) (hη : 0 < η ∧ η < 1 / 10) (hK : 2 ≤ K)
    (hδ : 0 < δ0 ∧ δ0 < 1 / 10) :
    ∃ a0 s0 : ℝ,
      (∀ a : ℝ, a0 ≤ a → SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ 2)) ∧
        ∀ s : ℝ, s0 ≤ s → SteepClass η (1 / (4 * K)) K δ0 fun r => r ^ (-s) := by
  obtain ⟨hqg,hqr⟩ := lemma_4_3_quad_steep_proof K hK
  have hg := eventually_steep (η := η) (K := K) sec1_1_H_norms_proof.1 hδ
    (fun a r => exp (-a*r^2))
    ((eventually_ge_atTop (1:ℝ)).mono (fun _ ha => gaussian_kernel ha))
    ((eventually_ge_atTop (K+1)).mono (fun a ha => (hqg a ha).2))
    (by simp_rw [force_gauss]; exact gaussian_prune_limit hη.1)
  have hr := eventually_steep (η := η) (K := K) sec1_1_H_norms_proof.1 hδ
    (fun s r => r ^ (-s))
    ((eventually_gt_atTop (0:ℝ)).mono (fun _ hs => riesz_kernel hs))
    ((eventually_ge_atTop (12*K)).mono (fun s hs => (hqr s hs).2))
    (by simp_rw [force_riesz]; exact riesz_prune_limit hη.1)
  obtain ⟨a0, ha⟩ := eventually_atTop.1 hg
  obtain ⟨s0, hs⟩ := eventually_atTop.1 hr
  exact ⟨a0, s0, ha, hs⟩

end D4Crystallization

