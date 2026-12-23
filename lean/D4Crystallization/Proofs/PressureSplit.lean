-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Proofs.Lattice
public import Mathlib.Tactic.GCongr

/-! # First-shell splitting of the virial and a two-sided pressure estimate -/

public section
noncomputable section
namespace D4Crystallization
open Real

private theorem shell_partition : Hnz = R ∪ Hfar ∧ Disjoint R Hfar := by
  constructor
  · ext v
    constructor
    · rintro ⟨hv,h0⟩
      obtain ⟨k,hk⟩ := sec1_1_H_norms_proof.2.1 v hv
      have hn := sec1_1_H_norms_proof.1 v hv h0
      by_cases h : 2 ≤ k
      · right
        exact ⟨hv, by linarith [show (2:ℝ) ≤ k by exact_mod_cast h]⟩
      · left
        exact ⟨hv, by nlinarith [show (k:ℝ) ≤ 1 by exact_mod_cast (show k ≤ 1 by omega)]⟩
    · rintro (⟨hv,h⟩|⟨hv,h⟩)
      · exact ⟨hv,by intro he; rw [he,norm_zero] at h; norm_num at h⟩
      · exact ⟨hv,by intro he; rw [he,norm_zero] at h; norm_num at h⟩
  · rw [Set.disjoint_left]
    rintro v ⟨_,hv⟩ ⟨_,hw⟩
    rw [hv] at hw
    norm_num at hw

private theorem far_force_bounds {η u0 K δ0 : ℝ} {V : ℝ → ℝ}
    (hV : SteepClass η u0 K δ0 V) :
    (Summable fun v : Hfar => ‖(v:E4)‖ * deriv V ‖(v:E4)‖) ∧
      (∑' v : Hfar, ‖(v:E4)‖ * deriv V ‖(v:E4)‖) ≤ 0 ∧
      -(∑' v : Hfar, ‖(v:E4)‖ * deriv V ‖(v:E4)‖) ≤ Xi V * Dforce V := by
  let f := fun v : Hfar => ‖(v:E4)‖ * deriv V ‖(v:E4)‖
  have hr (v : Hfar) : 1 ≤ ‖(v:E4)‖ := by nlinarith [v.property.2, norm_nonneg (v:E4)]
  have hn (v : Hfar) : f v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
    (hV.deriv_neg _ (by linarith [hr v])).le
  have hle (v : Hfar) :
      -f v ≤ ‖(v:E4)‖ ^ 12 * (V ‖(v:E4)‖ + |deriv V ‖(v:E4)‖|) := by
    have h := hr v
    have hp := hV.pos _ (show 0 < ‖(v:E4)‖ by linarith)
    unfold f
    rw [← mul_neg]
    apply mul_le_mul _ _ (neg_nonneg.mpr (hV.deriv_neg _ (by linarith)).le) (by positivity)
    · exact le_self_pow₀ h (by decide)
    · linarith [neg_le_abs (deriv V ‖(v:E4)‖)]
  have hs := Summable.of_nonneg_of_le (fun v => neg_nonneg.mpr (hn v)) hle hV.tail_summable
  refine ⟨by simpa [f] using hs.neg, tsum_nonpos hn, ?_⟩
  have hD : 0 < Dforce V := neg_pos.mpr (hV.deriv_neg _ (by norm_num))
  have hu := hs.tsum_le_tsum hle hV.tail_summable
  rw [tsum_neg] at hu
  rw [Xi, mul_comm _ (Dforce V), mul_inv_cancel_left₀ hD.ne']
  exact hu

theorem split_virial (hcard : R.ncard = 24) {η u0 K δ0 : ℝ} {V : ℝ → ℝ}
    (hV : SteepClass η u0 K δ0 V) :
    (∑' v : Hnz, ‖(v:E4)‖ * deriv V ‖(v:E4)‖) =
      -(48 * Dforce V) + ∑' v : Hfar, ‖(v:E4)‖ * deriv V ‖(v:E4)‖ := by
  let f := fun v : E4 => ‖v‖ * deriv V ‖v‖
  have hf : R.Finite := Set.finite_of_ncard_pos (by rw [hcard]; decide)
  let := hf.fintype
  have hroot : (∑' v : R, f v) = -(48 * Dforce V) := by
    have heq (v : R) : f v = 2 * deriv V 2 := by unfold f; rw [v.property.2]
    simp_rw [heq]
    change Nat.card R = 24 at hcard
    rw [tsum_const, hcard, nsmul_eq_mul, Dforce]
    norm_num
    ring
  have hd := Summable.tsum_union_disjoint (f := f) shell_partition.2
    (.of_finite) (far_force_bounds hV).1
  rw [hroot] at hd
  rw [shell_partition.1]
  exact hd

theorem sharp_pressure_of_count (hcard : R.ncard = 24)
    {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V) :
    (3 / 2) * Dforce V ≤ Ppress V ∧ Ppress V ≤ (3 / 2 + Xi V / 32) * Dforce V := by
  obtain ⟨_,hle,hge⟩ := far_force_bounds hV
  rw [Ppress,split_virial hcard hV]
  constructor <;> linarith only [hle,hge]

end D4Crystallization

