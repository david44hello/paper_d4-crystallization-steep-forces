-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.RectLower
public import D4Crystallization.Core.RectUpper
public import D4Crystallization.Proofs.Riesz
public import D4Crystallization.Proofs.RieszLower

/-!
# Rectifiable sets, step 10: the limit in Theorem 1.4 (2)
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Classical Topology

/-- The scale `l` with `l⁴ = q`. -/
private theorem scale_facts (s : ℝ) {q : ℝ} (hq : 0 < q) :
    0 < q ^ (1 / 4 : ℝ) ∧ (q ^ (1 / 4 : ℝ)) ^ 4 = q ∧ (q ^ (1 / 4 : ℝ)) ^ (-s) = (q⁻¹) ^ (s / 4) := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  · rw [← Real.rpow_mul hq.le, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
    congr 1
    ring

private theorem power_split (s : ℝ) {N d : ℝ} (hN : 0 < N) (hd : 0 < d) (e : ℝ) :
    N * (8 * N / d) ^ (s / 4) * e = 8 ^ (s / 4) * e / d ^ (s / 4) * N ^ (1 + s / 4) := by
  rw [Real.div_rpow (by positivity) hd.le, Real.mul_rpow (by norm_num) hN.le, Real.rpow_add hN, Real.rpow_one]
  ring

private theorem natCast_rpow_eq {N : ℕ} (hN : 0 < N) (p : ℝ) :
    ((N : ℝ≥0∞)) ^ p = ENNReal.ofReal ((N : ℝ) ^ p) := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← ENNReal.ofReal_rpow_of_pos h, ENNReal.ofReal_natCast]

private theorem le_quotient {N : ℕ} (hN : 0 < N) (p : ℝ) {a : ℝ} (ha : 0 ≤ a) {M : ℝ≥0∞}
    (h : ENNReal.ofReal (a * (N : ℝ) ^ p) ≤ M) : ENNReal.ofReal a ≤ M / (N : ℝ≥0∞) ^ p := by
  have hpos : (0 : ℝ) < (N : ℝ) ^ p := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                          positivity
  rw [natCast_rpow_eq hN, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul ha]
  exact h

private theorem quotient_le {N : ℕ} (hN : 0 < N) (p : ℝ) {a : ℝ} (ha : 0 ≤ a) {M : ℝ≥0∞}
    (h : M ≤ ENNReal.ofReal (a * (N : ℝ) ^ p)) : M / (N : ℝ≥0∞) ^ p ≤ ENNReal.ofReal a := by
  have hpos : (0 : ℝ) < (N : ℝ) ^ p := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                          positivity
  rw [natCast_rpow_eq hN, ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul ha]
  exact h

/-- The lower bound for every `σ > 0` and large `N`. -/
private theorem eventually_lower {n : ℕ} (s : ℝ) (hs : 4 < s) (hP : WeakPressure fun r => r ^ (-s)) (A : Set (En n))
    (hA : IsCompactRectifiable A) (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w) (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ N : ℕ in atTop, ENNReal.ofReal ((1 + σ)⁻¹ * (8 ^ (s / 4) * Estar fun r => r ^ (-s)) /
      ((weightedHausdorff s w A).toReal + σ) ^ (s / 4)) ≤ minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4) := by
  obtain ⟨l0, hl0, hstep⟩ := lower_step s hs hP A hA w hw σ hσ
  have he := estar_rpow_pos hs
  set e : ℝ := Estar fun r => r ^ (-s)
  set d : ℝ := (weightedHausdorff s w A).toReal + σ
  have hd : 0 < d := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hσ
  have hlim : Tendsto (fun N : ℕ => d / (8 * (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds (pow_pos hl0 4))] with N hN hsmall
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 < d / (8 * (N : ℝ)) := by positivity
  obtain ⟨hl, hl4, hls⟩ := scale_facts s hq
  set l : ℝ := (d / (8 * (N : ℝ))) ^ (1 / 4 : ℝ)
  have hll : l < l0 := lt_of_pow_lt_pow_left₀ 4 hl0.le (by rw [hl4]; exact hsmall)
  refine le_quotient hN _ (by positivity) ?_
  rw [minWeightedRiesz_eq]
  refine le_iInf₂ fun X hX => ?_
  refine le_trans (le_of_eq ?_) (hstep l hl hll X hX.1)
  congr 1
  have hbr : (1 + s / 4) * (X.card : ℝ) - s / 32 * d / l ^ 4 = N := by
    rw [hX.2, hl4]
    field_simp
    ring
  rw [hbr, hls, inv_div]
  have := power_split s hN' hd e
  linear_combination (-(1 + σ)⁻¹) * this

/-- The upper bound for every small `σ > 0` and large `N`. -/
private theorem eventually_upper {n : ℕ} (s : ℝ) (hs : 4 < s) (A : Set (En n))
    (hA : IsCompactRectifiable A) (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w) (σ : ℝ) (hσ : 0 < σ)
    (hσW : σ < (weightedHausdorff s w A).toReal) :
    ∀ᶠ N : ℕ in atTop, minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4) ≤
      ENNReal.ofReal ((1 + σ) * (8 ^ (s / 4) * Estar fun r => r ^ (-s)) /
        ((weightedHausdorff s w A).toReal - σ) ^ (s / 4)) := by
  have he := estar_rpow_pos hs
  filter_upwards [eventually_gt_atTop 0, upper_step s hs A hA w hw σ hσ hσW] with N hN hX
  obtain ⟨X, hXA, hcard, hE⟩ := hX
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 0 < (weightedHausdorff s w A).toReal - σ := by linarith
  refine quotient_le hN _ (by positivity) ?_
  have hmin := minWeightedRiesz_le s w A X hXA
  rw [hcard] at hmin
  refine (hmin.trans hE).trans (le_of_eq ?_)
  congr 1
  rw [power_split s hN' hd]
  ring

/-- The limit for one weight. -/
theorem weighted_riesz_limit {n : ℕ} (s : ℝ) (hs : 4 < s) (hP : WeakPressure fun r => r ^ (-s)) (A : Set (En n))
    (hA : IsCompactRectifiable A) (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w) :
    Tendsto (fun N : ℕ => minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
      (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) / weightedHausdorff s w A ^ (s / 4))) := by
  rw [← (eq_6_12_zeta_scale_proof s hs).2.2]
  have hlow := eventually_lower s hs hP A hA w hw
  have hupp := eventually_upper s hs A hA w hw
  have hfin := weightedHausdorff_lt_top s hs A hA w hw
  have hC : 0 < 8 ^ (s / 4) * Estar fun r => r ^ (-s) := mul_pos (by positivity) (estar_rpow_pos hs)
  set C : ℝ := 8 ^ (s / 4) * Estar fun r => r ^ (-s)
  have hs4 : 0 < s / 4 := by linarith
  rcases eq_or_ne (weightedHausdorff s w A) 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos hs4, ENNReal.div_zero (by simpa using hC)]
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro x
    have hlim : Tendsto (fun σ : ℝ => σ ^ (s / 4)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (s / 4) (Or.inr hs4.le)).tendsto
      rw [Real.zero_rpow hs4.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hx : 0 < C / (2 * ((x : ℝ) + 1)) := by positivity
    obtain ⟨σ, ⟨hσx, hσ1⟩, hσ⟩ := (((hlim.eventually (gt_mem_nhds hx)).and
      (nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one (α := ℝ))))).and self_mem_nhdsWithin).exists
    have hσ0 : (0 : ℝ) < σ := hσ
    filter_upwards [hlow σ hσ0] with N hN
    refine lt_of_lt_of_le ?_ hN
    rw [h0, ENNReal.toReal_zero, zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hσp : 0 < σ ^ (s / 4) := by positivity
    rw [lt_div_iff₀ hσp]
    have hσ1' : σ < 1 := hσ1
    have h2 : 1 / 2 ≤ (1 + σ)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    calc (x : ℝ) * σ ^ (s / 4) ≤ ((x : ℝ) + 1) * σ ^ (s / 4) := by gcongr; linarith
      _ < ((x : ℝ) + 1) * (C / (2 * ((x : ℝ) + 1))) := by gcongr
      _ = 1 / 2 * C := by field_simp
      _ ≤ (1 + σ)⁻¹ * C := by gcongr
  · have hW : 0 < (weightedHausdorff s w A).toReal := ENNReal.toReal_pos h0 hfin.ne
    have hval : weightedHausdorff s w A = ENNReal.ofReal (weightedHausdorff s w A).toReal :=
      (ENNReal.ofReal_toReal hfin.ne).symm
    set W : ℝ := (weightedHausdorff s w A).toReal
    rw [hval, ENNReal.ofReal_rpow_of_pos hW, ← ENNReal.ofReal_div_of_pos (by positivity)]
    have hWne : W ^ (s / 4) ≠ 0 := by positivity
    have hG : Tendsto (fun σ : ℝ => (1 + σ)⁻¹ * C / (W + σ) ^ (s / 4)) (𝓝[>] 0) (𝓝 (C / W ^ (s / 4))) := by
      have h : ContinuousAt (fun σ : ℝ => (1 + σ)⁻¹ * C / (W + σ) ^ (s / 4)) 0 := by
        refine ContinuousAt.div (ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by norm_num)) continuousAt_const)
          (ContinuousAt.rpow_const (by fun_prop) (Or.inr hs4.le)) (by simpa using hWne)
      have h' := h.tendsto
      simp only [add_zero, inv_one, one_mul] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have hK : Tendsto (fun σ : ℝ => (1 + σ) * C / (W - σ) ^ (s / 4)) (𝓝[>] 0) (𝓝 (C / W ^ (s / 4))) := by
      have h : ContinuousAt (fun σ : ℝ => (1 + σ) * C / (W - σ) ^ (s / 4)) 0 := by
        refine ContinuousAt.div (by fun_prop)
          (ContinuousAt.rpow_const (by fun_prop) (Or.inr hs4.le)) (by simpa using hWne)
      have h' := h.tendsto
      simp only [add_zero, sub_zero, one_mul] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨σ, hσa, hσ⟩ := (((ENNReal.tendsto_ofReal hG).eventually (lt_mem_nhds ha)).and
        self_mem_nhdsWithin).exists
      filter_upwards [hlow σ hσ] with N hN using lt_of_lt_of_le hσa hN
    · obtain ⟨σ, ⟨hσa, hσW⟩, hσ⟩ := ((((ENNReal.tendsto_ofReal hK).eventually (gt_mem_nhds ha)).and
        (nhdsWithin_le_nhds (gt_mem_nhds hW))).and self_mem_nhdsWithin).exists
      filter_upwards [hupp σ hσ hσW] with N hN using lt_of_le_of_lt hN hσa

/-- **Theorem 1.4 (2)**, for every `s > 4` for which `r^{-s}` satisfies the pressure inequality without its coercive term. -/
theorem rectifiable_of_weakPressure {n : ℕ} (s : ℝ) (hs : 4 < s) (hP : WeakPressure fun r => r ^ (-s)) (A : Set (En n))
    (hA : IsCompactRectifiable A) :
    Tendsto (fun N : ℕ => minWeightedRiesz s (fun _ _ => 1) A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
        (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) / Measure.euclideanHausdorffMeasure 4 A ^ (s / 4))) ∧
      ∀ w : En n → En n → ℝ≥0∞, IsCPDWeight A w →
        Tendsto (fun N : ℕ => minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
          (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) / weightedHausdorff s w A ^ (s / 4))) := by
  have hone : IsCPDWeight A (fun _ _ : En n => (1 : ℝ≥0∞)) := by
    refine ⟨fun _ _ _ _ => rfl, Eventually.of_forall fun _ => continuousWithinAt_const,
      ⟨Set.univ, isOpen_univ, fun _ _ => Set.mem_univ _, 1, one_pos, fun _ _ => le_rfl⟩, ?_⟩
    exact fun _ _ _ _ => ⟨1, ENNReal.one_lt_top, fun _ _ => le_rfl⟩
  refine ⟨?_, fun w hw => weighted_riesz_limit s hs hP A hA w hw⟩
  have h := weighted_riesz_limit s hs hP A hA _ hone
  simpa [weightedHausdorff] using h

end D4Crystallization
