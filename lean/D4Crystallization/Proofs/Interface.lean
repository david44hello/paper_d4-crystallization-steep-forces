-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecificLimits.Normed

public section
noncomputable section
namespace D4Crystallization

open MeasureTheory Metric Filter Topology

/-! ## Proposition 3.3: packing count -/

/-- Open unit balls about distinct points at mutual distance `≥ 2` are disjoint. -/
private lemma unit_balls_pairwiseDisjoint (S : Finset E4)
    (hS : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → 2 ≤ ‖q - q'‖) :
    (S : Set E4).PairwiseDisjoint (fun q => ball q (1 : ℝ)) := by
  intro q hq q' hq' hne
  refine Set.disjoint_left.2 ?_
  intro x hx hx'
  rw [mem_ball] at hx hx'
  have h2 := hS q hq q' hq' hne
  have hlt : dist q q' < 2 := by
    calc dist q q' ≤ dist q x + dist x q' := dist_triangle _ _ _
      _ = dist x q + dist x q' := by rw [dist_comm q x]
      _ < 2 := by linarith
  rw [dist_eq_norm] at hlt
  linarith

/-- The unit balls about the points of `Y ∩ B̄_ρ(y)` lie in `B_{ρ+1}(y)`. -/
private lemma unit_balls_subset (S : Finset E4) (y : E4) (ρ : ℝ)
    (hS : ∀ q ∈ S, ‖q - y‖ ≤ ρ) :
    (⋃ q ∈ S, ball q (1 : ℝ)) ⊆ ball y (ρ + 1) := by
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨q, hq, hxq⟩ := hx
  rw [mem_ball] at hxq ⊢
  have hqy : dist q y ≤ ρ := by rw [dist_eq_norm]; exact hS q hq
  calc dist x y ≤ dist x q + dist q y := dist_triangle _ _ _
    _ < ρ + 1 := by linarith

theorem prop_3_3_packing_count_proof (Y : Finset E4)
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 ≤ ‖y - y'‖) (y : E4) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((Y.filter fun q => ‖q - y‖ ≤ ρ).card : ℝ) ≤ (ρ + 1) ^ 4 := by
  set S := Y.filter fun q => ‖q - y‖ ≤ ρ with hS
  set B : ENNReal := volume (ball (0 : E4) 1) with hB
  have hB0 : B ≠ 0 := (measure_ball_pos volume (0 : E4) one_pos).ne'
  have hBtop : B ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (S : Set E4).PairwiseDisjoint (fun q => ball q (1 : ℝ)) :=
    unit_balls_pairwiseDisjoint S fun q hq q' hq' hne =>
      hY q (Finset.mem_filter.1 hq).1 q' (Finset.mem_filter.1 hq').1 hne
  have hsub : (⋃ q ∈ S, ball q (1 : ℝ)) ⊆ ball y (ρ + 1) :=
    unit_balls_subset S y ρ fun q hq => (Finset.mem_filter.1 hq).2
  have hunion : volume (⋃ q ∈ S, ball q (1 : ℝ)) = (S.card : ENNReal) * B := by
    rw [measure_biUnion_finset hdisj (fun q _ => measurableSet_ball)]
    have hcenter : ∀ q ∈ S, volume (ball q (1 : ℝ)) = B := fun q _ =>
      Measure.addHaar_ball_center volume q 1
    rw [Finset.sum_congr rfl hcenter, Finset.sum_const, nsmul_eq_mul]
  have hbig : volume (ball y (ρ + 1)) = ENNReal.ofReal ((ρ + 1) ^ 4) * B := by
    rw [Measure.addHaar_ball volume y (by linarith : (0 : ℝ) ≤ ρ + 1),
      finrank_euclideanSpace_fin]
  have hle : (S.card : ENNReal) * B ≤ ENNReal.ofReal ((ρ + 1) ^ 4) * B := by
    rw [← hunion, ← hbig]
    exact measure_mono hsub
  have hle2 : (S.card : ENNReal) ≤ ENNReal.ofReal ((ρ + 1) ^ 4) :=
    (ENNReal.mul_le_mul_iff_left hB0 hBtop).1 hle
  rw [← ENNReal.ofReal_natCast] at hle2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle2

/-! ## Proposition 3.3: pigeonhole step (3.15) -/

/-- Exponential beats quartic: some `m ≥ 1` has `24((2m+1)L+1)⁴ < (1+ε)^m τ`. -/
private lemma exists_exp_beats_quartic (ε τ L : ℝ) (hε : 0 < ε) (hτ : 0 < τ) (hL : 0 < L) :
    ∃ m : ℕ, 1 ≤ m ∧ 24 * (((2 * m + 1 : ℕ) : ℝ) * L + 1) ^ 4 < (1 + ε) ^ m * τ := by
  have hr : (1 : ℝ) < 1 + ε := by linarith
  have hT := tendsto_pow_const_div_const_pow_of_one_lt 4 hr
  set c : ℝ := τ / (24 * (3 * L + 1) ^ 4) with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨m, hm1, hmc⟩ := ((eventually_ge_atTop 1).and ((tendsto_order.1 hT).2 c hc)).exists
  refine ⟨m, hm1, ?_⟩
  have hpow : 0 < (1 + ε) ^ m := by positivity
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h1 : (m : ℝ) ^ 4 < c * (1 + ε) ^ m := by
    have := hmc
    rwa [div_lt_iff₀ hpow] at this
  have h2 : ((2 * m + 1 : ℕ) : ℝ) * L + 1 ≤ m * (3 * L + 1) := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (by linarith : (0 : ℝ) ≤ L + 1)]
  have h3 : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * L + 1 := by positivity
  have h4 : (((2 * m + 1 : ℕ) : ℝ) * L + 1) ^ 4 ≤ ((m : ℝ) * (3 * L + 1)) ^ 4 :=
    pow_le_pow_left₀ h3 h2 4
  have hK : 0 < 24 * (3 * L + 1) ^ 4 := by positivity
  have h5 : 24 * (3 * L + 1) ^ 4 * c = τ := by
    rw [hc_def]; field_simp
  calc 24 * (((2 * m + 1 : ℕ) : ℝ) * L + 1) ^ 4 ≤ 24 * ((m : ℝ) * (3 * L + 1)) ^ 4 := by
        linarith
    _ = 24 * (3 * L + 1) ^ 4 * (m : ℝ) ^ 4 := by ring
    _ < 24 * (3 * L + 1) ^ 4 * (c * (1 + ε) ^ m) := mul_lt_mul_of_pos_left h1 hK
    _ = (1 + ε) ^ m * τ := by rw [← h5]; ring

/-- If every even step `j = 2, …, 2k` grows by more than the factor `1 + ε`, then
`W_{2k+1} ≥ (1+ε)^k W₁`. -/
private lemma odd_growth (ε : ℝ) (hε : 0 < ε) (W : ℕ → ℝ) (m : ℕ)
    (hgrow : ∀ j : ℕ, 2 ≤ j → j ≤ 2 * m → ε * W (j - 1) < W (j + 1) - W (j - 1)) :
    ∀ k : ℕ, k ≤ m → (1 + ε) ^ k * W 1 ≤ W (2 * k + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h := hgrow (2 * k + 2) (by omega) (by omega)
    have e1 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    have e2 : 2 * (k + 1) + 1 = 2 * k + 2 + 1 := by ring
    rw [e1] at h
    rw [e2, pow_succ]
    have hih := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ 1 + ε)
    nlinarith

theorem prop_3_3_pigeonhole_proof (ε τ L : ℝ) (hε : 0 < ε) (hτ : 0 < τ) (hL : 0 < L) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ b : ℝ, 0 < b → ∀ W : ℕ → ℝ, Monotone W → τ * b ≤ W 1 →
      (∀ j : ℕ, 1 ≤ j → W j ≤ 24 * ((j : ℝ) * L + 1) ^ 4 * b) →
        ∃ j : ℕ, 2 ≤ j ∧ j ≤ J ∧ W (j + 1) - W (j - 1) ≤ ε * W (j - 1) := by
  obtain ⟨m, hm1, hm⟩ := exists_exp_beats_quartic ε τ L hε hτ hL
  refine ⟨2 * m, by omega, ?_⟩
  intro b hb W _ hW1 hWup
  by_contra hcon
  push Not at hcon
  have hfin := odd_growth ε hε W m hcon m le_rfl
  have hup := hWup (2 * m + 1) (by omega)
  have hpow : 0 < (1 + ε) ^ m := by positivity
  have hA : (1 + ε) ^ m * (τ * b) ≤ (1 + ε) ^ m * W 1 :=
    mul_le_mul_of_nonneg_left hW1 hpow.le
  have hB : 24 * (((2 * m + 1 : ℕ) : ℝ) * L + 1) ^ 4 * b < (1 + ε) ^ m * τ * b :=
    mul_lt_mul_of_pos_right hm hb
  nlinarith

end D4Crystallization
