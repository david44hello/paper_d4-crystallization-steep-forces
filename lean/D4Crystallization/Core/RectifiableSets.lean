-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Tactic

/-!
# Theorem 1.4 (2) from the constant for the cube
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private theorem one_isCPDWeight {n : ℕ} (A : Set (En n)) :
    IsCPDWeight A (fun _ _ => 1) := by
  constructor
  · intro x hx y hy
    rfl
  · exact Filter.Eventually.of_forall fun _ => continuousWithinAt_const
  · refine ⟨Set.univ, isOpen_univ, ?_, 1, by simp, ?_⟩
    · intro x hx
      exact Set.mem_univ _
    · intro q hq
      exact le_rfl
  · intro B hB hBA hdiag
    exact ⟨1, by simp, fun _ _ => le_rfl⟩

private theorem weightedHausdorff_one {n : ℕ} (s : ℝ) (A : Set (En n)) :
    weightedHausdorff s (fun _ _ => 1) A =
      Measure.euclideanHausdorffMeasure 4 A := by
  simp [weightedHausdorff]

private theorem pairEnergy_rpow_nonneg (s : ℝ) (ω : Finset E4) :
    0 ≤ pairEnergy (fun r => r ^ (-s)) ω := by
  unfold pairEnergy
  exact Finset.sum_nonneg fun x hx =>
    Finset.sum_nonneg fun y hy =>
      Real.rpow_nonneg (norm_nonneg _) _

private theorem one_weight_pairEnergy (s : ℝ) (ω : Finset E4) :
    (∑ x ∈ ω, ∑ y ∈ ω.erase x,
      (1 : ℝ≥0∞) * ENNReal.ofReal (‖x - y‖ ^ (-s))) =
        ENNReal.ofReal (pairEnergy (fun r => r ^ (-s)) ω) := by
  simp only [one_mul, pairEnergy]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro y hy
    exact Real.rpow_nonneg (norm_nonneg _) _
  · intro x hx
    exact Finset.sum_nonneg fun y hy =>
      Real.rpow_nonneg (norm_nonneg _) _

private theorem minWeightedRiesz_one_eq_ofReal (s : ℝ) (A : Set E4) (N : ℕ)
    (hN : ∃ ω : Finset E4, (ω : Set E4) ⊆ A ∧ ω.card = N) :
    minWeightedRiesz s (fun _ _ => 1) A N =
      ENNReal.ofReal (minRiesz s A N) := by
  obtain ⟨ω₀, hω₀A, hω₀N⟩ := hN
  let S : Set ℝ :=
    {e | ∃ ω : Finset E4, (ω : Set E4) ⊆ A ∧ ω.card = N ∧
      e = pairEnergy (fun r => r ^ (-s)) ω}
  let M : ℝ≥0∞ :=
    ⨅ (ω : Finset E4) (_ : (ω : Set E4) ⊆ A ∧ ω.card = N),
      ENNReal.ofReal (pairEnergy (fun r => r ^ (-s)) ω)
  have hSne : S.Nonempty :=
    ⟨_, ω₀, hω₀A, hω₀N, rfl⟩
  have hSnonneg : ∀ e ∈ S, 0 ≤ e := by
    rintro e ⟨ω, hωA, hωN, rfl⟩
    exact pairEnergy_rpow_nonneg s ω
  have hSbdd : BddBelow S :=
    ⟨0, fun e he => hSnonneg e he⟩
  have hMle (ω : Finset E4)
      (hω : (ω : Set E4) ⊆ A ∧ ω.card = N) :
      M ≤ ENNReal.ofReal (pairEnergy (fun r => r ^ (-s)) ω) := by
    exact iInf_le_of_le ω (iInf_le _ hω)
  have hMtop : M ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (hMle ω₀ ⟨hω₀A, hω₀N⟩) (by simp)
  unfold minWeightedRiesz
  simp_rw [one_weight_pairEnergy]
  change M = ENNReal.ofReal (sInf S)
  apply le_antisymm
  · apply (ENNReal.toReal_le_toReal hMtop ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (le_csInf hSne hSnonneg)]
    refine le_csInf hSne ?_
    rintro e ⟨ω, hωA, hωN, rfl⟩
    have hle :
        M.toReal ≤
          (ENNReal.ofReal (pairEnergy (fun r => r ^ (-s)) ω)).toReal :=
      (ENNReal.toReal_le_toReal hMtop ENNReal.ofReal_ne_top).mpr
        (hMle ω ⟨hωA, hωN⟩)
    simpa only [ENNReal.toReal_ofReal (pairEnergy_rpow_nonneg s ω)] using hle
  · refine le_iInf fun ω => le_iInf fun hω => ?_
    apply ENNReal.ofReal_le_ofReal
    exact csInf_le hSbdd ⟨ω, hω.1, hω.2, rfl⟩

private theorem unitCube_competitors (N : ℕ) :
    ∃ ω : Finset E4, (ω : Set E4) ⊆ unitCube ∧ ω.card = N := by
  let f : Fin N → E4 :=
    fun j => WithLp.toLp 2
      (fun _ : Fin 4 => (j.val : ℝ) / ((N : ℝ) + 1))
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by
    positivity
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have heq := congrArg (fun x : E4 => x (0 : Fin 4)) hij
    change (i.val : ℝ) / ((N : ℝ) + 1) =
      (j.val : ℝ) / ((N : ℝ) + 1) at heq
    have hval : (i.val : ℝ) = (j.val : ℝ) :=
      (div_left_inj' (ne_of_gt hden)).mp heq
    exact_mod_cast hval
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    intro k
    change 0 ≤ (j.val : ℝ) / ((N : ℝ) + 1) ∧
      (j.val : ℝ) / ((N : ℝ) + 1) ≤ 1
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
    · apply (div_le_one hden).mpr
      have hjlt : (j.val : ℝ) < (N : ℝ) := by
        exact_mod_cast j.isLt
      linarith
  · rw [Finset.card_image_of_injective _ hf]
    simp

/-- The cube-specific geometry and scalar-cast comparison. -/
private theorem unitCube_comparison (s : ℝ) :
    IsCompactRectifiable unitCube ∧
      Measure.euclideanHausdorffMeasure 4 unitCube = 1 ∧
      (∀ᶠ N : ℕ in atTop,
        minWeightedRiesz s (fun _ _ => 1) unitCube N /
            (N : ℝ≥0∞) ^ (1 + s / 4) =
          ENNReal.ofReal
            (minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4))) := by
  have henergy (N : ℕ) :
      minWeightedRiesz s (fun _ _ => 1) unitCube N =
        ENNReal.ofReal (minRiesz s unitCube N) :=
    minWeightedRiesz_one_eq_ofReal s unitCube N (unitCube_competitors N)
  have hset : (unitCube : Set E4) = (@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹' Set.Icc 0 1 := by
    ext x
    change (∀ i, 0 ≤ x i ∧ x i ≤ 1) ↔ ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1)
    exact forall_and
  have hbdd : (unitCube : Set E4) ⊆ Metric.closedBall 0 2 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have h1 : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      nlinarith [hx 0, hx 1, hx 2, hx 3]
    exact le_of_sq_le_sq h1 (by norm_num)
  have hclosed : IsClosed (unitCube : Set E4) := by
    rw [hset]
    exact isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)
  have hcompact : IsCompact (unitCube : Set E4) :=
    (isCompact_closedBall (0 : E4) 2).of_isClosed_subset hclosed hbdd
  refine ⟨⟨hcompact, unitCube, id, 1, hcompact.isBounded, LipschitzWith.id.lipschitzOnWith,
    (Set.image_id _).symm⟩, ?_, ?_⟩
  · have hvol : (Measure.euclideanHausdorffMeasure 4 : Measure E4) = volume := EuclideanSpace.euclideanHausdorffMeasure_eq_volume 4
    rw [hvol, hset, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    simp
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [henergy, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hN0 _),
      ← ENNReal.ofReal_rpow_of_pos hN0, ENNReal.ofReal_natCast]

/-- If the unit cube has the constant `2^{s/4} ζ_{D₄}(s)`, the theorem of Borodachov, Hardin and Saff gives the limits for
all compact 4-rectifiable sets and all CPD-weights. -/
theorem rectifiable_of_cube (hBHS : BorodachovHardinSaff) (s : ℝ) (hs : 4 < s)
    (hcube : Tendsto (fun N : ℕ => minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4)) atTop
      (nhds (2 ^ (s / 4) * zetaD4 s))) (n : ℕ) (hn : 4 ≤ n) (A : Set (En n)) (hA : IsCompactRectifiable A) :
    Tendsto (fun N : ℕ => minWeightedRiesz s (fun _ _ => 1) A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
        (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) / Measure.euclideanHausdorffMeasure 4 A ^ (s / 4))) ∧
      ∀ w : En n → En n → ℝ≥0∞, IsCPDWeight A w →
        Tendsto (fun N : ℕ => minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
          (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) / weightedHausdorff s w A ^ (s / 4))) := by
  obtain ⟨C, hCpos, hCfin, hC⟩ := hBHS s hs
  obtain ⟨hrect, hvol, hcmp⟩ := unitCube_comparison s
  have hreal :
      Tendsto
        (fun N : ℕ =>
          ENNReal.ofReal
            (minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4)))
        atTop (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hcube
  have hcubeENN :
      Tendsto
        (fun N : ℕ =>
          minWeightedRiesz s (fun _ _ => 1) unitCube N /
            (N : ℝ≥0∞) ^ (1 + s / 4))
        atTop (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s))) :=
    hreal.congr' (hcmp.mono fun _ h => h.symm)
  have hcubeC :
      Tendsto
        (fun N : ℕ =>
          minWeightedRiesz s (fun _ _ => 1) unitCube N /
            (N : ℝ≥0∞) ^ (1 + s / 4))
        atTop (nhds C) := by
    simpa only [weightedHausdorff_one, hvol, ENNReal.one_rpow, div_one] using
      (hC 4 (Nat.le_refl 4) unitCube hrect
        (fun _ _ => 1) (one_isCPDWeight unitCube))
  have hCeq : C = ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) :=
    tendsto_nhds_unique hcubeC hcubeENN
  constructor
  · simpa only [hCeq, weightedHausdorff_one] using
      (hC n hn A hA (fun _ _ => 1) (one_isCPDWeight A))
  · intro w hw
    simpa only [hCeq] using hC n hn A hA w hw

end D4Crystallization
