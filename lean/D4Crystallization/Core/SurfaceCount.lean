-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import D4Crystallization.Proofs.LoomisWhitney
public import Mathlib.Tactic

/-!
# The number of sites without a full star
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- A point at distance two from the center of a full star is near one of the outer points of the star. -/
private lemma surface_star_covers (p y : E4) (hy : ‖y - p‖ = 2) (O : E4 ≃ₗᵢ[ℝ] E4) :
    ∃ r ∈ R, ‖y - p - O r‖ < 8 / 5 := by
  set v : E4 := O.symm (y - p) with hv
  have hvn : ‖v‖ = 2 := by rw [hv, O.symm.norm_map, hy]
  have hu : ‖(1 / 2 : ℝ) • v‖ = 1 := by
    rw [norm_smul, hvn]
    norm_num
  obtain ⟨r, hr, hinner⟩ := lemma_2_2_covering_cosine_proof _ hu
  refine ⟨r, hr, ?_⟩
  have h2 : (1.41 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hinv : (1 : ℝ) / √2 = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hinv, real_inner_smul_left, real_inner_smul_right] at hinner
  have hnorm : ‖y - p - O r‖ = ‖v - r‖ := by
    rw [← O.norm_map (v - r), map_sub, hv, O.apply_symm_apply]
  have hsq : ‖v - r‖ ^ 2 ≤ 2.36 := by
    rw [norm_sub_sq_real, hvn, hr.2]
    linarith
  rw [hnorm]
  nlinarith [norm_nonneg (v - r)]

/-- The deletion of a coordinate does not increase distances. -/
private lemma surface_delete_le (i : Fin 4) (x y : E4) : ‖deleteCoord i x - deleteCoord i y‖ ≤ ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_succAbove (fun j => ‖(x - y) j‖ ^ 2) i]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- On every line in a coordinate direction the last point of the union of the balls lies in a ball about a site of `S`. -/
private lemma surface_last_point (Z S : Finset E4)
    (hfull : ∀ p ∈ Z, p ∉ S → ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ r ∈ R, ∃ q ∈ Z, ‖q - p - O r‖ ≤ 1 / 10)
    (i : Fin 4) (x : E4) (hx : x ∈ ⋃ z ∈ Z, Metric.closedBall z 2) :
    ∃ z ∈ S, deleteCoord i x ∈ Metric.closedBall (deleteCoord i z) 2 := by
  have hU : IsCompact (⋃ z ∈ Z, Metric.closedBall z (2 : ℝ)) :=
    Z.finite_toSet.isCompact_biUnion fun z _ => isCompact_closedBall z 2
  have hline : IsClosed {y : E4 | ∀ j, j ≠ i → y j = x j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (EuclideanSpace.proj j).continuous continuous_const
  obtain ⟨y, ⟨hyU, hyx⟩, hmax⟩ := (hU.inter_right hline).exists_isMaxOn ⟨x, hx, fun _ _ => rfl⟩
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
  have hout : ∀ z ∈ Z, 2 ≤ ‖y - z‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    set δ : ℝ := 2 - ‖y - z‖ with hδ
    have hδ0 : 0 < δ := by linarith
    have hmem : y + δ • EuclideanSpace.single i (1 : ℝ) ∈
        (⋃ z ∈ Z, Metric.closedBall z (2 : ℝ)) ∩ {y : E4 | ∀ j, j ≠ i → y j = x j} := by
      refine ⟨Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hδ0, norm_one, mul_one]
        linarith
      · intro j hj
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_neg hj, smul_zero, add_zero]
        exact hyx j hj
    have h := hmax hmem
    change (y + δ • EuclideanSpace.single i (1 : ℝ)) i ≤ y i at h
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_pos rfl, smul_eq_mul] at h
    linarith
  obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp hyU
  rw [Metric.mem_closedBall, dist_eq_norm] at hyp
  have hpS : p ∈ S := by
    by_contra hpS
    obtain ⟨O, hO⟩ := hfull p hp hpS
    obtain ⟨r, hr, hyr⟩ := surface_star_covers p y (le_antisymm hyp (hout p hp)) O
    obtain ⟨q, hq, hqr⟩ := hO r hr
    have h1 : ‖y - q‖ ≤ ‖y - p - O r‖ + ‖q - p - O r‖ := by
      have h2 : y - q = (y - p - O r) - (q - p - O r) := by abel
      rw [h2]
      exact norm_sub_le _ _
    linarith [hout q hq]
  refine ⟨p, hpS, ?_⟩
  have hdel : deleteCoord i x = deleteCoord i y := by
    ext j
    exact (hyx _ (Fin.succAbove_ne i j)).symm
  rw [hdel, Metric.mem_closedBall, dist_eq_norm]
  exact (surface_delete_le i y p).trans hyp

/-- The disjoint balls of radius `9/10` bound the number of sites by the volume. -/
private lemma surface_volume_lower (Z : Finset E4) (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) :
    Z.card * volume (Metric.ball (0 : E4) (9 / 10)) ≤ volume (⋃ z ∈ Z, Metric.closedBall z (2 : ℝ)) := by
  have hdis : (Z : Set E4).PairwiseDisjoint fun z => Metric.ball z (9 / 10 : ℝ) := by
    intro p hp q hq hpq
    refine Metric.ball_disjoint_ball ?_
    rw [dist_comm, dist_eq_norm]
    linarith [hsep p hp q hq hpq]
  calc (Z.card : ℝ≥0∞) * volume (Metric.ball (0 : E4) (9 / 10))
      = ∑ z ∈ Z, volume (Metric.ball z (9 / 10 : ℝ)) := by
        rw [Finset.sum_congr rfl fun z _ => Measure.addHaar_ball_center volume z (9 / 10 : ℝ),
          Finset.sum_const, nsmul_eq_mul]
    _ = volume (⋃ z ∈ Z, Metric.ball z (9 / 10 : ℝ)) :=
        (measure_biUnion_finset hdis fun z _ => measurableSet_ball).symm
    _ ≤ _ := measure_mono (Set.iUnion₂_mono fun z _ =>
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))

/-- If every site of a finite separated set `Z` outside `S` has neighbors near a rotated copy of the root shell, then
`|Z| ≤ C |S|^{4/3}`. -/
theorem surface_count : ∃ C : ℝ, 0 < C ∧ ∀ Z S : Finset E4, S ⊆ Z →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) →
      (∀ p ∈ Z, p ∉ S → ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ r ∈ R, ∃ q ∈ Z, ‖q - p - O r‖ ≤ 1 / 10) →
        (Z.card : ℝ) ≤ C * (S.card : ℝ) ^ (4 / 3 : ℝ) := by
  set c : ℝ := volume.real (Metric.ball (0 : E4) (9 / 10)) with hc
  set d : ℝ := volume.real (Metric.closedBall (0 : E3) 2) with hd
  have hcE : volume (Metric.ball (0 : E4) (9 / 10)) = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hdE : volume (Metric.closedBall (0 : E3) 2) = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have hc0 : 0 < c := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hd0 : 0 < d :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (by norm_num)).ne' measure_closedBall_lt_top.ne
  refine ⟨(d ^ 4 / c ^ 3) ^ (1 / 3 : ℝ), by positivity, ?_⟩
  intro Z S _ hsep hfull
  have hproj : ∀ i : Fin 4, volume (deleteCoord i '' ⋃ z ∈ Z, Metric.closedBall z (2 : ℝ)) ≤
      ENNReal.ofReal (S.card * d) := by
    intro i
    have hsub : (deleteCoord i '' ⋃ z ∈ Z, Metric.closedBall z (2 : ℝ)) ⊆
        ⋃ z ∈ S, Metric.closedBall (deleteCoord i z) 2 := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, h⟩ := surface_last_point Z S hfull i x hx
      exact Set.mem_iUnion₂.mpr ⟨z, hz, h⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans ?_)
    rw [Finset.sum_congr rfl fun z _ => Measure.addHaar_closedBall_center volume (deleteCoord i z) (2 : ℝ),
      Finset.sum_const, nsmul_eq_mul, hdE, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hU : IsCompact (⋃ z ∈ Z, Metric.closedBall z (2 : ℝ)) :=
    Z.finite_toSet.isCompact_biUnion fun z _ => isCompact_closedBall z 2
  have hmain : ENNReal.ofReal ((Z.card * c) ^ 3) ≤ ENNReal.ofReal ((S.card * d) ^ 4) := by
    calc ENNReal.ofReal ((Z.card * c) ^ 3)
        = (Z.card * volume (Metric.ball (0 : E4) (9 / 10))) ^ 3 := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hcE]
      _ ≤ volume (⋃ z ∈ Z, Metric.closedBall z (2 : ℝ)) ^ 3 := by
          gcongr
          exact surface_volume_lower Z hsep
      _ ≤ ∏ i : Fin 4, volume (deleteCoord i '' ⋃ z ∈ Z, Metric.closedBall z (2 : ℝ)) :=
          sec7_loomis_whitney_proof _ hU
      _ ≤ ∏ _i : Fin 4, ENNReal.ofReal (S.card * d) := Finset.prod_le_prod' fun i _ => hproj i
      _ = ENNReal.ofReal ((S.card * d) ^ 4) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  have hreal : (Z.card * c) ^ 3 ≤ (S.card * d) ^ 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain
  have hcube : (Z.card : ℝ) ^ 3 ≤ d ^ 4 / c ^ 3 * (S.card : ℝ) ^ 4 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (Z.card : ℝ) ^ 3 * c ^ 3 = (Z.card * c) ^ 3 := by ring
      _ ≤ (S.card * d) ^ 4 := hreal
      _ = d ^ 4 * (S.card : ℝ) ^ 4 := by ring
  calc (Z.card : ℝ) = ((Z.card : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
    _ ≤ (d ^ 4 / c ^ 3 * (S.card : ℝ) ^ 4) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    _ = (d ^ 4 / c ^ 3) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (4 / 3 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (S.card : ℝ) 4,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num

end D4Crystallization
