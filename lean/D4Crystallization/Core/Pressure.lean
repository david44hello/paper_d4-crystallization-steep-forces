-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.GlobalVolume
public import D4Crystallization.Core.FarRepulsive
public import D4Crystallization.Paper.Statements

/-!
# Theorem 1.2
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- The energy of a finite set with a core `G` whose contact strains are small. -/
theorem steep_energy_lower {h₀ C₀ C' : ℝ} {Z G : Finset E4} {η K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η (1 / (4 * K)) K δ0 V)
    (hLC : LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4)) (hu : ∀ p ∈ G, ∀ q ∈ fnbrs Z p, |‖q - p‖ - 2| ≤ 1 / (4 * K)) (hC' : 0 < C')
    (hfar : Z.card * ∑' v : Hfar, V ‖(v : E4)‖ + strainSum Z G / 48 * ∑' v : Hfar, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ -
          C' * errorF Z G * ∑' v : Hfar, ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|) ≤
        ∑ p ∈ G, ∑ q ∈ (Z.erase p) \ fnbrs Z p, V ‖q - p‖) :
    Z.card * Estar V - 2 / 3 * Ppress V * strainSum Z G + K * Dforce V * strainSq Z G - δ0 * Dforce V * (Z \ G).card -
      C' * δ0 * Dforce V * errorF Z G ≤ pairEnergy V Z := by
  have hD : 0 < Dforce V := neg_pos.mpr (hV.deriv_neg _ (by norm_num))
  have hGZ : G ⊆ Z := by exact_mod_cast hLC.subset
  have hposn : ∀ p q : E4, q ≠ p → 0 < V ‖q - p‖ := fun p q hne => hV.pos _ (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hsplit : ∀ p ∈ G, ∑ q ∈ Z.erase p, V ‖p - q‖ = ∑ q ∈ fnbrs Z p, V ‖q - p‖ + ∑ q ∈ (Z.erase p) \ fnbrs Z p, V ‖q - p‖ := by
    intro p _
    have hsub : fnbrs Z p ⊆ Z.erase p := by
      intro q hq
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_erase.2 ⟨h2, h1⟩
    rw [add_comm, Finset.sum_sdiff hsub]
    exact Finset.sum_congr rfl fun q _ => by rw [norm_sub_rev]
  have h1 : ∑ p ∈ G, ∑ q ∈ fnbrs Z p, V ‖q - p‖ + ∑ p ∈ G, ∑ q ∈ (Z.erase p) \ fnbrs Z p, V ‖q - p‖ ≤ pairEnergy V Z := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl hsplit]
    refine Finset.sum_le_sum_of_subset_of_nonneg hGZ fun p _ _ => Finset.sum_nonneg fun q hq => ?_
    exact (hposn q p (Finset.mem_erase.1 hq).1.symm).le
  have h2 : 24 * G.card * V 2 - Dforce V * strainSum Z G + K * Dforce V * strainSq Z G ≤ ∑ p ∈ G, ∑ q ∈ fnbrs Z p, V ‖q - p‖ := by
    have h3 : ∑ p ∈ G, ∑ q ∈ fnbrs Z p, (V 2 - Dforce V * (‖q - p‖ - 2) + K * Dforce V * (‖q - p‖ - 2) ^ 2) ≤
        ∑ p ∈ G, ∑ q ∈ fnbrs Z p, V ‖q - p‖ := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      have h4 := hV.quad (‖q - p‖ - 2) (hu p hp q hq)
      rwa [add_sub_cancel] at h4
    refine le_trans (le_of_eq ?_) h3
    have h5 : ∀ p ∈ G, ∑ q ∈ fnbrs Z p, (V 2 - Dforce V * (‖q - p‖ - 2) + K * Dforce V * (‖q - p‖ - 2) ^ 2) =
        24 * V 2 - Dforce V * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) + K * Dforce V * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2 := by
      intro p hp
      have h6 : ∑ _q ∈ fnbrs Z p, V 2 = 24 * V 2 := by rw [Finset.sum_const, nsmul_eq_mul, fnbrs_card hLC hp]; norm_num
      rw [Finset.mul_sum, Finset.mul_sum, ← h6, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h5, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    rw [strainSum, strainSq]
    ring
  have hsN : Summable fun v : Hnz => V ‖(v : E4)‖ :=
    Summable.of_nonneg_of_le (fun v => (hV.pos _ (norm_pos_iff.2 v.2.2)).le) (fun v => by
      have : 0 ≤ ‖(v : E4)‖ * |deriv V ‖(v : E4)‖| := by positivity
      linarith) hV.summable
  have hE : Estar V = 24 * V 2 + ∑' v : Hfar, V ‖(v : E4)‖ := tsum_shell_split V hsN
  have hfar0 : 0 ≤ ∑' v : Hfar, V ‖(v : E4)‖ := tsum_nonneg fun v => (hV.pos _ (by linarith [Hfar_norm v])).le
  have hcancel := eq_5_9_linear_cancel_proof η (1 / (4 * K)) K δ0 V hV
  have hXi : ∑' v : Hfar, ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|) ≤ δ0 * Dforce V := by
    have h3 := hV.tail
    rw [Xi, inv_mul_le_iff₀ hD] at h3
    linarith
  have hcore := hV.core
  have hcard : (Z.card : ℝ) = (Z \ G).card + G.card := by exact_mod_cast (Finset.card_sdiff_add_card_eq_card hGZ).symm
  have hF := errorF_nonneg Z G
  have h5 : C' * errorF Z G * ∑' v : Hfar, ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|) ≤ C' * errorF Z G * (δ0 * Dforce V) :=
    mul_le_mul_of_nonneg_left hXi (by positivity)
  have h6 : 24 * V 2 * ((Z \ G).card : ℝ) ≤ δ0 * Dforce V * (Z \ G).card := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h7 := hcancel.1.trans hcancel.2
  generalize ∑' v : Hfar, V ‖(v : E4)‖ = a at *
  generalize ∑' v : Hfar, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ = b at *
  generalize ∑' v : Hfar, ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|) = d at *
  have h8 : strainSum Z G * (-Dforce V + 1 / 48 * b + 2 / 3 * Ppress V) = 0 := by rw [h7, mul_zero]
  rw [hE, hcard] at *
  nlinarith [h1, h2, h5, h6, h8, hfar]

theorem coercive_pressure (hLi : LiLocalCount) : ∃ (L K τ : ℝ) (J : ℕ) (η δ0 c : ℝ), 0 < L ∧ 2 ≤ K ∧ 0 < τ ∧ 2 ≤ J ∧
    (0 < η ∧ η < 1 / 10) ∧ (0 < δ0 ∧ δ0 < 1 / 10) ∧ 0 < c ∧ CoercivePressure L K τ J η δ0 c := by
  obtain ⟨h₀, C₀, C₆, hh₀, hC₀, hC₆, hglob⟩ := global_volume hLi
  set K : ℝ := 2 * C₆ + 2 with hK
  have hK2 : 2 ≤ K := by linarith
  obtain ⟨τ, J, η, hτ, hJ, hη, hvol⟩ := hglob (1 / (4 * K)) (by positivity)
  obtain ⟨Csh, hCsh, hshell⟩ := shell_data h₀ C₀ hh₀ hC₀
  obtain ⟨C', hC', hfar⟩ := far_energy_repulsive Csh hCsh
  set CJ : ℝ := (J * 20 + 1) ^ 4 with hCJ
  have hCJ0 : 0 < CJ := by positivity
  set δ0 : ℝ := min (1 / 20) (min (1 / C') (τ / (24 * ((1 + C') * CJ)))) with hδ0
  have hδpos : 0 < δ0 := by positivity
  have hδ1 : δ0 ≤ 1 / 20 := min_le_left _ _
  have hδ2 : C' * δ0 ≤ 1 := by
    have h1 : δ0 ≤ 1 / C' := (min_le_right _ _).trans (min_le_left _ _)
    calc C' * δ0 ≤ C' * (1 / C') := by gcongr
      _ = 1 := by field_simp
  have hδ3 : δ0 * (1 + C') * CJ ≤ τ / 24 := by
    have h1 : δ0 ≤ τ / (24 * ((1 + C') * CJ)) := (min_le_right _ _).trans (min_le_right _ _)
    calc δ0 * (1 + C') * CJ = δ0 * ((1 + C') * CJ) := by ring
      _ ≤ τ / (24 * ((1 + C') * CJ)) * ((1 + C') * CJ) := by gcongr
      _ = τ / 24 := by field_simp
  refine ⟨20, K, τ, J, η, δ0, min 1 (τ / 12), by norm_num, hK2, hτ, hJ, hη, ⟨hδpos, by linarith⟩, by positivity, ?_⟩
  intro X Z hmax
  obtain ⟨j, hj2, hjJ, hcard, hLC, hcon, hV6⟩ := hvol Z fun p hp q hq hne => hmax.2.1 q hq p hp hne.symm
  refine ⟨j, hj2, hjJ, hcard, fun p hp => ?_, fun V hV => ?_⟩
  · obtain ⟨h1, -, h3⟩ := hcon p hp
    rw [h1]
    exact ⟨fnbrs_card hLC hp, h3⟩
  · set I := interfaceSites η τ 20 j Z with hI
    set G := Z \ I with hG
    have hIZ : I ⊆ Z := Finset.filter_subset _ _
    have hZG : Z \ G = I := by rw [hG, Finset.sdiff_sdiff_eq_self hIZ]
    have hstrain : contactStrain η Z G = strainSq Z G := by
      rw [contactStrain, strainSq]
      exact Finset.sum_congr rfl fun p hp => by rw [(hcon p hp).1]
    obtain ⟨S⟩ := hshell Z G hLC
    have hGZ : G ⊆ Z := Finset.sdiff_subset
    have hen := steep_energy_lower hV hLC (fun p hp => (hcon p hp).2.1) hC' (hfar Z G hGZ S η _ K δ0 V hV)
    obtain ⟨hD, -, hP2⟩ := sec1_1_P_div_D_proof η _ K δ0 V ⟨hδpos, by linarith⟩ hV
    have hP1 := (sec5_2_P_div_D_sharp_proof η _ K δ0 V hV).1
    have hprune := lemma_2_1_pruning η _ K δ0 V hη.1 hV X Z hmax
    have hXZ : (X.card : ℝ) - Z.card = (X \ Z).card := by
      have : (X.card : ℝ) = (X \ Z).card + Z.card := by exact_mod_cast (Finset.card_sdiff_add_card_eq_card hmax.1).symm
      linarith
    rw [hXZ] at hprune
    rw [PressureInequality, hstrain]
    have hQ := strainSq_nonneg Z G
    have hm0 : (0 : ℝ) ≤ (X \ Z).card := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (defectSites η τ Z).card := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    rw [errorF, hZG] at hen
    rw [pressureLHS] at hprune ⊢
    have hc1 : min 1 (τ / 12) ≤ 1 := min_le_left _ _
    have hc2 : min 1 (τ / 12) ≤ τ / 12 := min_le_right _ _
    have hPV := mul_le_mul_of_nonneg_left hV6 (by linarith : 0 ≤ Ppress V)
    rw [pressureLHS] at hprune
    have key : Dforce V * (τ / 12 * (defectSites η τ Z).card + strainSq Z G) ≤
        pairEnergy V Z + Ppress V * (unionVolume Z - 8 * Z.card) - Z.card * Estar V := by
      have e1 : 3 / 2 * Dforce V * (τ / 12 * (defectSites η τ Z).card) ≤ Ppress V * (τ / 12 * (defectSites η τ Z).card) :=
        mul_le_mul_of_nonneg_right hP1 (by positivity)
      have e2 : Ppress V * (C₆ * strainSq Z G) ≤ 2 * Dforce V * (C₆ * strainSq Z G) := mul_le_mul_of_nonneg_right hP2 (by positivity)
      have e3 : C' * δ0 * (Dforce V * strainSq Z G) ≤ 1 * (Dforce V * strainSq Z G) := mul_le_mul_of_nonneg_right hδ2 (by positivity)
      have e4 : δ0 * (1 + C') * (Dforce V * I.card) ≤ δ0 * (1 + C') * (Dforce V * (CJ * (defectSites η τ Z).card)) := by gcongr
      have e5 : δ0 * (1 + C') * CJ * (Dforce V * (defectSites η τ Z).card) ≤ τ / 24 * (Dforce V * (defectSites η τ Z).card) :=
        mul_le_mul_of_nonneg_right hδ3 (by positivity)
      rw [hK] at hen
      linarith
    have f1 : min 1 (τ / 12) * (Dforce V * (X \ Z).card) ≤ 1 * (Dforce V * (X \ Z).card) := mul_le_mul_of_nonneg_right hc1 (by positivity)
    have f2 : min 1 (τ / 12) * (Dforce V * (defectSites η τ Z).card) ≤ τ / 12 * (Dforce V * (defectSites η τ Z).card) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    have f3 : min 1 (τ / 12) * (Dforce V * strainSq Z G) ≤ 1 * (Dforce V * strainSq Z G) := mul_le_mul_of_nonneg_right hc1 (by positivity)
    linarith

end D4Crystallization
