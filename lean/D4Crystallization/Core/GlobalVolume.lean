-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.GlobalSteps

/-!
# The volume bound with interface
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

theorem contact_square {η Cw τ w d : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hCw : 0 < Cw) (hw : 0 ≤ w) (hwτ : w ≤ τ) (h1 : 2 ≤ (1 + η) * d)
    (h2 : (1 + η) * d ≤ 2 + Cw * w) : -(2 * η) ≤ d - 2 ∧ d - 2 ≤ Cw * w ∧ (d - 2) ^ 2 ≤ 2 * Cw ^ 2 * τ * w + 8 * η ^ 2 := by
  have hd0 : 0 ≤ d := by
    by_contra h
    nlinarith
  have hd2 : d ≤ 2 + Cw * w := by nlinarith
  have hd3 : 2 - 2 * η ≤ d := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h (by linarith : 0 < 1 + η), sq_nonneg η]
  have hCww : 0 ≤ Cw * w := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have h3 : (d - 2) ^ 2 ≤ (Cw * w + 2 * η) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h4 : (Cw * w + 2 * η) ^ 2 ≤ 2 * (Cw * w) ^ 2 + 8 * η ^ 2 := by nlinarith [sq_nonneg (Cw * w - 2 * η)]
  have h5 : (Cw * w) ^ 2 ≤ Cw ^ 2 * τ * w := by
    have : w * w ≤ τ * w := by gcongr
    nlinarith [sq_nonneg Cw]
  linarith

/-- Step 5: the volumes of the core. -/
theorem core_volume (h₀ C₀ Cw τ₀ : ℝ) (hh : 0 < h₀) (hC : 0 < C₀) (hCw : 0 < Cw) (hτ₀ : 0 < τ₀) : ∃ τ₂ η₂ C₆ : ℝ, 0 < τ₂ ∧ 0 < η₂ ∧ 0 < C₆ ∧
    ∀ η τ : ℝ, 0 < η → η ≤ η₂ → η < 1 / 10 → 0 < τ → τ ≤ τ₂ → ∀ Z : Finset E4, (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) →
      (∀ p ∈ Z, 0 ≤ deficit η Z p) → LocalCrystal h₀ C₀ (Z : Set E4) {p | p ∈ Z ∧ deficit η Z p < τ₀} → ContactBound η τ₀ Cw Z →
        ∀ j : ℕ, 2 ≤ j →
          8 * ((Z \ interfaceSites η τ 20 j Z).card : ℝ) + 2 / 3 * strainSum Z (Z \ interfaceSites η τ 20 j Z) -
              C₆ * strainSq Z (Z \ interfaceSites η τ 20 j Z) - C₆ * τ * (layerMass η τ Z j - layerMass η τ Z (j - 1)) -
              C₆ * η ^ 2 * (interfaceSites η τ 20 j Z).card ≤
            ∑ p ∈ Z \ interfaceSites η τ 20 j Z, localVolume (Z : Set E4) p := by
  obtain ⟨h₁, C, hh₁, hCp, hvor⟩ := voronoi_lower h₀ C₀ hh hC
  set C₆ : ℝ := C * 10 ^ 4 * (1 + 48 * Cw ^ 2 + 192) with hC₆
  set t : ℝ := h₁ ^ 2 / (10 ^ 4 * (48 * Cw ^ 2 + 192)) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨min τ₀ (min 1 t), min 1 t, C₆, by positivity, by positivity, by positivity, ?_⟩
  intro η τ hη hη2 hη10 hτ hτ2 Z hsep hw hLC hcon j hj
  have hττ₀ : τ ≤ τ₀ := hτ2.trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := hτ2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτt : τ ≤ t := hτ2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηt : η ≤ t := hη2.trans (min_le_right _ _)
  have hη1 : η ≤ 1 := by linarith
  set I := interfaceSites η τ 20 j Z with hI
  set I' := interfaceSites η τ 20 (j - 1) Z with hI'
  set G₁ : Finset E4 := Z.filter fun p => deficit η Z p < τ₀ with hG₁
  have hG₁c : (G₁ : Set E4) = {p | p ∈ Z ∧ deficit η Z p < τ₀} := by
    ext p
    simp [hG₁]
  have hLC' : LocalCrystal h₀ C₀ (Z : Set E4) (G₁ : Set E4) := by rw [hG₁c]; exact hLC
  have hsep' : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖ := fun p hp q hq hne =>
    hLC.sep p (Finset.mem_coe.2 hp) q (Finset.mem_coe.2 hq) hne
  -- outside the smaller layer the deficits are small
  have hout : ∀ x ∈ Z, x ∉ I' → deficit η Z x < τ := by
    intro x hx hxI
    by_contra hlt
    exact hxI (defect_sub_interface η τ _ Z (Finset.mem_filter.2 ⟨hx, not_lt.1 hlt⟩))
  have hstrain : ∀ x ∈ Z, x ∉ I' → strainAt Z x ≤ 48 * Cw ^ 2 * τ * deficit η Z x + 192 * η ^ 2 := by
    intro x hx hxI
    have h1 := hout x hx hxI
    have hcard : (fnbrs Z x).card = 24 := by
      have h2 := hLC'.card x (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hx, h1.trans_le hττ₀⟩))
      have h3 : nbrs (Z : Set E4) x = (fnbrs Z x : Set E4) := by
        ext q
        simp [nbrs, fnbrs]
      rwa [h3, Set.ncard_coe_finset] at h2
    calc strainAt Z x ≤ ∑ _q ∈ fnbrs Z x, (2 * Cw ^ 2 * τ * deficit η Z x + 8 * η ^ 2) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have h2 := hcon x hx (h1.trans_le hττ₀) q hq
          exact (contact_square hη hη1 hCw (hw x hx) h1.le h2.1 h2.2).2.2
      _ = 48 * Cw ^ 2 * τ * deficit η Z x + 192 * η ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          push_cast
          ring
  -- the neighborhood of a core site avoids the smaller layer
  have hnear : ∀ p ∈ Z \ I, ∀ x ∈ Z, ‖x - p‖ ≤ 6 → x ∉ I' := by
    intro p hp x hx hd hxI
    obtain ⟨hpZ, hpI⟩ := Finset.mem_sdiff.1 hp
    refine hpI ?_
    have h1 := interface_near hη hpZ hxI (by rw [norm_sub_rev]; nlinarith [norm_nonneg (x - p)])
    rwa [Nat.sub_add_cancel (by omega)] at h1
  have hloc : ∀ p ∈ Z \ I, localSq Z G₁ 6 p ≤ ∑ x ∈ (Z \ I').filter (fun x => ‖x - p‖ ≤ 6), strainAt Z x := by
    intro p hp
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => strainAt_nonneg Z x
    intro x hx
    obtain ⟨hxG, hd⟩ := Finset.mem_filter.1 hx
    have hxZ := (Finset.mem_filter.1 hxG).1
    exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hxZ, hnear p hp x hxZ hd⟩, hd⟩
  have hball : ∀ y : E4, ((Z.filter fun q => ‖q - y‖ ≤ 6).card : ℝ) ≤ 10 ^ 4 := by
    intro y
    refine (card_ball_le Z hsep' y 6 (by norm_num)).trans ?_
    norm_num
  have hsmall : ∀ p ∈ Z \ I, localSq Z G₁ 6 p ≤ h₁ ^ 2 := by
    intro p hp
    refine (hloc p hp).trans ?_
    calc ∑ x ∈ (Z \ I').filter (fun x => ‖x - p‖ ≤ 6), strainAt Z x ≤
          ∑ _x ∈ (Z \ I').filter (fun x => ‖x - p‖ ≤ 6), (48 * Cw ^ 2 + 192) * t := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, -⟩ := Finset.mem_filter.1 hx
          obtain ⟨hxZ, hxI⟩ := Finset.mem_sdiff.1 hx1
          refine (hstrain x hxZ hxI).trans ?_
          have h1 := hout x hxZ hxI
          have h2 := hw x hxZ
          have h3 : τ * deficit η Z x ≤ t := by nlinarith
          have h4 : η ^ 2 ≤ t := by nlinarith
          have h5 : 0 ≤ 48 * Cw ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h3 h5]
      _ = ((Z \ I').filter (fun x => ‖x - p‖ ≤ 6)).card * ((48 * Cw ^ 2 + 192) * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 10 ^ 4 * ((48 * Cw ^ 2 + 192) * t) := by
          have h1 : (((Z \ I').filter (fun x => ‖x - p‖ ≤ 6)).card : ℝ) ≤ (Z.filter fun q => ‖q - p‖ ≤ 6).card := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have h2 := h1.trans (hball p)
          gcongr
      _ = h₁ ^ 2 := by
          rw [ht]
          field_simp
  have hone : ∀ p ∈ Z \ I, 8 + 2 / 3 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) - C * localSq Z G₁ 6 p ≤ localVolume (Z : Set E4) p := by
    intro p hp
    have hpZ := (Finset.mem_sdiff.1 hp).1
    have h1 := hvor Z G₁ hLC' p hpZ (√(localSq Z G₁ 6 p)) (Real.sqrt_nonneg _) (Real.sqrt_le_iff.2 ⟨hh₁.le, hsmall p hp⟩)
      (calm_of_localSq Z G₁ 6 p fun x hx hd =>
        Finset.mem_filter.2 ⟨hx, (hout x hx (hnear p hp x hx hd)).trans_le hττ₀⟩)
    rwa [Real.sq_sqrt (localSq_nonneg Z G₁ 6 p)] at h1
  have hsum := Finset.sum_le_sum hone
  have hloc2 : ∑ p ∈ Z \ I, localSq Z G₁ 6 p ≤ 10 ^ 4 * ∑ x ∈ Z \ I', strainAt Z x := by
    calc ∑ p ∈ Z \ I, localSq Z G₁ 6 p ≤ ∑ p ∈ Z \ I, ∑ x ∈ (Z \ I').filter (fun x => ‖x - p‖ ≤ 6), strainAt Z x := Finset.sum_le_sum hloc
      _ ≤ ∑ p ∈ Z, ∑ x ∈ (Z \ I').filter (fun x => ‖x - p‖ ≤ 6), strainAt Z x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ => Finset.sum_nonneg fun x _ => strainAt_nonneg Z x
      _ = ∑ x ∈ Z \ I', ∑ p ∈ Z.filter (fun p => ‖p - x‖ ≤ 6), strainAt Z x := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
        rw [norm_sub_rev]
      _ ≤ ∑ x ∈ Z \ I', 10 ^ 4 * strainAt Z x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hball x) (strainAt_nonneg Z x)
      _ = 10 ^ 4 * ∑ x ∈ Z \ I', strainAt Z x := by rw [Finset.mul_sum]
  have hII : I' ⊆ I := interface_mono η τ (by omega) Z
  have hIZ : I ⊆ Z := interface_sub _ _ _ _
  have hsplit : ∑ x ∈ Z \ I', strainAt Z x = strainSq Z (Z \ I) + ∑ x ∈ I \ I', strainAt Z x := by
    have h1 : Z \ I' = (Z \ I) ∪ (I \ I') := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : x ∈ I
        · exact Or.inr ⟨h3, h2⟩
        · exact Or.inl ⟨h1, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, fun h => h2 (hII h)⟩
        · exact ⟨hIZ h1, h2⟩
    have h2 : Disjoint (Z \ I) (I \ I') := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
    rw [h1, Finset.sum_union h2, strainSq_eq]
  have hring : ∑ x ∈ I \ I', strainAt Z x ≤ 48 * Cw ^ 2 * τ * (layerMass η τ Z j - layerMass η τ Z (j - 1)) + 192 * η ^ 2 * I.card := by
    have hmass : layerMass η τ Z j - layerMass η τ Z (j - 1) = ∑ x ∈ I \ I', deficit η Z x := by
      have := Finset.sum_sdiff (f := fun x => deficit η Z x) hII
      rw [layerMass, layerMass, ← this]
      ring
    calc ∑ x ∈ I \ I', strainAt Z x ≤ ∑ x ∈ I \ I', (48 * Cw ^ 2 * τ * deficit η Z x + 192 * η ^ 2) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
          exact hstrain x (hIZ h1) h2
      _ = 48 * Cw ^ 2 * τ * ∑ x ∈ I \ I', deficit η Z x + 192 * η ^ 2 * (I \ I').card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          rw [hmass]
          have : ((I \ I').card : ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
          gcongr
  have hM0 : 0 ≤ layerMass η τ Z j - layerMass η τ Z (j - 1) := sub_nonneg.2 (layerMass_mono hw (by omega))
  have hQ0 := strainSq_nonneg Z (Z \ I)
  have hlhs : ∑ p ∈ Z \ I, (8 + 2 / 3 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) - C * localSq Z G₁ 6 p) =
      8 * ((Z \ I).card : ℝ) + 2 / 3 * strainSum Z (Z \ I) - C * ∑ p ∈ Z \ I, localSq Z G₁ 6 p := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, strainSum]
    ring
  rw [hlhs] at hsum
  refine le_trans ?_ hsum
  set M := layerMass η τ Z j - layerMass η τ Z (j - 1)
  set Q := strainSq Z (Z \ I)
  set N : ℝ := (I.card : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h1 : C * ∑ p ∈ Z \ I, localSq Z G₁ 6 p ≤ C * 10 ^ 4 * (Q + (48 * Cw ^ 2 * τ * M + 192 * η ^ 2 * N)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hloc2.trans ?_) hCp.le
    rw [hsplit]
    linarith
  have h2 : C * 10 ^ 4 * (Q + (48 * Cw ^ 2 * τ * M + 192 * η ^ 2 * N)) ≤ C₆ * Q + C₆ * τ * M + C₆ * η ^ 2 * N := by
    have e1 : 0 ≤ C * 10 ^ 4 * (48 * Cw ^ 2 + 192) * Q := by positivity
    have e2 : 0 ≤ C * 10 ^ 4 * (1 + 192) * (τ * M) := by positivity
    have e3 : 0 ≤ C * 10 ^ 4 * (1 + 48 * Cw ^ 2) * (η ^ 2 * N) := by positivity
    rw [hC₆]
    nlinarith [e1, e2, e3]
  linarith

/-- Step 6: the volumes of the layer and of the core together. -/
theorem volume_combine {η τ C₅ C₆ ε K : ℝ} {j : ℕ} {Z : Finset E4} (hη0 : 0 < η) (hη1 : η ≤ 1) (hC₅ : 0 ≤ C₅) (hC₆ : 0 < C₆) (hτ0 : 0 < τ)
    (hw : ∀ p ∈ Z, 0 ≤ deficit η Z p) (hj2 : 2 ≤ j) (hε0 : 0 ≤ ε) (hε : (C₅ + C₆ * τ) * ε ≤ 1 / 24) (hK : η * ((8 * π ^ 2 + C₆) * K) ≤ τ / 24)
    (hcard : ((interfaceSites η τ 20 j Z).card : ℝ) ≤ K * (defectSites η τ Z).card)
    (hq : layerMass η τ Z (j + 1) - layerMass η τ Z (j - 1) ≤ ε * layerMass η τ Z (j - 1))
    (hb : τ * (defectSites η τ Z).card ≤ layerMass η τ Z (j - 1))
    (hlay : -(C₅ * (layerMass η τ Z (j + 1) - layerMass η τ Z (j - 1))) ≤
      ∑ p ∈ interfaceSites η τ 20 j Z, (localVolume (scaled η Z : Set E4) ((1 + η) • p) - 8 - 1 / 6 * deficit η Z p))
    (hcor : 8 * ((Z \ interfaceSites η τ 20 j Z).card : ℝ) + 2 / 3 * strainSum Z (Z \ interfaceSites η τ 20 j Z) -
              C₆ * strainSq Z (Z \ interfaceSites η τ 20 j Z) - C₆ * τ * (layerMass η τ Z j - layerMass η τ Z (j - 1)) -
              C₆ * η ^ 2 * (interfaceSites η τ 20 j Z).card ≤
            ∑ p ∈ Z \ interfaceSites η τ 20 j Z, localVolume (Z : Set E4) p) :
    τ / 12 * (defectSites η τ Z).card + 2 / 3 * strainSum Z (Z \ interfaceSites η τ 20 j Z) -
        C₆ * strainSq Z (Z \ interfaceSites η τ 20 j Z) ≤ unionVolume Z - 8 * Z.card := by
  have htot := sum_localVolume_le Z
  have hIZ : interfaceSites η τ 20 j Z ⊆ Z := interface_sub _ _ _ _
  have hm1 : layerMass η τ Z (j - 1) ≤ layerMass η τ Z j := layerMass_mono hw (by omega)
  have hm2 : layerMass η τ Z j ≤ layerMass η τ Z (j + 1) := layerMass_mono hw (by omega)
  have hWsum : layerMass η τ Z j = ∑ p ∈ interfaceSites η τ 20 j Z, deficit η Z p := rfl
  generalize hI : interfaceSites η τ 20 j Z = I at *
  rw [← Finset.sum_sdiff hIZ] at htot
  have hZc : (Z.card : ℝ) = (Z \ I).card + I.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hIZ).symm
  have hret : ∑ p ∈ I, (localVolume (scaled η Z : Set E4) ((1 + η) • p) - 8 * π ^ 2 * η) ≤ ∑ p ∈ I, localVolume (Z : Set E4) p :=
    Finset.sum_le_sum fun p _ => localVolume_return hη0 Z p
  have hWj : ∑ p ∈ I, (localVolume (scaled η Z : Set E4) ((1 + η) • p) - 8 - 1 / 6 * deficit η Z p) =
      ∑ p ∈ I, (localVolume (scaled η Z : Set E4) ((1 + η) • p) - 8 * π ^ 2 * η) + 8 * π ^ 2 * η * I.card - 8 * I.card -
        1 / 6 * layerMass η τ Z j := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hWsum, Finset.mul_sum]
    ring
  rw [hWj] at hlay
  have hb0 : (0 : ℝ) ≤ (defectSites η τ Z).card := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  rw [hZc]
  clear hWj hWsum hZc hw hI hIZ
  generalize layerMass η τ Z j = W at *
  generalize layerMass η τ Z (j - 1) = W' at *
  generalize layerMass η τ Z (j + 1) = W'' at *
  generalize ((defectSites η τ Z).card : ℝ) = b at *
  generalize (I.card : ℝ) = N at *
  generalize ((Z \ I).card : ℝ) = N' at *
  generalize ∑ p ∈ I, (localVolume (scaled η Z : Set E4) ((1 + η) • p) - 8 * π ^ 2 * η) = V1 at *
  generalize ∑ p ∈ I, localVolume (Z : Set E4) p = V2 at *
  generalize ∑ p ∈ Z \ I, localVolume (Z : Set E4) p = V3 at *
  generalize strainSum Z (Z \ I) = T at *
  generalize strainSq Z (Z \ I) = Q at *
  have hC₆τ : 0 ≤ C₆ * τ := by positivity
  have hW0 : 0 ≤ W := by nlinarith [mul_nonneg hτ0.le hb0]
  have hring : C₅ * (W'' - W') + C₆ * τ * (W - W') ≤ W / 24 := by
    have h1 : C₆ * τ * (W - W') ≤ C₆ * τ * (W'' - W') := mul_le_mul_of_nonneg_left (by linarith) hC₆τ
    have h2 : (C₅ + C₆ * τ) * (W'' - W') ≤ (C₅ + C₆ * τ) * (ε * W) :=
      mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hm1 hε0)) (by linarith)
    have h3 : (C₅ + C₆ * τ) * ε * W ≤ 1 / 24 * W := mul_le_mul_of_nonneg_right hε hW0
    linarith
  have hvol : 8 * π ^ 2 * η * N + C₆ * η ^ 2 * N ≤ τ * b / 24 := by
    have h1 : C₆ * η ^ 2 * N ≤ C₆ * η * N := by
      have : η ^ 2 ≤ η := by nlinarith
      gcongr
    have h2 : (8 * π ^ 2 + C₆) * η * N ≤ (8 * π ^ 2 + C₆) * η * (K * b) := by gcongr
    have h3 : η * ((8 * π ^ 2 + C₆) * K) * b ≤ τ / 24 * b := mul_le_mul_of_nonneg_right hK hb0
    linarith
  linarith

/-- Propositions 3.3 and 4.2: for every tolerance `u₀` of the contact strains there are `τ, J, η` such that for every separated set `Z`
some layer `j` gives a core with the local structure, strains at most `u₀`, and the volume bound. The layer distance is `L = 20`. -/
theorem global_volume (hLi : LiLocalCount) : ∃ h₀ C₀ C₆ : ℝ, 0 < h₀ ∧ 0 < C₀ ∧ 0 < C₆ ∧ ∀ u₀ : ℝ, 0 < u₀ →
    ∃ (τ : ℝ) (J : ℕ) (η : ℝ), 0 < τ ∧ 2 ≤ J ∧ (0 < η ∧ η < 1 / 10) ∧
      ∀ Z : Finset E4, (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) → ∃ j : ℕ, 2 ≤ j ∧ j ≤ J ∧
        ((interfaceSites η τ 20 j Z).card : ℝ) ≤ (J * 20 + 1) ^ 4 * (defectSites η τ Z).card ∧
        LocalCrystal h₀ C₀ (Z : Set E4) (↑(Z \ interfaceSites η τ 20 j Z) : Set E4) ∧
        (∀ p ∈ Z \ interfaceSites η τ 20 j Z, contactNeighbors η Z p = fnbrs Z p ∧
          (∀ q ∈ fnbrs Z p, |‖q - p‖ - 2| ≤ u₀) ∧ ∀ q ∈ Z, q ≠ p → q ∉ fnbrs Z p → 5 / 2 ≤ ‖q - p‖) ∧
        τ / 12 * (defectSites η τ Z).card + 2 / 3 * strainSum Z (Z \ interfaceSites η τ 20 j Z) -
            C₆ * strainSq Z (Z \ interfaceSites η τ 20 j Z) ≤ unionVolume Z - 8 * Z.card := by
  obtain ⟨τ₀, η₀, h₀, C₀, Cw, hτ₀, hη₀, hh₀, hC₀, hCw, hcrystal⟩ := local_crystal_steep hLi
  obtain ⟨τ₁, C₄, hτ₁, hC₄, hsite⟩ := site_lower h₀ C₀ Cw τ₀ hh₀ hC₀ hCw hτ₀
  obtain ⟨τ₂, η₂, C₆, hτ₂, hη₂, hC₆, hcore⟩ := core_volume h₀ C₀ Cw τ₀ hh₀ hC₀ hCw hτ₀
  refine ⟨h₀, C₀, C₆, hh₀, hC₀, hC₆, fun u₀ hu₀ => ?_⟩
  set τ : ℝ := min (min τ₀ τ₁) (min τ₂ (u₀ / (2 * Cw))) with hτ
  have hτ0 : 0 < τ := by positivity
  have hττ₀ : τ ≤ τ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hττ₁ : τ ≤ τ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hττ₂ : τ ≤ τ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hτu : Cw * τ ≤ u₀ / 2 := by
    have : τ ≤ u₀ / (2 * Cw) := (min_le_right _ _).trans (min_le_right _ _)
    calc Cw * τ ≤ Cw * (u₀ / (2 * Cw)) := by gcongr
      _ = u₀ / 2 := by field_simp
  set C₅ : ℝ := C₄ * (2 ^ 256 * 13 ^ 4) + C₆ * τ with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  set ε : ℝ := 1 / (24 * C₅) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨J, hJ, hquiet⟩ := quiet_layer ε τ hε0 hτ0
  set K : ℝ := (8 * π ^ 2 + C₆) * (J * 20 + 1) ^ 4 with hK
  have hK0 : 0 < K := by positivity
  set η : ℝ := min (min η₀ η₂) (min (u₀ / 4) (min (1 / 20) (τ / (24 * K)))) with hη
  have hη₀' := hη₀.1
  have hη0 : 0 < η := by positivity
  have hηη₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hηη₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hηu : η ≤ u₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη20 : η ≤ 1 / 20 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηK : η * K ≤ τ / 24 := by
    have h1 : η ≤ τ / (24 * K) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc η * K ≤ τ / (24 * K) * K := by gcongr
      _ = τ / 24 := by field_simp
  refine ⟨τ, J, η, hτ0, hJ, ⟨hη0, by linarith⟩, fun Z hsep => ?_⟩
  obtain ⟨hw, hLCZ, hLCY, hcon⟩ := hcrystal η hη0 hηη₀ Z hsep
  have hbound : ContactBound η τ₀ Cw Z := fun p hp hd => (hcon p hp hd).2.1
  obtain ⟨j, hj2, hjJ, hq, hb⟩ := hquiet η hη0 Z hsep hw
  have hcard : ((interfaceSites η τ 20 j Z).card : ℝ) ≤ (J * 20 + 1) ^ 4 * (defectSites η τ Z).card := by
    refine (interface_card hη0 τ j hsep).trans ?_
    have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
    gcongr
  have hgood : ∀ p ∈ Z \ interfaceSites η τ 20 j Z, p ∈ Z ∧ deficit η Z p < τ := by
    intro p hp
    obtain ⟨hpZ, hpI⟩ := Finset.mem_sdiff.1 hp
    refine ⟨hpZ, ?_⟩
    by_contra hlt
    exact hpI (defect_sub_interface η τ _ Z (Finset.mem_filter.2 ⟨hpZ, not_lt.1 hlt⟩))
  refine ⟨j, hj2, hjJ, hcard, hLCZ.mono fun p hp => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨hpZ, hd⟩ := hgood p (Finset.mem_coe.1 hp)
    exact ⟨hpZ, hd.trans_le hττ₀⟩
  · obtain ⟨hpZ, hd⟩ := hgood p hp
    obtain ⟨h1, h2, h3⟩ := hcon p hpZ (hd.trans_le hττ₀)
    refine ⟨h1, fun q hq => ?_, h3⟩
    have h4 := contact_square hη0 (by linarith) hCw (hw p hpZ) hd.le (h2 q hq).1 (h2 q hq).2
    have h5 : Cw * deficit η Z p ≤ Cw * τ := by gcongr
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2.1]
  · refine volume_combine hη0 (by linarith) (by positivity) hC₆ hτ0 hw hj2 hε0.le (le_of_eq ?_) (K := (J * 20 + 1) ^ 4) ?_ hcard hq hb
      (layer_volume hη0 hττ₁ hC₄ hsep hw (hsite η hη0 Z hsep hw hLCY hbound) hj2)
      (hcore η τ hη0 hηη₂ (by linarith) hτ0 hττ₂ Z hsep hw hLCZ hbound j hj2)
    · rw [← hC₅, hε]; field_simp
    · rw [← hK]; exact hηK

end D4Crystallization
