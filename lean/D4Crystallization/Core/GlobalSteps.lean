-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.MixedSector
public import D4Crystallization.Core.VoronoiLower
public import D4Crystallization.Core.Produce
public import D4Crystallization.Core.Patch
public import D4Crystallization.Core.ShellTools
public import D4Crystallization.Proofs.Homothety
public import D4Crystallization.Proofs.Interface

/-!
# Steps of the volume bound with interface
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-! ## The scaled packing -/

/-- The scaled packing `Y = (1 + η) Z`. -/
def scaled (η : ℝ) (Z : Finset E4) : Finset E4 := Z.image fun x => (1 + η) • x

theorem scaled_inj {η : ℝ} (hη : 0 < η) : Function.Injective fun x : E4 => (1 + η) • x :=
  smul_right_injective E4 (by linarith : (1 + η) ≠ 0)

theorem scaled_norm {η : ℝ} (hη : 0 < η) (a b : E4) : ‖(1 + η) • a - (1 + η) • b‖ = (1 + η) * ‖a - b‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by linarith)]

theorem scaled_mem {η : ℝ} (hη : 0 < η) {Z : Finset E4} {p : E4} : (1 + η) • p ∈ scaled η Z ↔ p ∈ Z := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := Finset.mem_image.1 h
    rwa [← scaled_inj hη he]
  · exact fun h => Finset.mem_image_of_mem _ h

theorem scaled_coe (η : ℝ) (Z : Finset E4) : (scaled η Z : Set E4) = (fun x : E4 => (1 + η) • x) '' (Z : Set E4) := by
  rw [scaled, Finset.coe_image]

theorem scaled_sep {η : ℝ} (hη : 0 < η) {Z : Finset E4} (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) :
    ∀ y ∈ scaled η Z, ∀ y' ∈ scaled η Z, y ≠ y' → 2 ≤ ‖y - y'‖ := by
  intro y hy y' hy' hne
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy'
  have h := hsep b hb a ha fun h => hne (by rw [h])
  rw [scaled_norm hη]
  rwa [div_le_iff₀ (by linarith), mul_comm] at h

theorem scaled_packing {η : ℝ} (hη : 0 < η) {Z : Finset E4} (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) :
    IsPacking (scaled η Z : Set E4) := by
  intro y hy y' hy' hne
  change 2 ≤ dist y y'
  rw [dist_eq_norm]
  exact scaled_sep hη hsep y (Finset.mem_coe.1 hy) y' (Finset.mem_coe.1 hy') hne

theorem near_card {η : ℝ} (hη : 0 < η) {Z : Finset E4} (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) (p : E4) (r : ℝ)
    (hr : 0 ≤ r) : ((Z.filter fun q => (1 + η) * ‖q - p‖ ≤ r).card : ℝ) ≤ (r + 1) ^ 4 := by
  refine le_trans ?_ (prop_3_3_packing_count_proof (scaled η Z) (scaled_sep hη hsep) ((1 + η) • p) r hr)
  have hsub : (Z.filter fun q => (1 + η) * ‖q - p‖ ≤ r).image (fun x : E4 => (1 + η) • x) ⊆
      (scaled η Z).filter fun q => ‖q - (1 + η) • p‖ ≤ r := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    have ha' := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ha'.1, by rw [scaled_norm hη]; exact ha'.2⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (scaled_inj hη)] at h
  exact_mod_cast h

theorem deficit_scaled {η : ℝ} (hη : 0 < η) (Z : Finset E4) (p : E4) :
    24 - ∑ q ∈ (scaled η Z).erase ((1 + η) • p), cubicWeight ‖q - (1 + η) • p‖ = deficit η Z p := by
  have h : (scaled η Z).erase ((1 + η) • p) = (Z.erase p).image fun x => (1 + η) • x := by
    rw [scaled, Finset.image_erase (scaled_inj hη)]
  rw [h, Finset.sum_image fun a _ b _ hab => scaled_inj hη hab, deficit]
  simp only [scaled_norm hη]

theorem cubicWeight_nonneg (d : ℝ) : 0 ≤ cubicWeight d := by
  rw [cubicWeight]
  have h : (2 : ℝ) ≤ √8 := Real.le_sqrt_of_sq_le (by norm_num)
  exact pow_nonneg (div_nonneg (le_max_left _ _) (by linarith)) 3

theorem deficit_le (η : ℝ) (Z : Finset E4) (p : E4) : deficit η Z p ≤ 24 := by
  rw [deficit]
  linarith [Finset.sum_nonneg fun q (_ : q ∈ Z.erase p) => cubicWeight_nonneg ((1 + η) * ‖q - p‖)]

/-! ## The interface layers -/

theorem defect_sub_interface (η τ : ℝ) (j : ℕ) (Z : Finset E4) : defectSites η τ Z ⊆ interfaceSites η τ 20 j Z := by
  intro d hd
  refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hd).1, d, hd, ?_⟩
  rw [sub_self, norm_zero, mul_zero]
  positivity

theorem interface_mono (η τ : ℝ) {j k : ℕ} (h : j ≤ k) (Z : Finset E4) : interfaceSites η τ 20 j Z ⊆ interfaceSites η τ 20 k Z := by
  intro p hp
  obtain ⟨hpZ, d, hd, hle⟩ := Finset.mem_filter.1 hp
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  exact Finset.mem_filter.2 ⟨hpZ, d, hd, by linarith⟩

theorem interface_near {η τ : ℝ} (hη : 0 < η) {j : ℕ} {Z : Finset E4} {p q : E4} (hp : p ∈ Z) (hq : q ∈ interfaceSites η τ 20 j Z)
    (h : (1 + η) * ‖p - q‖ ≤ 20) : p ∈ interfaceSites η τ 20 (j + 1) Z := by
  obtain ⟨-, d, hd, hle⟩ := Finset.mem_filter.1 hq
  refine Finset.mem_filter.2 ⟨hp, d, hd, ?_⟩
  have h1 : ‖p - d‖ ≤ ‖p - q‖ + ‖q - d‖ := by
    have : p - d = (p - q) + (q - d) := by abel
    rw [this]
    exact norm_add_le _ _
  push_cast
  nlinarith

theorem interface_card {η : ℝ} (hη : 0 < η) (τ : ℝ) (j : ℕ) {Z : Finset E4}
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) :
    ((interfaceSites η τ 20 j Z).card : ℝ) ≤ (j * 20 + 1) ^ 4 * (defectSites η τ Z).card := by
  have hsub : interfaceSites η τ 20 j Z ⊆ (defectSites η τ Z).biUnion fun d => Z.filter fun q => (1 + η) * ‖q - d‖ ≤ j * 20 := by
    intro p hp
    obtain ⟨hpZ, d, hd, hle⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_biUnion.2 ⟨d, hd, Finset.mem_filter.2 ⟨hpZ, hle⟩⟩
  calc ((interfaceSites η τ 20 j Z).card : ℝ) ≤ ∑ d ∈ defectSites η τ Z, ((Z.filter fun q => (1 + η) * ‖q - d‖ ≤ j * 20).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ defectSites η τ Z, ((j : ℝ) * 20 + 1) ^ 4 := Finset.sum_le_sum fun d _ => near_card hη hsep d _ (by positivity)
    _ = (j * 20 + 1) ^ 4 * (defectSites η τ Z).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The total deficit of the layer `I_j`. -/
def layerMass (η τ : ℝ) (Z : Finset E4) (j : ℕ) : ℝ := ∑ p ∈ interfaceSites η τ 20 j Z, deficit η Z p

theorem interface_sub (η τ : ℝ) (j : ℕ) (Z : Finset E4) : interfaceSites η τ 20 j Z ⊆ Z := Finset.filter_subset _ _

theorem layerMass_mono {η τ : ℝ} {Z : Finset E4} (hw : ∀ p ∈ Z, 0 ≤ deficit η Z p) : Monotone (layerMass η τ Z) := by
  intro j k h
  exact Finset.sum_le_sum_of_subset_of_nonneg (interface_mono η τ h Z) fun p hp _ => hw p (interface_sub _ _ _ _ hp)

/-- Step 1: there is a layer next to which the deficit is small. -/
theorem quiet_layer (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) : ∃ J : ℕ, 2 ≤ J ∧ ∀ η : ℝ, 0 < η → ∀ Z : Finset E4,
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) → (∀ p ∈ Z, 0 ≤ deficit η Z p) →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ J ∧ layerMass η τ Z (j + 1) - layerMass η τ Z (j - 1) ≤ ε * layerMass η τ Z (j - 1) ∧
        τ * (defectSites η τ Z).card ≤ layerMass η τ Z (j - 1) := by
  obtain ⟨J, hJ, hpig⟩ := prop_3_3_pigeonhole_proof ε τ 20 hε hτ (by norm_num)
  refine ⟨J, hJ, fun η hη Z hsep hw => ?_⟩
  have hD : ∀ j, τ * (defectSites η τ Z).card ≤ layerMass η τ Z j := by
    intro j
    calc τ * (defectSites η τ Z).card = ∑ _p ∈ defectSites η τ Z, τ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ defectSites η τ Z, deficit η Z p := Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2
      _ ≤ layerMass η τ Z j :=
        Finset.sum_le_sum_of_subset_of_nonneg (defect_sub_interface η τ j Z) fun p hp _ => hw p (interface_sub _ _ _ _ hp)
  rcases Nat.eq_zero_or_pos (defectSites η τ Z).card with h0 | hpos
  · have hempty : ∀ j, layerMass η τ Z j = 0 := by
      intro j
      have h1 := interface_card hη τ j hsep
      rw [h0] at h1
      have h2 : (interfaceSites η τ 20 j Z).card = 0 := by
        have h3 : ((interfaceSites η τ 20 j Z).card : ℝ) ≤ 0 := by simpa using h1
        exact_mod_cast le_antisymm h3 (Nat.cast_nonneg _)
      rw [layerMass, Finset.card_eq_zero.1 h2, Finset.sum_empty]
    exact ⟨2, le_rfl, hJ, by rw [hempty, hempty]; simp, hD _⟩
  · obtain ⟨j, hj2, hjJ, hle⟩ := hpig (defectSites η τ Z).card (by exact_mod_cast hpos) (layerMass η τ Z) (layerMass_mono hw) (hD 1) (by
      intro j _
      calc layerMass η τ Z j ≤ ∑ _p ∈ interfaceSites η τ 20 j Z, (24 : ℝ) := Finset.sum_le_sum fun p _ => deficit_le η Z p
        _ = 24 * (interfaceSites η τ 20 j Z).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 24 * ((j * 20 + 1) ^ 4 * (defectSites η τ Z).card) := by
          have := interface_card hη τ j hsep
          gcongr
        _ = 24 * ((j : ℝ) * 20 + 1) ^ 4 * (defectSites η τ Z).card := by ring)
    exact ⟨j, hj2, hjJ, hle, hD _⟩

/-! ## The volumes of the Voronoi cells -/

theorem voronoiCell_isClosed (Y : Set E4) (p : E4) : IsClosed (voronoiCell Y p) := by
  have : voronoiCell Y p = ⋂ q ∈ Y, {x | ‖x - p‖ ≤ ‖x - q‖} := by
    ext x
    simp [voronoiCell]
  rw [this]
  exact isClosed_biInter fun q _ => isClosed_le (by fun_prop) (by fun_prop)

theorem bisector_null {p q : E4} (h : p ≠ q) : volume {x : E4 | ‖x - p‖ = ‖x - q‖} = 0 := by
  have h1 : {x : E4 | ‖x - p‖ = ‖x - q‖} = (AffineSubspace.perpBisector p q : Set E4) := by
    ext x
    simp [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_eq_norm]
  rw [h1]
  refine Measure.addHaar_affineSubspace volume _ ?_
  rwa [Ne, AffineSubspace.perpBisector_eq_top]

theorem localVolume_nonneg (Y : Set E4) (p : E4) : 0 ≤ localVolume Y p := ENNReal.toReal_nonneg

theorem sum_localVolume_le (Z : Finset E4) : ∑ p ∈ Z, localVolume (Z : Set E4) p ≤ unionVolume Z := by
  set A : E4 → Set E4 := fun p => voronoiCell (Z : Set E4) p ∩ Metric.ball p (√2) with hA
  have hm : ∀ p, MeasurableSet (A p) := fun p => (voronoiCell_isClosed _ p).measurableSet.inter Metric.isOpen_ball.measurableSet
  have hfin : ∀ p, volume (A p) ≠ ⊤ := fun p => ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hdis : (Z : Set E4).Pairwise (Function.onFun (AEDisjoint volume) A) := by
    intro p hp q hq hne
    refine measure_mono_null ?_ (bisector_null hne)
    intro x hx
    exact le_antisymm (hx.1.1 q hq) (hx.2.1 p hp)
  have h1 : volume (⋃ p ∈ Z, A p) = ∑ p ∈ Z, volume (A p) :=
    measure_biUnion_finset₀ hdis fun p _ => (hm p).nullMeasurableSet
  have h2 : ∑ p ∈ Z, localVolume (Z : Set E4) p = (volume (⋃ p ∈ Z, A p)).toReal := by
    rw [h1, ENNReal.toReal_sum fun p _ => hfin p]
    rfl
  rw [h2, unionVolume]
  refine ENNReal.toReal_mono ?_ (measure_mono (Set.iUnion₂_mono fun p _ => Set.inter_subset_right))
  exact (measure_biUnion_lt_top Z.finite_toSet fun p _ => measure_ball_lt_top).ne

/-- Step 4: the local volumes in `Z` and in `Y`. -/
theorem localVolume_return {η : ℝ} (hη : 0 < η) (Z : Finset E4) (p : E4) :
    localVolume (scaled η Z : Set E4) ((1 + η) • p) - 8 * π ^ 2 * η ≤ localVolume (Z : Set E4) p := by
  have h := (eq_3_19_homothety_return_proof (scaled η Z : Set E4) η hη ((1 + η) • p)).2
  have hne : (1 + η) ≠ 0 := by linarith
  have h1 : (fun x : E4 => (1 + η)⁻¹ • x) '' (scaled η Z : Set E4) = Z := by
    rw [scaled_coe, Set.image_image]
    simp [smul_smul, inv_mul_cancel₀ hne]
  rwa [h1, smul_smul, inv_mul_cancel₀ hne, one_smul] at h

/-! ## Step 2: patches in the packing `Y` -/

/-- What the local crystal of the pressure track gives for the contacts: their lengths in `Y` are between `2` and `2 + C_w w_p`. -/
def ContactBound (η τ₀ Cw : ℝ) (Z : Finset E4) : Prop :=
  ∀ p ∈ Z, deficit η Z p < τ₀ → ∀ q ∈ fnbrs Z p, 2 ≤ (1 + η) * ‖q - p‖ ∧ (1 + η) * ‖q - p‖ ≤ 2 + Cw * deficit η Z p

/-- The sites within distance `12` of `p` in `Y`. -/
def nearSites (η : ℝ) (Z : Finset E4) (p : E4) : Finset E4 := Z.filter fun q => (1 + η) * ‖q - p‖ ≤ 12

theorem site_lower (h₀ C₀ Cw τ₀ : ℝ) (hh : 0 < h₀) (hC : 0 < C₀) (hCw : 0 < Cw) (hτ₀ : 0 < τ₀) : ∃ τ₁ C₄ : ℝ, 0 < τ₁ ∧ 0 < C₄ ∧
    ∀ η : ℝ, 0 < η → ∀ Z : Finset E4, (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) → (∀ p ∈ Z, 0 ≤ deficit η Z p) →
      LocalCrystal h₀ C₀ ((fun x : E4 => (1 + η) • x) '' (Z : Set E4)) ((fun x : E4 => (1 + η) • x) '' {p | p ∈ Z ∧ deficit η Z p < τ₀}) →
        ContactBound η τ₀ Cw Z → ∀ p ∈ Z, (∀ q ∈ nearSites η Z p, deficit η Z q < τ₁) →
          ∀ S : Finset E4, _root_.D4.Cell.legal (scaled η Z) S → (1 + η) • p ∈ S →
            -(C₄ * ∑ q ∈ nearSites η Z p, deficit η Z q) ≤ siteScore (scaled η Z) S ((1 + η) • p) := by
  obtain ⟨ρ1, C1, hρ1, hC1, hpatch⟩ := patch h₀ C₀ hh hC
  obtain ⟨ρ2, C2, hρ2, hC2, hcover⟩ := patch_cover h₀ C₀ hh hC
  obtain ⟨hm, Cm, hhm, hCm, hmixed⟩ := mixed_sector
  set K : ℝ := (C1 + C2) * 64 with hK
  have hK0 : 0 < K := by positivity
  set t : ℝ := min h₀ (min (ρ1 / 64) (min (ρ2 / 64) (hm / K))) with ht
  have ht0 : 0 < t := by positivity
  set τ₁ : ℝ := min τ₀ (t / (13 ^ 4 * Cw)) with hτ₁
  refine ⟨τ₁, Cm * (K * Cw), by positivity, by positivity, fun η hη Z hsep hw hLC hcon p hp hnear S hS hpS => ?_⟩
  set Y : Set E4 := (fun x : E4 => (1 + η) • x) '' (Z : Set E4) with hY
  set G : Set E4 := (fun x : E4 => (1 + η) • x) '' {p | p ∈ Z ∧ deficit η Z p < τ₀} with hG
  set μ : ℝ := ∑ q ∈ nearSites η Z p, deficit η Z q with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun q hq => hw q (Finset.mem_filter.1 hq).1
  have hμ1 : Cw * μ ≤ t := by
    have h1 : μ ≤ 13 ^ 4 * τ₁ := by
      calc μ ≤ ∑ _q ∈ nearSites η Z p, τ₁ := Finset.sum_le_sum fun q hq => (hnear q hq).le
        _ = (nearSites η Z p).card * τ₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 13 ^ 4 * τ₁ := by
          have h2 := near_card hη hsep p 12 (by norm_num)
          have h3 : ((nearSites η Z p).card : ℝ) ≤ 13 ^ 4 := h2.trans (by norm_num)
          have : 0 ≤ τ₁ := by positivity
          gcongr
    have h2 : τ₁ ≤ t / (13 ^ 4 * Cw) := min_le_right _ _
    calc Cw * μ ≤ Cw * (13 ^ 4 * (t / (13 ^ 4 * Cw))) := by gcongr; exact h1.trans (by gcongr)
      _ = t := by field_simp
  set h : ℝ := Cw * μ with hh'
  have hh0 : 0 ≤ h := by positivity
  have ht1 : t ≤ h₀ := min_le_left _ _
  have ht2 : t ≤ ρ1 / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : t ≤ ρ2 / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t ≤ hm / K := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcalm : CalmBall Y G ((1 + η) • p) 12 h := by
    rintro x ⟨a, ha, rfl⟩ hd
    have haZ : a ∈ Z := Finset.mem_coe.1 ha
    change ‖(1 + η) • a - (1 + η) • p‖ ≤ 12 at hd
    rw [scaled_norm hη] at hd
    have han : a ∈ nearSites η Z p := Finset.mem_filter.2 ⟨haZ, hd⟩
    have hda : deficit η Z a < τ₀ := (hnear a han).trans_le (min_le_left _ _)
    refine ⟨⟨a, ⟨haZ, hda⟩, rfl⟩, ?_⟩
    rintro q ⟨⟨b, hb, rfl⟩, hne, hlt⟩
    have hbZ : b ∈ Z := Finset.mem_coe.1 hb
    change ‖(1 + η) • b - (1 + η) • a‖ < 12 / 5 at hlt
    change |‖(1 + η) • b - (1 + η) • a‖ - 2| ≤ h
    rw [scaled_norm hη] at hlt ⊢
    have hba : b ∈ fnbrs Z a := by
      refine Finset.mem_filter.2 ⟨hbZ, fun he => hne (by rw [he]), ?_⟩
      nlinarith [norm_nonneg (b - a)]
    have h1 := hcon a haZ hda b hba
    have h2 : deficit η Z a ≤ μ := Finset.single_le_sum (f := fun q => deficit η Z q) (fun q hq => hw q (Finset.mem_filter.1 hq).1) han
    have h3 : Cw * deficit η Z a ≤ h := mul_le_mul_of_nonneg_left h2 hCw.le
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hpY : (1 + η) • p ∈ Y := ⟨p, Finset.mem_coe.2 hp, rfl⟩
  have hpG : (1 + η) • p ∈ G := (hcalm _ hpY (by simp)).1
  obtain ⟨O, hO⟩ := hLC.frame _ hpG h hh0 (hμ1.trans ht1) fun x hx hd => hcalm x hx (by linarith)
  have hcalm' : CalmBall Y G ((1 + η) • p) (8 + 4) h := by norm_num; exact hcalm
  have hK1 : C1 * 8 ^ 2 * h ≤ K * h := by rw [hK]; nlinarith [mul_nonneg hC2.le hh0]
  have hK2 : C2 * 8 ^ 2 * h ≤ K * h := by rw [hK]; nlinarith [mul_nonneg hC1.le hh0]
  have hfin := hmixed (scaled η Z) (scaled_packing hη hsep) ((1 + η) • p) ((scaled_mem hη).2 hp) (K * h) (by positivity) (by
      calc K * h ≤ K * (hm / K) := by gcongr; exact hμ1.trans ht4
        _ = hm := by field_simp) O (by
      intro v hv hn
      obtain ⟨z, hz, hd, -⟩ := hpatch Y G hLC _ hpY 8 h (by norm_num) hh0 (by linarith) hcalm' O hO v hv (by linarith)
      exact ⟨z, by rw [← Finset.mem_coe, scaled_coe]; exact hz, hd.trans hK1⟩) (by
      intro q hq hn
      rw [← Finset.mem_coe, scaled_coe] at hq
      obtain ⟨v, hv, -, hd⟩ := hcover Y G hLC _ hpY 8 h (by norm_num) hh0 (by linarith) hcalm' O hO q hq (by linarith)
      exact ⟨v, hv, hd.trans hK2⟩) S hS hpS
  refine le_trans (le_of_eq ?_) hfin
  rw [hh']
  ring

/-! ## Step 3: the interface in `Y` -/

theorem legal_dist {X S : Finset E4} (hS : _root_.D4.Cell.legal X S) {p q : E4} (hp : p ∈ S) (hq : q ∈ S) : ‖q - p‖ ≤ 3 := by
  obtain ⟨-, -, x, r, hr, hd⟩ := hS
  have h1 : dist q p ≤ dist x q + dist x p := by
    rw [dist_comm x q]
    exact dist_triangle _ _ _
  rw [hd p hp, hd q hq] at h1
  rw [← dist_eq_norm]
  have h2 : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

theorem labels_card {Y : Finset E4} (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 ≤ ‖y - y'‖) (p : E4) :
    ((((_root_.D4.Cell.labels Y).filter fun S => p ∈ S).card : ℕ) : ℝ) ≤ 2 ^ 256 := by
  have hsub : ((_root_.D4.Cell.labels Y).filter fun S => p ∈ S) ⊆ (Y.filter fun q => ‖q - p‖ ≤ 3).powerset := by
    intro S hS
    obtain ⟨hS, hp⟩ := Finset.mem_filter.1 hS
    have hl := _root_.D4.Cell.mem_labels.1 hS
    refine Finset.mem_powerset.2 fun q hq => Finset.mem_filter.2 ⟨hl.1 hq, legal_dist hl hp hq⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_powerset] at h1
  have h2 : (Y.filter fun q => ‖q - p‖ ≤ 3).card ≤ 256 := by
    have h3 := prop_3_3_packing_count_proof Y hY p 3 (by norm_num)
    have h4 : ((3 : ℝ) + 1) ^ 4 = 256 := by norm_num
    rw [h4] at h3
    exact_mod_cast h3
  have h5 : ((_root_.D4.Cell.labels Y).filter fun S => p ∈ S).card ≤ 2 ^ 256 := h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  exact_mod_cast h5

/-- The deficits near `p` in the ring between two layers. -/
def ringMass (η : ℝ) (Z B : Finset E4) (p : E4) : ℝ := ∑ x ∈ B.filter (fun x => (1 + η) * ‖x - p‖ ≤ 12), deficit η Z x

theorem ringMass_nonneg {η : ℝ} {Z B : Finset E4} (hB : B ⊆ Z) (hw : ∀ p ∈ Z, 0 ≤ deficit η Z p) (p : E4) : 0 ≤ ringMass η Z B p :=
  Finset.sum_nonneg fun x hx => hw x (hB (Finset.mem_filter.1 hx).1)

theorem sum_ringMass_le {η : ℝ} (hη : 0 < η) {Z B A : Finset E4} (hB : B ⊆ Z) (hA : A ⊆ Z) (hw : ∀ p ∈ Z, 0 ≤ deficit η Z p)
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) :
    ∑ p ∈ A, ringMass η Z B p ≤ 13 ^ 4 * ∑ x ∈ B, deficit η Z x := by
  calc ∑ p ∈ A, ringMass η Z B p ≤ ∑ p ∈ Z, ringMass η Z B p :=
        Finset.sum_le_sum_of_subset_of_nonneg hA fun p _ _ => ringMass_nonneg hB hw p
    _ = ∑ x ∈ B, ∑ p ∈ Z.filter (fun p => (1 + η) * ‖p - x‖ ≤ 12), deficit η Z x := by
      simp only [ringMass, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
      rw [norm_sub_rev]
    _ ≤ ∑ x ∈ B, 13 ^ 4 * deficit η Z x := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((near_card hη hsep x 12 (by norm_num)).trans (by norm_num)) (hw x (hB hx))
    _ = 13 ^ 4 * ∑ x ∈ B, deficit η Z x := by rw [Finset.mul_sum]

/-- One sector: its site scores in the layer `I_j` are at least minus the deficits of the ring. -/
theorem sector_in_layer {η τ τ₁ C₄ : ℝ} (hη : 0 < η) (hτ : τ ≤ τ₁) (hC₄ : 0 < C₄) {Z : Finset E4}
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) (hw : ∀ p ∈ Z, 0 ≤ deficit η Z p)
    (hsite : ∀ p ∈ Z, (∀ q ∈ nearSites η Z p, deficit η Z q < τ₁) → ∀ S : Finset E4, _root_.D4.Cell.legal (scaled η Z) S → (1 + η) • p ∈ S →
      -(C₄ * ∑ q ∈ nearSites η Z p, deficit η Z q) ≤ siteScore (scaled η Z) S ((1 + η) • p))
    {j : ℕ} (hj : 2 ≤ j) {S : Finset E4} (hS : _root_.D4.Cell.legal (scaled η Z) S) :
    -(C₄ * ∑ p ∈ (interfaceSites η τ 20 j Z).filter (fun p => (1 + η) • p ∈ S),
        ringMass η Z (interfaceSites η τ 20 (j + 1) Z \ interfaceSites η τ 20 (j - 1) Z) p) ≤
      ∑ p ∈ (interfaceSites η τ 20 j Z).filter (fun p => (1 + η) • p ∈ S), siteScore (scaled η Z) S ((1 + η) • p) := by
  set I := interfaceSites η τ 20 j Z with hI
  set B := interfaceSites η τ 20 (j + 1) Z \ interfaceSites η τ 20 (j - 1) Z with hB
  have hBZ : B ⊆ Z := Finset.sdiff_subset.trans (interface_sub _ _ _ _)
  by_cases hall : ∀ y ∈ S, ∃ p ∈ I, (1 + η) • p = y
  · have h1 : ∑ p ∈ I.filter (fun p => (1 + η) • p ∈ S), siteScore (scaled η Z) S ((1 + η) • p) = ∑ y ∈ S, siteScore (scaled η Z) S y := by
      have h2 : S = (I.filter fun p => (1 + η) • p ∈ S).image fun x => (1 + η) • x := by
        ext y
        constructor
        · intro hy
          obtain ⟨p, hp, rfl⟩ := hall y hy
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hy⟩)
        · intro hy
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
          exact (Finset.mem_filter.1 hp).2
      conv_rhs => rw [show ∑ y ∈ S, siteScore (scaled η Z) S y =
        ∑ y ∈ (I.filter fun p => (1 + η) • p ∈ S).image (fun x => (1 + η) • x), siteScore (scaled η Z) S y from Finset.sum_congr h2 fun _ _ => rfl]
      rw [Finset.sum_image fun a _ b _ hab => scaled_inj hη hab]
    rw [h1]
    refine le_trans ?_ (siteScore_sum_nonneg (scaled η Z) (scaled_packing hη hsep) S hS)
    rw [neg_nonpos]
    exact mul_nonneg hC₄.le (Finset.sum_nonneg fun p _ => ringMass_nonneg hBZ hw p)
  · push Not at hall
    obtain ⟨y, hyS, hy⟩ := hall
    obtain ⟨q, hqZ, rfl⟩ := Finset.mem_image.1 (hS.1 hyS)
    have hqI : q ∉ I := fun h => hy q h rfl
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpI, hpS⟩ := Finset.mem_filter.1 hp
    have hpZ := interface_sub _ _ _ _ hpI
    have hpq : (1 + η) * ‖q - p‖ ≤ 3 := by
      rw [← scaled_norm hη]
      exact legal_dist hS hpS hyS
    have hring : ∀ x ∈ nearSites η Z p, x ∈ B := by
      intro x hx
      obtain ⟨hxZ, hxd⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_sdiff.2 ⟨interface_near hη hxZ hpI (by linarith), fun hxI => hqI ?_⟩
      have h2 : ‖q - x‖ ≤ ‖q - p‖ + ‖x - p‖ := by
        have : q - x = (q - p) - (x - p) := by abel
        rw [this]
        exact norm_sub_le _ _
      have h3 := interface_near hη hqZ hxI (by nlinarith)
      rwa [Nat.sub_add_cancel (by omega)] at h3
    have heq : nearSites η Z p = B.filter fun x => (1 + η) * ‖x - p‖ ≤ 12 := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_filter.2 ⟨hring x hx, (Finset.mem_filter.1 hx).2⟩
      · intro hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hBZ h1, h2⟩
    have h4 := hsite p hpZ (by
      intro x hx
      have hxB := hring x hx
      by_contra hlt
      have hxD : x ∈ defectSites η τ Z := Finset.mem_filter.2 ⟨hBZ hxB, hτ.trans (not_lt.1 hlt)⟩
      exact (Finset.mem_sdiff.1 hxB).2 (defect_sub_interface η τ _ Z hxD)) S hS hpS
    rwa [heq] at h4

/-- Step 3: the volumes of the layer `I_j` in the packing `Y`. -/
theorem layer_volume {η τ τ₁ C₄ : ℝ} (hη : 0 < η) (hτ : τ ≤ τ₁) (hC₄ : 0 < C₄) {Z : Finset E4}
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) (hw : ∀ p ∈ Z, 0 ≤ deficit η Z p)
    (hsite : ∀ p ∈ Z, (∀ q ∈ nearSites η Z p, deficit η Z q < τ₁) → ∀ S : Finset E4, _root_.D4.Cell.legal (scaled η Z) S → (1 + η) • p ∈ S →
      -(C₄ * ∑ q ∈ nearSites η Z p, deficit η Z q) ≤ siteScore (scaled η Z) S ((1 + η) • p))
    {j : ℕ} (hj : 2 ≤ j) :
    -(C₄ * (2 ^ 256 * 13 ^ 4) * (layerMass η τ Z (j + 1) - layerMass η τ Z (j - 1))) ≤
      ∑ p ∈ interfaceSites η τ 20 j Z, (localVolume (scaled η Z : Set E4) ((1 + η) • p) - 8 - 1 / 6 * deficit η Z p) := by
  set I := interfaceSites η τ 20 j Z with hI
  set B := interfaceSites η τ 20 (j + 1) Z \ interfaceSites η τ 20 (j - 1) Z with hB
  have hBZ : B ⊆ Z := Finset.sdiff_subset.trans (interface_sub _ _ _ _)
  have hIZ : I ⊆ Z := interface_sub _ _ _ _
  set Lab := _root_.D4.Cell.labels (scaled η Z) with hLab
  have hmass : layerMass η τ Z (j + 1) - layerMass η τ Z (j - 1) = ∑ x ∈ B, deficit η Z x := by
    have := Finset.sum_sdiff (f := fun x => deficit η Z x) (interface_mono η τ (show j - 1 ≤ j + 1 by omega) Z)
    rw [layerMass, layerMass, ← this]
    ring
  have h1 : ∑ p ∈ I, ∑ S ∈ Lab.filter (fun S => (1 + η) • p ∈ S), siteScore (scaled η Z) S ((1 + η) • p) ≤
      ∑ p ∈ I, (localVolume (scaled η Z : Set E4) ((1 + η) • p) - 8 - 1 / 6 * deficit η Z p) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have h2 := siteScore_site_sum (scaled η Z) (scaled_packing hη hsep) ((1 + η) • p) ((scaled_mem hη).2 (hIZ hp))
    rwa [deficit_scaled hη] at h2
  refine le_trans ?_ h1
  have hswap : ∀ f : E4 → Finset E4 → ℝ, ∑ p ∈ I, ∑ S ∈ Lab.filter (fun S => (1 + η) • p ∈ S), f p S =
      ∑ S ∈ Lab, ∑ p ∈ I.filter (fun p => (1 + η) • p ∈ S), f p S := by
    intro f
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap fun p S => siteScore (scaled η Z) S ((1 + η) • p)]
  have h3 : ∑ S ∈ Lab, -(C₄ * ∑ p ∈ I.filter (fun p => (1 + η) • p ∈ S), ringMass η Z B p) ≤
      ∑ S ∈ Lab, ∑ p ∈ I.filter (fun p => (1 + η) • p ∈ S), siteScore (scaled η Z) S ((1 + η) • p) :=
    Finset.sum_le_sum fun S hS => sector_in_layer hη hτ hC₄ hsep hw hsite hj (_root_.D4.Cell.mem_labels.1 hS)
  refine le_trans ?_ h3
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← hswap fun p _ => ringMass η Z B p, neg_le_neg_iff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₄.le
  calc ∑ p ∈ I, ∑ _S ∈ Lab.filter (fun S => (1 + η) • p ∈ S), ringMass η Z B p ≤ ∑ p ∈ I, 2 ^ 256 * ringMass η Z B p := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (labels_card (scaled_sep hη hsep) _) (ringMass_nonneg hBZ hw p)
    _ = 2 ^ 256 * ∑ p ∈ I, ringMass η Z B p := by rw [Finset.mul_sum]
    _ ≤ 2 ^ 256 * (13 ^ 4 * ∑ x ∈ B, deficit η Z x) :=
        mul_le_mul_of_nonneg_left (sum_ringMass_le hη hBZ hIZ hw hsep) (by positivity)
    _ = 2 ^ 256 * 13 ^ 4 * (layerMass η τ Z (j + 1) - layerMass η τ Z (j - 1)) := by rw [hmass]; ring

end D4Crystallization
