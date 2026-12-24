-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Core.LatticeDensity
public import D4Crystallization.Core.StabilityBasis
public import D4Crystallization.Paper.Statements

/-!
# Isometries and homotheties
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-! ## Points in balls -/

theorem ballCount_mono {Λ M : Set E4} {ρ σ : ℝ} (h : Λ ∩ Metric.ball 0 ρ ⊆ M ∩ Metric.ball 0 σ) :
    ballCount Λ ρ ≤ ballCount M σ :=
  ENat.toENNReal_le.2 (Set.encard_le_encard h)

theorem volume_ball_ofReal {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : E4) r) = ENNReal.ofReal (r ^ 4) * volume (Metric.ball (0 : E4) 1) := by
  rw [Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin]

theorem ball_ratio (c : ℝ) :
    Tendsto (fun ρ : ℝ => volume (Metric.ball (0 : E4) (ρ + c)) / volume (Metric.ball (0 : E4) ρ)) atTop (nhds 1) := by
  have h := ENNReal.tendsto_ofReal (shifted_ratio c)
  rw [ENNReal.ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (|c|)] with ρ hρ
  have h1 : 0 < ρ := (abs_nonneg c).trans_lt hρ
  have h2 : 0 ≤ ρ + c := by linarith [neg_abs_le c]
  rw [volume_ball_ofReal h1.le, volume_ball_ofReal h2,
    ENNReal.mul_div_mul_right _ _ (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_div_of_pos (by positivity)]

theorem shifted_density {Λ : Set E4} {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (h : Tendsto (fun ρ : ℝ => ballCount Λ ρ / volume (Metric.ball (0 : E4) ρ)) atTop (nhds L)) (c : ℝ) :
    Tendsto (fun ρ : ℝ => ballCount Λ (ρ + c) / volume (Metric.ball (0 : E4) ρ)) atTop (nhds L) := by
  have h1 := h.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  have h2 := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.one_ne_top) (ball_ratio c) (Or.inr hL)
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (|c|)] with ρ hρ
  have h3 : 0 < ρ + c := by linarith [neg_abs_le c]
  have h4 : volume (Metric.ball (0 : E4) (ρ + c)) ≠ 0 := (Metric.measure_ball_pos _ _ h3).ne'
  change ballCount Λ (ρ + c) / volume (Metric.ball (0 : E4) (ρ + c)) * _ = _
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    mul_comm (volume (Metric.ball (0 : E4) ρ))⁻¹ (volume (Metric.ball (0 : E4) (ρ + c))), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel h4 measure_ball_lt_top.ne, one_mul, mul_comm]

/-- A rigid motion does not change the density. -/
theorem density_isometry {Λ : Set E4} {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (h : Tendsto (fun ρ : ℝ => ballCount Λ ρ / volume (Metric.ball (0 : E4) ρ)) atTop (nhds L)) (f : E4 ≃ᵢ E4) :
    Tendsto (fun ρ : ℝ => ballCount (f '' Λ) ρ / volume (Metric.ball (0 : E4) ρ)) atTop (nhds L) := by
  set c : ℝ := ‖f.symm 0‖ with hc
  have hcount (ρ : ℝ) : ballCount (f '' Λ) ρ = ((Λ ∩ Metric.ball (f.symm 0) ρ).encard : ℝ≥0∞) := by
    rw [ballCount, ← Set.image_inter_preimage, f.preimage_ball, f.injective.encard_image]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (shifted_density hL h (-c)) (shifted_density hL h c) ?_ ?_
  · intro ρ
    change ballCount Λ (ρ + -c) / _ ≤ ballCount (f '' Λ) ρ / _
    rw [hcount]
    refine ENNReal.div_le_div_right (ENat.toENNReal_le.2 (Set.encard_le_encard ?_)) _
    refine Set.inter_subset_inter_right _ (Metric.ball_subset_ball' ?_)
    rw [dist_comm, dist_zero_right]
    linarith
  · intro ρ
    change ballCount (f '' Λ) ρ / _ ≤ ballCount Λ (ρ + c) / _
    rw [hcount]
    refine ENNReal.div_le_div_right (ENat.toENNReal_le.2 (Set.encard_le_encard ?_)) _
    refine Set.inter_subset_inter_right _ (Metric.ball_subset_ball' ?_)
    rw [dist_zero_right]

theorem density_H : Tendsto (fun ρ : ℝ => ballCount H ρ / volume (Metric.ball (0 : E4) ρ)) atTop (nhds (1 / 8)) := by
  have h := density_periodic _ H_periodic
  rw [cellVol_hBasis, Finset.card_singleton] at h
  have h1 : ENNReal.ofReal (((1 : ℕ) : ℝ) / (8 * 1 ^ 4)) = 1 / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rwa [h1] at h

/-! ## Rigid motions -/

theorem conjugate_smul (t : ℝ) (ht : 0 < t) (f : E4 ≃ᵢ E4) : ∃ g : E4 ≃ᵢ E4, ∀ x, g (t • x) = t • f x := by
  refine ⟨IsometryEquiv.mk' (fun x => t • f (t⁻¹ • x)) (fun x => t • f.symm (t⁻¹ • x)) ?_ ?_, ?_⟩
  · intro x
    simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, IsometryEquiv.apply_symm_apply, mul_inv_cancel₀ ht.ne']
  · refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_smul₀, f.dist_eq, dist_smul₀, ← mul_assoc, ← norm_mul, mul_inv_cancel₀ ht.ne', norm_one, one_mul]
  · intro x
    change t • f (t⁻¹ • t • x) = t • f x
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

theorem smul_image_isometry (t : ℝ) (ht : 0 < t) (f : E4 ≃ᵢ E4) (Λ₀ : Set E4) :
    ∃ g : E4 ≃ᵢ E4, (fun x : E4 => t • x) '' (f '' Λ₀) = g '' ((fun x : E4 => t • x) '' Λ₀) := by
  obtain ⟨g, hg⟩ := conjugate_smul t ht f
  refine ⟨g, ?_⟩
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => (hg x).symm

theorem isometry_image_smul (t : ℝ) (ht : 0 < t) (f : E4 ≃ᵢ E4) (Λ₀ : Set E4) :
    ∃ g : E4 ≃ᵢ E4, f '' ((fun x : E4 => t • x) '' Λ₀) = (fun x : E4 => t • x) '' (g '' Λ₀) := by
  obtain ⟨g, hg⟩ := conjugate_smul t⁻¹ (inv_pos.mpr ht) f
  refine ⟨g, ?_⟩
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun x _ => ?_
  have h := hg (t • x)
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h
  rw [h, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

theorem image_through (f g : E4 ≃ᵢ E4) (Λ₀ : Set E4) : g '' Λ₀ = (f.symm.trans g) '' (f '' Λ₀) := by
  rw [Set.image_image]
  exact Set.image_congr fun x _ => by simp

theorem smul_inv_smul_image {t : ℝ} (ht : t ≠ 0) (Λ : Set E4) :
    (fun x : E4 => t • x) '' ((fun x : E4 => t⁻¹ • x) '' Λ) = Λ := by
  rw [Set.image_image]
  simp only [smul_smul, mul_inv_cancel₀ ht, one_smul, Set.image_id']

/-! ## Densities and energies of `t Λ` -/

theorem mem_smul_image {t : ℝ} (ht : t ≠ 0) (Λ : Set E4) (x : E4) :
    t • x ∈ (fun x : E4 => t • x) '' Λ ↔ x ∈ Λ :=
  (smul_right_injective E4 ht).mem_set_image

theorem smul_mem_ball {t : ℝ} (ht : 0 < t) (x : E4) (ρ : ℝ) :
    t • x ∈ Metric.ball (0 : E4) ρ ↔ x ∈ Metric.ball (0 : E4) (ρ / t) := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht, lt_div_iff₀ ht, mul_comm]

theorem ballCount_smul {t : ℝ} (ht : 0 < t) (Λ : Set E4) (ρ : ℝ) :
    ballCount ((fun x : E4 => t • x) '' Λ) ρ = ballCount Λ (ρ / t) := by
  have h : (fun x : E4 => t • x) ⁻¹' Metric.ball (0 : E4) ρ = Metric.ball (0 : E4) (ρ / t) := by
    ext x
    exact smul_mem_ball ht x ρ
  rw [ballCount, ballCount, ← Set.image_inter_preimage, h, (smul_right_injective E4 ht.ne').encard_image]

theorem ballDensity_smul {t : ℝ} (ht : 0 < t) (Λ : Set E4) (ρ : ℝ) :
    ballCount ((fun x : E4 => t • x) '' Λ) ρ / volume (Metric.ball (0 : E4) ρ) =
      ballCount Λ (ρ / t) / volume (Metric.ball (0 : E4) (ρ / t)) * (ENNReal.ofReal (t ^ 4))⁻¹ := by
  have h : volume (Metric.ball (0 : E4) ρ) = ENNReal.ofReal (t ^ 4) * volume (Metric.ball (0 : E4) (ρ / t)) := by
    have h1 := Measure.addHaar_ball_mul_of_pos volume (0 : E4) ht (ρ / t)
    rwa [mul_div_cancel₀ ρ ht.ne', finrank_euclideanSpace_fin] at h1
  have hT0 : ENNReal.ofReal (t ^ 4) ≠ 0 := by simp [ht]
  generalize hv : volume (Metric.ball (0 : E4) (ρ / t)) = v at h
  rw [ballCount_smul ht, h, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hT0) (Or.inl ENNReal.ofReal_ne_top)]
  ring

theorem map_div_atTop {t : ℝ} (ht : 0 < t) : Filter.map (fun ρ : ℝ => ρ / t) atTop = atTop :=
  (OrderIso.divRight₀ t ht).map_atTop

theorem liminf_div {t : ℝ} (ht : 0 < t) (F : ℝ → ℝ≥0∞) : liminf (fun ρ : ℝ => F (ρ / t)) atTop = liminf F atTop := by
  conv_rhs => rw [← map_div_atTop ht]
  rfl

theorem limsup_div {t : ℝ} (ht : 0 < t) (F : ℝ → ℝ≥0∞) : limsup (fun ρ : ℝ => F (ρ / t)) atTop = limsup F atTop := by
  conv_rhs => rw [← map_div_atTop ht]
  rfl

theorem lowerDensity_smul {t : ℝ} (ht : 0 < t) (Λ : Set E4) :
    lowerDensity ((fun x : E4 => t • x) '' Λ) = lowerDensity Λ / ENNReal.ofReal (t ^ 4) := by
  have hT0 : ENNReal.ofReal (t ^ 4) ≠ 0 := by simp [ht]
  rw [lowerDensity]
  simp_rw [ballDensity_smul ht]
  rw [ENNReal.liminf_mul_const_of_ne_top (ENNReal.inv_ne_top.2 hT0),
    liminf_div ht fun ρ => ballCount Λ ρ / volume (Metric.ball (0 : E4) ρ), ENNReal.div_eq_inv_mul, lowerDensity,
    mul_comm]

theorem upperDensity_smul {t : ℝ} (ht : 0 < t) (Λ : Set E4) :
    upperDensity ((fun x : E4 => t • x) '' Λ) = upperDensity Λ / ENNReal.ofReal (t ^ 4) := by
  have hT0 : ENNReal.ofReal (t ^ 4) ≠ 0 := by simp [ht]
  rw [upperDensity]
  simp_rw [ballDensity_smul ht]
  rw [ENNReal.limsup_mul_const_of_ne_top (ENNReal.inv_ne_top.2 hT0),
    limsup_div ht fun ρ => ballCount Λ ρ / volume (Metric.ball (0 : E4) ρ), ENNReal.div_eq_inv_mul, upperDensity,
    mul_comm]

/-- The bijection `x ↦ t x`. -/
def smulEquiv (t : ℝ) (ht : 0 < t) : E4 ≃ E4 := (LinearEquiv.smulOfNeZero ℝ E4 t ht.ne').toEquiv

theorem smulEquiv_apply (t : ℝ) (ht : 0 < t) (x : E4) : smulEquiv t ht x = t • x := rfl

theorem norm_smul_sub {t : ℝ} (ht : 0 < t) (x y : E4) : ‖t • x - t • y‖ = t * ‖x - y‖ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]

theorem ballEnergy_smul (W : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (Λ : Set E4) (ρ : ℝ) :
    ballEnergy W ((fun x : E4 => t • x) '' Λ) ρ = ballEnergy (fun r => W (t * r)) Λ (ρ / t) := by
  rw [ballEnergy, ballEnergy, ballCount_smul ht]
  congr 1
  let e : {p : E4 × E4 // p.1 ∈ Λ ∩ Metric.ball 0 (ρ / t) ∧ p.2 ∈ Λ ∩ Metric.ball 0 (ρ / t) ∧ p.1 ≠ p.2} ≃
      {p : E4 × E4 // p.1 ∈ (fun x : E4 => t • x) '' Λ ∩ Metric.ball 0 ρ ∧
        p.2 ∈ (fun x : E4 => t • x) '' Λ ∩ Metric.ball 0 ρ ∧ p.1 ≠ p.2} :=
    ((smulEquiv t ht).prodCongr (smulEquiv t ht)).subtypeEquiv fun p => by
      change _ ↔ (t • p.1 ∈ _ ∧ t • p.1 ∈ _) ∧ (t • p.2 ∈ _ ∧ t • p.2 ∈ _) ∧ t • p.1 ≠ t • p.2
      rw [mem_smul_image ht.ne', mem_smul_image ht.ne', smul_mem_ball ht, smul_mem_ball ht,
        (smul_right_injective E4 ht.ne').ne_iff]
      rfl
  rw [← e.tsum_eq]
  refine tsum_congr fun p => ?_
  change ENNReal.ofReal (W ‖t • (p : E4 × E4).1 - t • (p : E4 × E4).2‖) = _
  rw [norm_smul_sub ht]

theorem lowerEnergy_smul (W : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (Λ : Set E4) :
    lowerEnergy W ((fun x : E4 => t • x) '' Λ) = lowerEnergy (fun r => W (t * r)) Λ := by
  rw [lowerEnergy]
  simp_rw [ballEnergy_smul W ht]
  exact liminf_div ht _

theorem upperEnergy_smul (W : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (Λ : Set E4) :
    upperEnergy W ((fun x : E4 => t • x) '' Λ) = upperEnergy (fun r => W (t * r)) Λ := by
  rw [upperEnergy]
  simp_rw [ballEnergy_smul W ht]
  exact limsup_div ht _

theorem locallyFinite_smul {Λ : Set E4} (h : LocallyFiniteSet Λ) {t : ℝ} (ht : 0 < t) :
    LocallyFiniteSet ((fun x : E4 => t • x) '' Λ) := by
  intro ρ
  refine ((h (ρ / t)).image fun x : E4 => t • x).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
  exact ⟨x, ⟨hx, (smul_mem_ball ht x ρ).1 hb⟩, rfl⟩

/-! ## Periodic sets and finite rearrangements -/

theorem siteSum_smul (W : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (Λ : Set E4) (x : E4) :
    (Summable (fun y : {y : E4 // y ∈ (fun x : E4 => t • x) '' Λ ∧ y ≠ t • x} => |W ‖(y : E4) - t • x‖|) ↔
      Summable fun y : {y : E4 // y ∈ Λ ∧ y ≠ x} => |W (t * ‖(y : E4) - x‖)|) ∧
    siteSum W ((fun x : E4 => t • x) '' Λ) (t • x) = siteSum (fun r => W (t * r)) Λ x := by
  let e : {y : E4 // y ∈ Λ ∧ y ≠ x} ≃ {y : E4 // y ∈ (fun x : E4 => t • x) '' Λ ∧ y ≠ t • x} :=
    (smulEquiv t ht).subtypeEquiv fun y => by
      change _ ↔ t • y ∈ _ ∧ t • y ≠ t • x
      rw [mem_smul_image ht.ne', (smul_right_injective E4 ht.ne').ne_iff]
  have he (y : {y : E4 // y ∈ Λ ∧ y ≠ x}) : ‖(e y : E4) - t • x‖ = t * ‖(y : E4) - x‖ := norm_smul_sub ht _ _
  constructor
  · rw [← e.summable_iff]
    refine summable_congr fun y => ?_
    change |W ‖(e y : E4) - t • x‖| = _
    rw [he]
  · rw [siteSum, siteSum, ← e.tsum_eq]
    exact tsum_congr fun y => by rw [he]

theorem pairEnergy_smul (W : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (X : Finset E4) :
    pairEnergy W (X.image fun x => t • x) = pairEnergy (fun r => W (t * r)) X := by
  have hinj := smul_right_injective E4 ht.ne'
  rw [pairEnergy, pairEnergy, Finset.sum_image fun x _ y _ h => hinj h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.image_erase hinj, Finset.sum_image fun x _ y _ h => hinj h]
  exact Finset.sum_congr rfl fun y _ => by rw [norm_smul_sub ht]

theorem finset_smul_back {t : ℝ} (ht : 0 < t) (A : Finset E4) :
    (A.image fun x : E4 => t⁻¹ • x).image (fun x : E4 => t • x) = A := by
  rw [Finset.image_image]
  ext x
  simp only [Finset.mem_image, Function.comp_apply, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, exists_eq_right]

theorem mem_span_smul {t : ℝ} (ht : 0 < t) (b : Module.Basis (Fin 4) ℝ E4) (x : E4) :
    t • x ∈ Submodule.span ℤ (Set.range (b.map (LinearEquiv.smulOfNeZero ℝ E4 t ht.ne'))) ↔
      x ∈ Submodule.span ℤ (Set.range b) := by
  let e : E4 ≃ₗ[ℤ] E4 := (LinearEquiv.smulOfNeZero ℝ E4 t ht.ne').restrictScalars ℤ
  have hr : Set.range (b.map (LinearEquiv.smulOfNeZero ℝ E4 t ht.ne')) = e '' Set.range b := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun i => ?_)
    rw [Module.Basis.map_apply]
    rfl
  have hs : Submodule.span ℤ (e '' Set.range b) = (Submodule.span ℤ (Set.range b)).map (e : E4 →ₗ[ℤ] E4) :=
    (Submodule.map_span (e : E4 →ₗ[ℤ] E4) (Set.range b)).symm
  rw [hr, hs]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h : y = x := smul_right_injective E4 ht.ne' hyx
    rwa [← h]
  · exact fun hx => ⟨x, hx, rfl⟩

/-- A periodic set and its energy under the homothety `x ↦ t x`. -/
theorem periodic_scale (W : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (Λ : Set E4) (b : Module.Basis (Fin 4) ℝ E4) (F : Finset E4)
    (h : IsPeriodicWith Λ b F) : ∃ b' : Module.Basis (Fin 4) ℝ E4,
      IsPeriodicWith ((fun x : E4 => t • x) '' Λ) b' (F.image fun x => t • x) ∧
        periodEnergy W ((fun x : E4 => t • x) '' Λ) (F.image fun x => t • x) = periodEnergy (fun r => W (t * r)) Λ F := by
  have hinj := smul_right_injective E4 ht.ne'
  refine ⟨b.map (LinearEquiv.smulOfNeZero ℝ E4 t ht.ne'), ⟨h.nonempty.image _, ?_, ?_⟩, ?_⟩
  · intro a ha a' ha' hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 ha'
    rw [← smul_sub, mem_span_smul ht b] at hd
    rw [h.distinct c hc c' hc' hd]
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [h.eq] at hy
      obtain ⟨a, ha, hd⟩ := hy
      exact ⟨t • a, Finset.mem_image_of_mem _ ha, by rw [← smul_sub, mem_span_smul ht b]; exact hd⟩
    · rintro ⟨a, ha, hd⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      have hx : t • t⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      refine ⟨t⁻¹ • x, ?_, hx⟩
      rw [← hx, ← smul_sub, mem_span_smul ht b] at hd
      rw [h.eq]
      exact ⟨c, hc, hd⟩
  · rw [periodEnergy, periodEnergy, Finset.card_image_of_injective _ hinj, Finset.sum_image fun x _ y _ h => hinj h]
    congr 1
    exact Finset.sum_congr rfl fun a _ => (siteSum_smul W ht Λ a).2

/-- (6.1), (6.2) with the density of `H`: the ground state property for a potential with the weak pressure inequality. -/
theorem ground_state_H (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hV : SteepClass η u0 K δ0 V) (hP : WeakPressure V) :
    IsGroundState V (1 / 8) (ENNReal.ofReal (Estar V)) H := by
  have hdens := theorem_1_3_1_of_weakPressure η u0 K δ0 V hV hP
  refine ⟨fun f => ?_, fun Λ hΛ => hdens Λ hΛ⟩
  have h := density_isometry (by simp) density_H f
  exact ⟨h.liminf_eq, h.limsup_eq, theorem_1_3_1_H_attains η u0 K δ0 V hV hP f⟩

/-- The first two properties of Theorem 1.3 under the homothety `x ↦ t x`. For stationary processes see `stationary_scale`. -/
theorem properties_scale (W : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (ρ E : ℝ≥0∞) (Λ₀ : Set E4) :
    (IsGroundState (fun r => W (t * r)) ρ E Λ₀ →
      IsGroundState W (ρ / ENNReal.ofReal (t ^ 4)) E ((fun x : E4 => t • x) '' Λ₀)) ∧
    (IsPeriodicallyUnique (fun r => W (t * r)) ρ E Λ₀ →
      IsPeriodicallyUnique W (ρ / ENNReal.ofReal (t ^ 4)) E ((fun x : E4 => t • x) '' Λ₀)) := by
  have hT0 : ENNReal.ofReal (t ^ 4) ≠ 0 := by simp [ht]
  have hTt : ENNReal.ofReal (t ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hti : 0 < t⁻¹ := inv_pos.mpr ht
  refine ⟨fun h => ⟨fun f => ?_, fun Λ hΛ => ?_⟩, fun h Λ hΛ hd hE => ?_⟩
  · obtain ⟨g, hg⟩ := isometry_image_smul t ht f Λ₀
    obtain ⟨h1, h2, h3, h4⟩ := h.1 g
    rw [hg, lowerDensity_smul ht, upperDensity_smul ht, lowerEnergy_smul W ht, upperEnergy_smul W ht, h1, h2, h3, h4]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := h.2 _ (locallyFinite_smul hΛ hti)
    rw [← smul_inv_smul_image ht.ne' Λ, lowerDensity_smul ht, upperDensity_smul ht, lowerEnergy_smul W ht,
      upperEnergy_smul W ht]
    have hcancel : ∀ a b : ℝ≥0∞, a / ENNReal.ofReal (t ^ 4) ≤ b / ENNReal.ofReal (t ^ 4) → a ≤ b := by
      intro a b hab
      have h3 := mul_le_mul_left hab (ENNReal.ofReal (t ^ 4))
      rwa [ENNReal.div_mul_cancel hT0 hTt, ENNReal.div_mul_cancel hT0 hTt] at h3
    exact ⟨fun h3 => h1 (hcancel _ _ h3), fun h3 => h2 (hcancel _ _ h3)⟩
  · obtain ⟨b, F, hbF⟩ := hΛ
    obtain ⟨b', hb', -⟩ := periodic_scale W t⁻¹ hti Λ b F hbF
    rw [← smul_inv_smul_image ht.ne' Λ, lowerDensity_smul ht] at hd
    rw [← smul_inv_smul_image ht.ne' Λ, lowerEnergy_smul W ht] at hE
    have hd' : lowerDensity ((fun x : E4 => t⁻¹ • x) '' Λ) = ρ := by
      have h3 := congrArg (· * ENNReal.ofReal (t ^ 4)) hd
      simpa only [ENNReal.div_mul_cancel hT0 hTt] using h3
    obtain ⟨f, hf⟩ := h _ ⟨b', _, hb'⟩ hd' hE
    obtain ⟨g, hg⟩ := smul_image_isometry t ht f Λ₀
    exact ⟨g, by rw [← hg, ← hf, smul_inv_smul_image ht.ne']⟩

/-- The three properties do not change if `Λ₀` is replaced by a rigid motion of it. -/
theorem properties_isometry (W : ℝ → ℝ) (f : E4 ≃ᵢ E4) (ρ E : ℝ≥0∞) (Λ₀ : Set E4) :
    (IsGroundState W ρ E Λ₀ → IsGroundState W ρ E (f '' Λ₀)) ∧
    (IsPeriodicallyUnique W ρ E Λ₀ → IsPeriodicallyUnique W ρ E (f '' Λ₀)) ∧
    (IsStationaryRigid W ρ E Λ₀ → IsStationaryRigid W ρ E (f '' Λ₀)) := by
  have hback : ∀ Λ : Set E4, (∃ g : E4 ≃ᵢ E4, Λ = g '' Λ₀) → ∃ g : E4 ≃ᵢ E4, Λ = g '' (f '' Λ₀) := by
    rintro Λ ⟨g, rfl⟩
    exact ⟨_, image_through f g Λ₀⟩
  refine ⟨fun h => ⟨fun g => ?_, h.2⟩, fun h Λ h1 h2 h3 => hback Λ (h Λ h1 h2 h3), fun h Ω _ μ _ Φ h1 h2 => ?_⟩
  · have hg : g '' (f '' Λ₀) = (f.trans g) '' Λ₀ := by
      rw [Set.image_image]
      rfl
    rw [hg]
    exact h.1 _
  · obtain ⟨h3, h4⟩ := h Ω μ Φ h1 h2
    exact ⟨h3, fun h5 => (h4 h5).mono fun ω hω => hback _ hω⟩

theorem stable_scale (W : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (Λ₀ : Set E4) (chem : ℝ)
    (h : StrictlyStable (fun r => W (t * r)) Λ₀ chem) : StrictlyStable W ((fun x : E4 => t • x) '' Λ₀) chem := by
  intro A B hA hB hne
  have hinj := smul_right_injective E4 ht.ne'
  obtain ⟨A', rfl⟩ : ∃ A' : Finset E4, A = A'.image fun x => t • x := ⟨_, (finset_smul_back ht A).symm⟩
  obtain ⟨B', rfl⟩ : ∃ B' : Finset E4, B = B'.image fun x => t • x := ⟨_, (finset_smul_back ht B).symm⟩
  have hA' : ∀ a ∈ A', a ∉ Λ₀ := fun a ha h1 => hA _ (Finset.mem_image_of_mem _ ha) ⟨a, h1, rfl⟩
  have hB' : ∀ b ∈ B', b ∈ Λ₀ := fun b hb => (mem_smul_image ht.ne' Λ₀ b).1 (hB _ (Finset.mem_image_of_mem _ hb))
  have hne' : (A' ∪ B').Nonempty := by
    rw [← Finset.image_union] at hne
    exact Finset.image_nonempty.1 hne
  obtain ⟨h1, h2⟩ := h A' B' hA' hB' hne'
  have hset : (fun x : E4 => t • x) '' Λ₀ \ ((B'.image fun x => t • x : Finset E4) : Set E4) =
      (fun x : E4 => t • x) '' (Λ₀ \ (B' : Set E4)) := by
    rw [Finset.coe_image, Set.image_diff hinj]
  constructor
  · intro x
    have hx : t • t⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have h3 := (siteSum_smul W ht (Λ₀ \ (B' : Set E4)) (t⁻¹ • x)).1.2 (h1 (t⁻¹ • x))
    rw [hx] at h3
    rw [hset]
    exact h3
  · have hen : energyChange W ((fun x : E4 => t • x) '' Λ₀) (A'.image fun x => t • x) (B'.image fun x => t • x) =
        energyChange (fun r => W (t * r)) Λ₀ A' B' := by
      rw [energyChange, energyChange, hset, pairEnergy_smul W ht, pairEnergy_smul W ht,
        Finset.sum_image fun x _ y _ h => hinj h, Finset.sum_image fun x _ y _ h => hinj h]
      simp only [(siteSum_smul W ht _ _).2]
    rw [hen, Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact h2

end D4Crystallization
