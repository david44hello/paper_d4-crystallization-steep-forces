-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.StationaryRigidity_Limit
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Stationary processes under a homothety

The expected sum of a translation-invariant function over the points in a Borel set `B` is a multiple of the volume of `B`.
So the intensity and the Palm energy of a scaled process follow from those of the process.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical

/-! ## The set `u Λ` -/

theorem pointCount_smul {u : ℝ} (hu : u ≠ 0) (Λ B : Set E4) :
    pointCount ((fun x : E4 => u • x) '' Λ) B = pointCount Λ ((fun x : E4 => u • x) ⁻¹' B) := by
  rw [pointCount, pointCount, ← Set.image_inter_preimage, (smul_right_injective E4 hu).encard_image]

theorem LocallyFiniteSet.image_smul {Λ : Set E4} (h : LocallyFiniteSet Λ) {u : ℝ} (hu : 0 < u) :
    LocallyFiniteSet ((fun x : E4 => u • x) '' Λ) := by
  intro ρ
  refine ((h (u⁻¹ * ρ)).image fun x : E4 => u • x).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hu] at hb
  rw [mem_ball_zero_iff, ← div_eq_inv_mul, lt_div_iff₀ hu, mul_comm]
  exact hb

theorem image_add_smul {u : ℝ} (hu : u ≠ 0) (Λ : Set E4) (t : E4) :
    (fun x => x + t) '' ((fun x : E4 => u • x) '' Λ) =
      (fun x : E4 => u • x) '' ((fun x => x + u⁻¹ • t) '' Λ) := by
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [smul_add, smul_smul, mul_inv_cancel₀ hu, one_smul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Ω → Set E4}

theorem IsStationaryProcess.smul (h : IsStationaryProcess μ Φ) {u : ℝ} (hu : 0 < u) :
    IsStationaryProcess μ fun ω => (fun x : E4 => u • x) '' Φ ω where
  locallyFinite ω := (h.locallyFinite ω).image_smul hu
  measurable_count B hB := by
    simp_rw [pointCount_smul hu.ne']
    exact h.measurable_count _ (measurable_const_smul u hB)
  stationary t n B hB := by
    simp_rw [image_add_smul hu.ne', pointCount_smul hu.ne']
    exact h.stationary (u⁻¹ • t) n _ fun i => measurable_const_smul u (hB i)

/-! ## The expected sum over the points in a set is a multiple of the volume -/

theorem volume_unitCell : volume (unitCell : Set E4) = 1 := by
  have hset : (unitCell : Set E4) = (@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹' Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1 := by
    ext x
    simp [unitCell]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

theorem siteTotal_empty (g : Measure E4 × E4 → ℝ≥0∞) (Λ : Set E4) : siteTotal g ∅ Λ = 0 := by
  rw [siteTotal, Measure.restrict_empty, lintegral_zero_measure]

/-- The measure `B ↦ E ∑_{x ∈ Φ ∩ B} g(Φ, x)`. -/
def campbell (h : IsStationaryProcess μ Φ) {g : Measure E4 × E4 → ℝ≥0∞} (hg : Measurable g) : Measure E4 :=
  Measure.ofMeasurable (fun B _ => ∫⁻ ω, siteTotal g B (Φ ω) ∂μ)
    (by simp_rw [siteTotal_empty, lintegral_zero])
    (by
      intro B hB hd
      rw [← lintegral_tsum fun i => (h.measurable_siteTotal hg (hB i)).aemeasurable]
      exact lintegral_congr fun ω => lintegral_iUnion hB hd _)

theorem campbell_apply (h : IsStationaryProcess μ Φ) {g : Measure E4 × E4 → ℝ≥0∞} (hg : Measurable g) {B : Set E4}
    (hB : MeasurableSet B) : campbell h hg B = ∫⁻ ω, siteTotal g B (Φ ω) ∂μ :=
  Measure.ofMeasurable_apply B hB

theorem campbell_eq [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ) {g : Measure E4 × E4 → ℝ≥0∞} (hg : Measurable g)
    (he : Equivariant g) (hfin : ∫⁻ ω, siteTotal g unitCell (Φ ω) ∂μ ≠ ⊤) {B : Set E4} (hB : MeasurableSet B) :
    ∫⁻ ω, siteTotal g B (Φ ω) ∂μ = (∫⁻ ω, siteTotal g unitCell (Φ ω) ∂μ) * volume B := by
  have hinv : (campbell h hg).IsAddLeftInvariant := by
    refine ⟨fun t => Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply (measurable_const_add t) hB, campbell_apply h hg hB,
      campbell_apply h hg (measurable_const_add t hB), h.lintegral_siteTotal hg he hB t]
    simp_rw [add_comm t]
  have hcomp : IsFiniteMeasureOnCompacts (campbell h hg) := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hsub : K ⊆ box n := by
      intro x hx i
      have h1 := mem_ball_zero_iff.mp (hr hx)
      have h2 := abs_le.mp (coord_abs_le x i)
      constructor <;> linarith [h2.1, h2.2]
    refine (measure_mono hsub).trans_lt ?_
    rw [campbell_apply h hg (measurableSet_box n), h.lintegral_box hg he n]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by simp) (by simp))) hfin.lt_top
  have hhaar := Measure.isAddLeftInvariant_eq_smul (campbell h hg) (volume : Measure E4)
  have hcell : ∫⁻ ω, siteTotal g unitCell (Φ ω) ∂μ =
      (Measure.addHaarScalarFactor (campbell h hg) (volume : Measure E4) : ℝ≥0∞) := by
    rw [← campbell_apply h hg measurableSet_unitCell]
    conv_lhs => rw [hhaar]
    rw [Measure.smul_apply, volume_unitCell]
    simp
  rw [hcell, ← campbell_apply h hg hB]
  conv_lhs => rw [hhaar]
  rfl

/-! ## The cube of side `t` -/

theorem preimage_unitCell_volume {t : ℝ} (ht : 0 < t) :
    volume ((fun x : E4 => t⁻¹ • x) ⁻¹' unitCell) = ENNReal.ofReal (t ^ 4) := by
  rw [Measure.addHaar_preimage_smul volume (inv_ne_zero ht.ne'), volume_unitCell, mul_one]
  congr 1
  simp [abs_of_pos ht]

theorem siteTotal_energyAt (W : ℝ → ℝ) {Λ B : Set E4} (hΛ : LocallyFiniteSet Λ) (hB : MeasurableSet B) :
    siteTotal (energyAt W) B Λ =
      ∑' x : ↥(Λ ∩ B), ∑' y : {y : E4 // y ∈ Λ ∧ y ≠ x}, ENNReal.ofReal (W ‖(y : E4) - x‖) := by
  rw [siteTotal, setLIntegral_countOn _ hΛ.measurableSet hB]
  exact tsum_congr fun x => energyAt_countOn W hΛ x

theorem tsum_image_smul {u : ℝ} (hu : u ≠ 0) (S : Set E4) (F : E4 → ℝ≥0∞) :
    ∑' x : ↥((fun x : E4 => u • x) '' S), F x = ∑' x : S, F (u • (x : E4)) :=
  ((Equiv.Set.image _ S (smul_right_injective E4 hu)).tsum_eq fun x => F x).symm

/-- The energies of the sites of `t⁻¹ Λ` for the potential `W(t ·)`. -/
theorem siteTotal_energyAt_smul (W : ℝ → ℝ) {t : ℝ} (ht : 0 < t) {Λ B : Set E4} (hΛ : LocallyFiniteSet Λ)
    (hB : MeasurableSet B) :
    siteTotal (energyAt fun r => W (t * r)) B ((fun x : E4 => t⁻¹ • x) '' Λ) =
      siteTotal (energyAt W) ((fun x : E4 => t⁻¹ • x) ⁻¹' B) Λ := by
  have hti : t⁻¹ ≠ 0 := inv_ne_zero ht.ne'
  rw [siteTotal_energyAt _ (hΛ.image_smul (inv_pos.mpr ht)) hB, siteTotal_energyAt _ hΛ (measurable_const_smul t⁻¹ hB),
    ← Set.image_inter_preimage,
    tsum_image_smul hti _ fun x => ∑' y : {y : E4 // y ∈ (fun x : E4 => t⁻¹ • x) '' Λ ∧ y ≠ x},
      ENNReal.ofReal (W (t * ‖(y : E4) - x‖))]
  refine tsum_congr fun x => ?_
  have hset : {y : E4 | y ∈ (fun x : E4 => t⁻¹ • x) '' Λ ∧ y ≠ t⁻¹ • (x : E4)} =
      (fun x : E4 => t⁻¹ • x) '' {y : E4 | y ∈ Λ ∧ y ≠ x} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      exact ⟨z, ⟨hz, fun h => hne (by rw [h])⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h => hne (smul_right_injective E4 hti h)⟩
  have h1 := tsum_congr_set_coe (fun y : E4 => ENNReal.ofReal (W (t * ‖y - t⁻¹ • (x : E4)‖))) hset
  refine h1.trans ((tsum_image_smul hti _ fun y => ENNReal.ofReal (W (t * ‖y - t⁻¹ • (x : E4)‖))).trans ?_)
  refine tsum_congr fun y => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_inv_cancel_left₀ ht.ne']

/-- Theorem 1.3 (3) under the homothety `x ↦ t x`. -/
theorem stationary_scale (W : ℝ → ℝ) (hW : ContinuousOn W (Set.Ioi 0)) (t : ℝ) (ht : 0 < t) (ρ E : ℝ≥0∞) (hρ : ρ ≠ ⊤)
    (hE : E ≠ ⊤) (Λ₀ : Set E4) (hrig : IsStationaryRigid (fun r => W (t * r)) ρ E Λ₀) :
    IsStationaryRigid W (ρ / ENNReal.ofReal (t ^ 4)) E ((fun x : E4 => t • x) '' Λ₀) := by
  intro Ω _ μ _ Φ h hi
  have hti : 0 < t⁻¹ := inv_pos.mpr ht
  have hT0 : ENNReal.ofReal (t ^ 4) ≠ 0 := by simp [ht]
  have hTt : ENNReal.ofReal (t ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hB : MeasurableSet ((fun x : E4 => t⁻¹ • x) ⁻¹' unitCell) := measurable_const_smul t⁻¹ measurableSet_unitCell
  have hifin : intensity μ Φ ≠ ⊤ := by
    rw [hi]
    exact ENNReal.div_ne_top hρ hT0
  have hΨ := h.smul hti
  have hint : intensity μ (fun ω => (fun x : E4 => t⁻¹ • x) '' Φ ω) = ENNReal.ofReal (t ^ 4) * intensity μ Φ := by
    rw [hΨ.intensity_eq]
    rw [h.intensity_eq] at hifin ⊢
    have h1 : ∀ ω, siteTotal (fun _ => 1) unitCell ((fun x : E4 => t⁻¹ • x) '' Φ ω) =
        siteTotal (fun _ => 1) ((fun x : E4 => t⁻¹ • x) ⁻¹' unitCell) (Φ ω) := fun ω => by
      rw [siteTotal_one (hΨ.locallyFinite ω) measurableSet_unitCell, siteTotal_one (h.locallyFinite ω) hB,
        pointCount_smul hti.ne']
    simp_rw [h1]
    rw [campbell_eq h measurable_const equivariant_one hifin hB, preimage_unitCell_volume ht, mul_comm]
  have hΨi : intensity μ (fun ω => (fun x : E4 => t⁻¹ • x) '' Φ ω) = ρ := by
    rw [hint, hi, ENNReal.mul_div_cancel hT0 hTt]
  by_cases hinf : ∫⁻ ω, siteTotal (energyAt W) unitCell (Φ ω) ∂μ = ⊤
  · have hp : palmEnergy W μ Φ = ⊤ := by
      rw [h.palmEnergy_eq, hinf, ENNReal.top_div_of_ne_top hifin]
    rw [hp]
    exact ⟨le_top, fun h1 => absurd h1.symm hE⟩
  have hpalm : palmEnergy (fun r => W (t * r)) μ (fun ω => (fun x : E4 => t⁻¹ • x) '' Φ ω) = palmEnergy W μ Φ := by
    rw [hΨ.palmEnergy_eq, h.palmEnergy_eq, hint]
    simp_rw [fun ω => siteTotal_energyAt_smul W ht (h.locallyFinite ω) measurableSet_unitCell]
    rw [campbell_eq h (g := energyAt W) (measurable_siteSumOf (measurable_pairWeight hW)) (equivariant_siteSumOf _) hinf hB,
      preimage_unitCell_volume ht, mul_comm, ENNReal.mul_div_mul_left _ _ hT0 hTt]
  obtain ⟨h1, h2⟩ := hrig Ω μ _ hΨ hΨi
  rw [hpalm] at h1 h2
  refine ⟨h1, fun heq => ?_⟩
  filter_upwards [h2 heq] with ω hω
  obtain ⟨f, hf⟩ := hω
  refine ⟨IsometryEquiv.mk' (fun x => t • f (t⁻¹ • x)) (fun x => t • f.symm (t⁻¹ • x)) ?_ ?_, ?_⟩
  · intro x
    simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, IsometryEquiv.apply_symm_apply, mul_inv_cancel₀ ht.ne']
  · refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_smul₀, f.dist_eq, dist_smul₀, ← mul_assoc, ← norm_mul, mul_inv_cancel₀ ht.ne', norm_one, one_mul]
  · have hback : (fun x : E4 => t • x) '' ((fun x : E4 => t⁻¹ • x) '' Φ ω) = Φ ω := by
      rw [Set.image_image]
      simp only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, Set.image_id']
    rw [← hback, hf, Set.image_image, Set.image_image]
    refine Set.image_congr fun x _ => ?_
    change t • f x = t • f (t⁻¹ • t • x)
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

end D4Crystallization
