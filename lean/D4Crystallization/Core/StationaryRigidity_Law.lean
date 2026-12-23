-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.StationaryRigidity_Kernel
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# The law of a stationary process and Campbell's formula

The joint laws of finitely many counts determine the law of the counting measure of the process. So expected sums over the
points of the process are invariant under translations, and the expected sum over a cube of side `2n` is `(2n)⁴` times the
expected sum over the unit cube.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Classical

/-- All measures of Borel sets. -/
def evalAll (ν : Measure E4) (B : {B : Set E4 // MeasurableSet B}) : ℝ≥0∞ := ν B

theorem measurable_evalAll : Measurable evalAll :=
  measurable_pi_iff.2 fun B => Measure.measurable_coe B.2

theorem exists_evalAll_preimage {S : Set (Measure E4)} (hS : MeasurableSet S) :
    ∃ T : Set ({B : Set E4 // MeasurableSet B} → ℝ≥0∞), MeasurableSet T ∧ evalAll ⁻¹' T = S := by
  have h : (Measure.instMeasurableSpace : MeasurableSpace (Measure E4)) ≤ MeasurableSpace.pi.comap evalAll := by
    refine iSup₂_le fun s hs => ?_
    have h1 : (fun ν : Measure E4 => ν s) = (fun c : {B : Set E4 // MeasurableSet B} → ℝ≥0∞ => c ⟨s, hs⟩) ∘ evalAll := rfl
    rw [h1, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (measurable_pi_apply (⟨s, hs⟩ : {B : Set E4 // MeasurableSet B})).comap_le
  exact h S hS

/-- Two random measures with the same finite-dimensional laws have the same law. -/
theorem map_measure_ext {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {M N : Ω → Measure E4}
    (hM : Measurable M) (hN : Measurable N)
    (h : ∀ J : Finset {B : Set E4 // MeasurableSet B},
      μ.map (fun ω (j : J) => M ω j.1.1) = μ.map (fun ω (j : J) => N ω j.1.1)) : μ.map M = μ.map N := by
  have h1 : μ.map (evalAll ∘ M) = μ.map (evalAll ∘ N) := by
    refine IsProjectiveLimit.unique (P := fun J => (μ.map (evalAll ∘ M)).map J.restrict) (fun J => rfl) fun J => ?_
    have hr : Measurable (J.restrict : ({B : Set E4 // MeasurableSet B} → ℝ≥0∞) → J → ℝ≥0∞) :=
      Finset.measurable_restrict J
    have h2 : (μ.map (evalAll ∘ N)).map J.restrict = (μ.map (evalAll ∘ M)).map J.restrict := by
      rw [Measure.map_map hr (measurable_evalAll.comp hN), Measure.map_map hr (measurable_evalAll.comp hM)]
      exact (h J).symm
    exact h2
  ext S hS
  obtain ⟨T, hT, rfl⟩ := exists_evalAll_preimage hS
  rw [Measure.map_apply hM hS, Measure.map_apply hN hS, ← Set.preimage_comp, ← Set.preimage_comp,
    ← Measure.map_apply (measurable_evalAll.comp hM) hT, ← Measure.map_apply (measurable_evalAll.comp hN) hT, h1]

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Ω → Set E4}

theorem IsStationaryProcess.measurable_countOn (h : IsStationaryProcess μ Φ) : Measurable fun ω => countOn (Φ ω) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [fun ω => countOn_apply (Φ ω) hB (h.locallyFinite ω).measurableSet]
  exact (measurable_from_top (f := fun c : ℕ∞ => (c : ℝ≥0∞))).comp (h.measurable_count B hB)

theorem IsStationaryProcess.measurable_countOn_add (h : IsStationaryProcess μ Φ) (t : E4) :
    Measurable fun ω => countOn ((fun x => x + t) '' Φ ω) := by
  simp_rw [fun ω => countOn_image_add (Φ ω) (h.locallyFinite ω).measurableSet t]
  exact (Measure.measurable_map _ (measurable_add_const t)).comp h.measurable_countOn

/-- The law of the counting measure is invariant under translations. -/
theorem IsStationaryProcess.map_countOn_add [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ) (t : E4) :
    μ.map (fun ω => countOn ((fun x => x + t) '' Φ ω)) = μ.map fun ω => countOn (Φ ω) := by
  refine map_measure_ext μ (h.measurable_countOn_add t) h.measurable_countOn fun J => ?_
  have h1 := h.stationary t J.card (fun i => ((J.equivFin.symm i).1.1)) fun i => (J.equivFin.symm i).1.2
  have hφ : Measurable fun (c : Fin J.card → ℕ∞) (j : J) => (c (J.equivFin j) : ℝ≥0∞) :=
    measurable_pi_iff.2 fun j => (measurable_from_top (f := fun c : ℕ∞ => (c : ℝ≥0∞))).comp (measurable_pi_apply _)
  have h2 := congrArg (Measure.map fun (c : Fin J.card → ℕ∞) (j : J) => (c (J.equivFin j) : ℝ≥0∞)) h1
  have hm2 : Measurable fun ω (i : Fin J.card) => pointCount (Φ ω) ((J.equivFin.symm i).1.1) :=
    measurable_pi_iff.2 fun i => h.measurable_count _ (J.equivFin.symm i).1.2
  have hm1 : Measurable fun ω (i : Fin J.card) => pointCount ((fun x => x + t) '' Φ ω) ((J.equivFin.symm i).1.1) := by
    refine measurable_pi_iff.2 fun i => ?_
    have he : MeasurableEmbedding fun x : E4 => x + t := measurableEmbedding_addRight t
    have h3 : (fun ω => pointCount ((fun x => x + t) '' Φ ω) ((J.equivFin.symm i).1.1)) =
        fun ω => pointCount (Φ ω) ((fun x => x + t) ⁻¹' ((J.equivFin.symm i).1.1)) := by
      funext ω
      rw [pointCount, pointCount, ← Set.image_inter_preimage, he.injective.encard_image]
    rw [h3]
    exact h.measurable_count _ (he.measurable (J.equivFin.symm i).1.2)
  rw [Measure.map_map hφ hm1, Measure.map_map hφ hm2] at h2
  convert h2 using 2
  · funext ω j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact countOn_apply _ j.1.2 ((h.locallyFinite ω).image_add t).measurableSet
  · funext ω j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact countOn_apply _ j.1.2 (h.locallyFinite ω).measurableSet

/-- The sum of `g(Λ, x)` over the points `x` of `Λ` in `B`. -/
def siteTotal (g : Measure E4 × E4 → ℝ≥0∞) (B Λ : Set E4) : ℝ≥0∞ := ∫⁻ x in B, g (countOn Λ, x) ∂countOn Λ

theorem measurable_setLIntegral_gridKernel {g : Measure E4 × E4 → ℝ≥0∞} (hg : Measurable g) {B : Set E4} (hB : MeasurableSet B) :
    Measurable fun ν : Measure E4 => ∫⁻ x in B, g (ν, x) ∂gridKernel ν := by
  simp_rw [← lintegral_indicator hB]
  have h1 : Measurable fun p : Measure E4 × E4 => (Prod.snd ⁻¹' B).indicator g p := hg.indicator (measurable_snd hB)
  exact h1.lintegral_kernel_prod_right'

theorem siteTotal_eq {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) (g : Measure E4 × E4 → ℝ≥0∞) (B : Set E4) :
    siteTotal g B Λ = ∫⁻ x in B, g (countOn Λ, x) ∂gridKernel (countOn Λ) := by
  rw [gridKernel_eq hΛ.gridFinite, siteTotal]

theorem IsStationaryProcess.measurable_siteTotal (h : IsStationaryProcess μ Φ) {g : Measure E4 × E4 → ℝ≥0∞} (hg : Measurable g)
    {B : Set E4} (hB : MeasurableSet B) : Measurable fun ω => siteTotal g B (Φ ω) := by
  simp_rw [fun ω => siteTotal_eq (h.locallyFinite ω) g B]
  exact (measurable_setLIntegral_gridKernel hg hB).comp h.measurable_countOn

/-- A function of a configuration and a point that does not change if both are translated. -/
def Equivariant (g : Measure E4 × E4 → ℝ≥0∞) : Prop :=
  ∀ (Λ : Set E4), LocallyFiniteSet Λ → ∀ t x : E4, g (countOn ((fun x => x + t) '' Λ), x + t) = g (countOn Λ, x)

theorem siteTotal_image_add {g : Measure E4 × E4 → ℝ≥0∞} (he : Equivariant g) {Λ : Set E4} (hΛ : LocallyFiniteSet Λ)
    (B : Set E4) (hB : MeasurableSet B) (t : E4) :
    siteTotal g B ((fun x => x + t) '' Λ) = siteTotal g ((fun x => x + t) ⁻¹' B) Λ := by
  have hme : MeasurableEmbedding fun x : E4 => x + t := measurableEmbedding_addRight t
  have h1 : siteTotal g B ((fun x => x + t) '' Λ) =
      ∫⁻ x in B, g (countOn ((fun x => x + t) '' Λ), x) ∂(countOn Λ).map fun x => x + t := by
    rw [siteTotal, ← countOn_image_add Λ hΛ.measurableSet t]
  rw [h1, hme.restrict_map, hme.lintegral_map]
  exact lintegral_congr fun x => he Λ hΛ t x

/-- Campbell: the expected sum over the points in `B` is the expected sum over the points in `B - t`. -/
theorem IsStationaryProcess.lintegral_siteTotal [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ)
    {g : Measure E4 × E4 → ℝ≥0∞} (hg : Measurable g) (he : Equivariant g) {B : Set E4} (hB : MeasurableSet B) (t : E4) :
    ∫⁻ ω, siteTotal g B (Φ ω) ∂μ = ∫⁻ ω, siteTotal g ((fun x => x + t) ⁻¹' B) (Φ ω) ∂μ := by
  have hG := measurable_setLIntegral_gridKernel hg hB
  calc ∫⁻ ω, siteTotal g B (Φ ω) ∂μ
      = ∫⁻ ω, (fun ν => ∫⁻ x in B, g (ν, x) ∂gridKernel ν) (countOn (Φ ω)) ∂μ :=
        lintegral_congr fun ω => siteTotal_eq (h.locallyFinite ω) g B
    _ = ∫⁻ ν, (fun ν => ∫⁻ x in B, g (ν, x) ∂gridKernel ν) ν ∂μ.map fun ω => countOn (Φ ω) :=
        (lintegral_map hG h.measurable_countOn).symm
    _ = ∫⁻ ν, (fun ν => ∫⁻ x in B, g (ν, x) ∂gridKernel ν) ν ∂μ.map fun ω => countOn ((fun x => x + t) '' Φ ω) := by
        rw [h.map_countOn_add t]
    _ = ∫⁻ ω, (fun ν => ∫⁻ x in B, g (ν, x) ∂gridKernel ν) (countOn ((fun x => x + t) '' Φ ω)) ∂μ :=
        lintegral_map hG (h.measurable_countOn_add t)
    _ = ∫⁻ ω, siteTotal g ((fun x => x + t) ⁻¹' B) (Φ ω) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [← siteTotal_image_add he (h.locallyFinite ω) B hB t, siteTotal_eq ((h.locallyFinite ω).image_add t)]

/-! ## Cubes of integer side -/

theorem IsStationaryProcess.lintegral_cell [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ)
    {g : Measure E4 × E4 → ℝ≥0∞} (hg : Measurable g) (he : Equivariant g) (z : Fin 4 → ℤ) :
    ∫⁻ ω, siteTotal g (cell z) (Φ ω) ∂μ = ∫⁻ ω, siteTotal g unitCell (Φ ω) ∂μ := by
  rw [h.lintegral_siteTotal hg he (measurableSet_cell z) (WithLp.toLp 2 fun i => (z i : ℝ))]
  have h1 : (fun x : E4 => x + WithLp.toLp 2 fun i => (z i : ℝ)) ⁻¹' cell z = unitCell := by
    ext x
    simp only [cell, unitCell, Set.mem_preimage, Set.mem_setOf_eq, PiLp.add_apply]
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  rw [h1]

/-- The half-open cube `[-n, n)⁴`. -/
def box (n : ℕ) : Set E4 := {x | ∀ i, -(n : ℝ) ≤ x i ∧ x i < n}

/-- The corners of the unit cubes in `[-n, n)⁴`. -/
def boxCorners (n : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-(n : ℤ)) n

theorem card_boxCorners (n : ℕ) : (boxCorners n).card = (2 * n) ^ 4 := by
  rw [boxCorners, Fintype.card_piFinset_const, Int.card_Ico]
  congr 1
  omega

theorem box_eq (n : ℕ) : box n = ⋃ z ∈ boxCorners n, cell z := by
  ext x
  simp only [box, boxCorners, Set.mem_setOf_eq, Set.mem_iUnion, mem_cell_iff, Fintype.mem_piFinset, Finset.mem_Ico, exists_prop]
  constructor
  · intro h
    refine ⟨fun i => ⌊x i⌋, fun i => ⟨?_, ?_⟩, fun _ => rfl⟩
    · rw [Int.le_floor]; push_cast; exact (h i).1
    · rw [Int.floor_lt]; push_cast; exact (h i).2
  · rintro ⟨z, h1, h2⟩ i
    have h3 := h1 i
    rw [← h2 i, Int.le_floor, Int.floor_lt] at h3
    push_cast at h3
    exact h3

theorem measurableSet_box (n : ℕ) : MeasurableSet (box n) := by
  rw [box_eq]
  exact Finset.measurableSet_biUnion _ fun z _ => measurableSet_cell z

theorem siteTotal_box (g : Measure E4 × E4 → ℝ≥0∞) (n : ℕ) (Λ : Set E4) :
    siteTotal g (box n) Λ = ∑ z ∈ boxCorners n, siteTotal g (cell z) Λ := by
  rw [siteTotal, box_eq, lintegral_biUnion_finset (fun z _ w _ hzw => cell_disjoint hzw) fun z _ => measurableSet_cell z]
  rfl

theorem IsStationaryProcess.lintegral_box [IsProbabilityMeasure μ] (h : IsStationaryProcess μ Φ)
    {g : Measure E4 × E4 → ℝ≥0∞} (hg : Measurable g) (he : Equivariant g) (n : ℕ) :
    ∫⁻ ω, siteTotal g (box n) (Φ ω) ∂μ = (2 * n : ℝ≥0∞) ^ 4 * ∫⁻ ω, siteTotal g unitCell (Φ ω) ∂μ := by
  simp_rw [siteTotal_box]
  rw [lintegral_finset_sum _ fun z _ => h.measurable_siteTotal hg (measurableSet_cell z)]
  simp_rw [h.lintegral_cell hg he]
  rw [Finset.sum_const, card_boxCorners, nsmul_eq_mul]
  push_cast
  rfl

end Process

end D4Crystallization
