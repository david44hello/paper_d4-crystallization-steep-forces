-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Data.Finset.Interval

public section
noncomputable section
namespace D4Crystallization

/-!
# The Loomis–Whitney inequality (Section 7)

We prove the functional Loomis–Whitney inequality on a finite product of σ-finite measure spaces
by integrating out one coordinate at a time with the multi-function Hölder inequality, and then
specialize it to indicators of the four coordinate cylinders over the projections of a compact
set `U ⊆ ℝ⁴`.
-/

section General

open MeasureTheory Finset Function
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
  {μ : ∀ i, Measure (A i)} [∀ i, SigmaFinite (μ i)]

omit [Fintype ι] in
/-- A marginal of a function that does not depend on the coordinate `j` does not depend on `j`. -/
private lemma lmarginal_update_indep {j : ι} {f : (∀ i, A i) → ℝ≥0∞} (hf : Measurable f)
    (hfj : ∀ x t, f (update x j t) = f x) (s : Finset ι) (x : ∀ i, A i) (t : A j) :
    (∫⋯∫⁻_s, f ∂μ) (update x j t) = (∫⋯∫⁻_s, f ∂μ) x := by
  by_cases hj : j ∈ s
  · exact lmarginal_update_of_mem μ hj f x t
  · rw [lmarginal_update_of_notMem hf hj]
    refine congrArg (fun F => (∫⋯∫⁻_s, F ∂μ) x) ?_
    exact funext fun y => hfj y t

/-- One step of the Loomis–Whitney induction: integrating the coordinate `j` out of the
partially-integrated product. -/
private lemma lw_step {p : ℝ} (hp0 : 0 ≤ p) (hp : ((Fintype.card ι : ℝ) - 1) * p = 1)
    {g : ι → (∀ i, A i) → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x t, g i (update x i t) = g i x) (S : Finset ι) (j : ι) (hj : j ∉ S)
    (x : ∀ i, A i) :
    ∫⁻ t, ∏ i, (∫⋯∫⁻_(S.erase i), g i ∂μ) (update x j t) ^ p ∂μ j
      ≤ ∏ i, (∫⋯∫⁻_((insert j S).erase i), g i ∂μ) x ^ p := by
  have hconst : ∀ t, (∫⋯∫⁻_(S.erase j), g j ∂μ) (update x j t)
      = (∫⋯∫⁻_(S.erase j), g j ∂μ) x :=
    fun t => lmarginal_update_indep (hg j) (hgi j) _ x t
  have hmeas : ∀ i, Measurable fun t => (∫⋯∫⁻_(S.erase i), g i ∂μ) (update x j t) :=
    fun i => ((hg i).lmarginal μ).comp (measurable_update x)
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  calc ∫⁻ t, ∏ i, (∫⋯∫⁻_(S.erase i), g i ∂μ) (update x j t) ^ p ∂μ j
      = ∫⁻ t, (∫⋯∫⁻_(S.erase j), g j ∂μ) x ^ p *
          ∏ i ∈ univ.erase j, (∫⋯∫⁻_(S.erase i), g i ∂μ) (update x j t) ^ p ∂μ j := by
        congr 1
        funext t
        rw [← mul_prod_erase univ _ (mem_univ j), hconst t]
    _ = (∫⋯∫⁻_(S.erase j), g j ∂μ) x ^ p *
          ∫⁻ t, ∏ i ∈ univ.erase j, (∫⋯∫⁻_(S.erase i), g i ∂μ) (update x j t) ^ p ∂μ j := by
        rw [lintegral_const_mul]
        exact Finset.measurable_prod _ fun i _ => (hmeas i).pow_const p
    _ ≤ (∫⋯∫⁻_(S.erase j), g j ∂μ) x ^ p *
          ∏ i ∈ univ.erase j, (∫⁻ t, (∫⋯∫⁻_(S.erase i), g i ∂μ) (update x j t) ∂μ j) ^ p := by
        gcongr
        apply ENNReal.lintegral_prod_norm_pow_le
        · exact fun i _ => (hmeas i).aemeasurable
        · rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul,
            Nat.cast_sub hc, Nat.cast_one]
          exact hp
        · exact fun _ _ => hp0
    _ = ∏ i, (∫⋯∫⁻_((insert j S).erase i), g i ∂μ) x ^ p := by
        rw [← mul_prod_erase univ _ (mem_univ j)]
        congr 1
        · rw [erase_insert hj, erase_eq_of_notMem hj]
        · refine prod_congr rfl fun i hi => ?_
          have hij : j ≠ i := (ne_of_mem_erase hi).symm
          rw [erase_insert_of_ne hij,
            lmarginal_insert _ (hg i) (fun h => hj (mem_of_mem_erase h))]

/-- Integrating out more coordinates can only increase the Loomis–Whitney quantity. -/
private lemma lw_mono {p : ℝ} (hp0 : 0 ≤ p) (hp : ((Fintype.card ι : ℝ) - 1) * p = 1)
    {g : ι → (∀ i, A i) → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x t, g i (update x i t) = g i x) :
    Monotone (fun S : Finset ι =>
      ∫⋯∫⁻_Sᶜ, (fun x => ∏ i, (∫⋯∫⁻_(S.erase i), g i ∂μ) x ^ p) ∂μ) := by
  rw [Finset.monotone_iff_forall_le_insert]
  intro S j hj
  have hcompl : Sᶜ = insert j (insert j S)ᶜ := by
    ext k
    by_cases h : k = j <;> simp [h, hj]
  have hmeasF : Measurable fun x => ∏ i, (∫⋯∫⁻_(S.erase i), g i ∂μ) x ^ p :=
    Finset.measurable_prod _ fun i _ => ((hg i).lmarginal μ).pow_const p
  rw [hcompl, lmarginal_insert' _ hmeasF (by simp)]
  exact lmarginal_mono fun x => lw_step hp0 hp hg hgi S j hj x

/-- The functional Loomis–Whitney inequality: if `g i` does not depend on the coordinate `i`, then
`∫ ∏ᵢ gᵢ ^ p ≤ ∏ᵢ (∫ gᵢ over the other coordinates) ^ p` with `(#ι - 1) p = 1`. -/
private theorem lw_general {p : ℝ} (hp0 : 0 ≤ p) (hp : ((Fintype.card ι : ℝ) - 1) * p = 1)
    {g : ι → (∀ i, A i) → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x t, g i (update x i t) = g i x) (x : ∀ i, A i) :
    ∫⁻ y, ∏ i, g i y ^ p ∂Measure.pi μ ≤ ∏ i, (∫⋯∫⁻_(univ.erase i), g i ∂μ) x ^ p := by
  have h := lw_mono (μ := μ) hp0 hp hg hgi (empty_subset (univ : Finset ι)) x
  simpa using h

end General

section Specialize

open MeasureTheory Finset Function
open scoped ENNReal

/-- The bijection `Fin 3 ≃ univ.erase i` given by `i.succAbove`. -/
private def succAboveEquivErase (i : Fin 4) : Fin 3 ≃ ↥((univ : Finset (Fin 4)).erase i) :=
  (finSuccAboveEquiv i).trans (Equiv.subtypeEquivRight fun k => by simp)

/-- The indicator of the cylinder over `B ⊆ ℝ³` in the coordinate direction `i`. -/
private def cylInd (i : Fin 4) (B : Set (Fin 3 → ℝ)) (y : Fin 4 → ℝ) : ℝ≥0∞ :=
  B.indicator 1 (fun k => y (i.succAbove k))

private lemma cylInd_measurable (i : Fin 4) {B : Set (Fin 3 → ℝ)} (hB : MeasurableSet B) :
    Measurable (cylInd i B) :=
  (measurable_one.indicator hB).comp (by fun_prop)

private lemma cylInd_update (i : Fin 4) (B : Set (Fin 3 → ℝ)) (y : Fin 4 → ℝ) (t : ℝ) :
    cylInd i B (update y i t) = cylInd i B y := by
  unfold cylInd
  congr 1
  funext k
  exact update_of_ne (Fin.succAbove_ne i k) _ _

/-- Integrating the cylinder indicator over the three coordinates other than `i` gives the
volume of its base. -/
private lemma lmarginal_cylInd (i : Fin 4) {B : Set (Fin 3 → ℝ)} (hB : MeasurableSet B)
    (x : Fin 4 → ℝ) :
    (∫⋯∫⁻_((univ : Finset (Fin 4)).erase i), cylInd i B ∂(fun _ => volume)) x = volume B := by
  have hmp := (measurePreserving_piCongrLeft
    (fun _ : ↥((univ : Finset (Fin 4)).erase i) => (volume : Measure ℝ))
    (succAboveEquivErase i)).symm
  have hpt : ∀ y : ↥((univ : Finset (Fin 4)).erase i) → ℝ,
      cylInd i B (updateFinset x _ y)
        = B.indicator 1 ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (succAboveEquivErase i)).symm y) := by
    intro y
    unfold cylInd
    congr 1
    funext k
    have hk : i.succAbove k ∈ (univ : Finset (Fin 4)).erase i := by
      simp [Fin.succAbove_ne]
    have he : ((succAboveEquivErase i k : ↥((univ : Finset (Fin 4)).erase i)) : Fin 4)
        = i.succAbove k := by
      simp [succAboveEquivErase, finSuccAboveEquiv_apply]
    simp only [updateFinset_def, hk, ↓reduceDIte]
    change _ = (Equiv.piCongrLeft (fun _ => ℝ) (succAboveEquivErase i)).symm y k
    rw [Equiv.piCongrLeft_symm_apply]
    all_goals exact congrArg y (Subtype.ext he.symm)
  unfold lmarginal
  simp_rw [hpt]
  rw [hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  exact lintegral_indicator_one hB

end Specialize

open Real MeasureTheory Filter in
/-- Section 7.1: the Loomis–Whitney inequality for a compact set `U ⊆ ℝ⁴`. -/
theorem sec7_loomis_whitney_proof (U : Set E4) (hU : IsCompact U) :
    volume U ^ 3 ≤ ∏ i : Fin 4, volume (deleteCoord i '' U) := by
  have hcont : ∀ i, Continuous (deleteCoord i) := fun i => by
    unfold deleteCoord
    fun_prop
  set B : Fin 4 → Set (Fin 3 → ℝ) := fun i => WithLp.toLp 2 ⁻¹' (deleteCoord i '' U) with hBdef
  have hBmeas : ∀ i, MeasurableSet (B i) := fun i =>
    (hU.image (hcont i)).measurableSet.preimage (PiLp.volume_preserving_toLp (Fin 3)).measurable
  have hBvol : ∀ i, volume (B i) = volume (deleteCoord i '' U) := fun i =>
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (hU.image (hcont i)).measurableSet.nullMeasurableSet
  set U' : Set (Fin 4 → ℝ) := WithLp.toLp 2 ⁻¹' U with hU'def
  have hUvol : volume U' = volume U :=
    (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage hU.measurableSet.nullMeasurableSet
  have hU'meas : MeasurableSet U' :=
    hU.measurableSet.preimage (PiLp.volume_preserving_toLp (Fin 4)).measurable
  have key : volume U ≤ ∏ i : Fin 4, volume (B i) ^ (1 / 3 : ℝ) := by
    rw [← hUvol, ← lintegral_indicator_one hU'meas]
    calc ∫⁻ y, U'.indicator 1 y
        ≤ ∫⁻ y, ∏ i : Fin 4, cylInd i (B i) y ^ (1 / 3 : ℝ) ∂Measure.pi (fun _ => volume) := by
          apply lintegral_mono
          intro y
          by_cases hy : y ∈ U'
          · rw [Set.indicator_of_mem hy]
            have h1 : ∀ i, cylInd i (B i) y = 1 := by
              intro i
              unfold cylInd
              rw [Set.indicator_of_mem]
              · rfl
              · exact ⟨WithLp.toLp 2 y, hy, rfl⟩
            simp [h1]
          · rw [Set.indicator_of_notMem hy]
            exact bot_le
      _ ≤ ∏ i : Fin 4, (∫⋯∫⁻_((Finset.univ : Finset (Fin 4)).erase i), cylInd i (B i)
            ∂(fun _ => volume)) 0 ^ (1 / 3 : ℝ) :=
          lw_general (by norm_num) (by norm_num) (fun i => cylInd_measurable i (hBmeas i))
            (fun i => cylInd_update i (B i)) 0
      _ = ∏ i : Fin 4, volume (B i) ^ (1 / 3 : ℝ) := by
          simp_rw [lmarginal_cylInd _ (hBmeas _)]
  calc volume U ^ 3 ≤ (∏ i : Fin 4, volume (B i) ^ (1 / 3 : ℝ)) ^ 3 := by gcongr
    _ = ∏ i : Fin 4, volume (B i) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
    _ = ∏ i : Fin 4, volume (deleteCoord i '' U) := by simp_rw [hBvol]

end D4Crystallization
