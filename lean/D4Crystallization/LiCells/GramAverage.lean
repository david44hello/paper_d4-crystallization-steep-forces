-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.GramSigns

@[expose] public section

/-! Pairing opposite directions preserves the volume fractions.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`. -/
noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Set Filter Deformation
open scoped Classical

def unit : Set E := closedBall 0 1

theorem unit_pos : 0 < volume.real unit := ball_volume_pos 0 zero_lt_one

theorem fraction_preimage (f : E ≃ₗᵢ[ℝ] E) (K : Set E) :
    fraction (f ⁻¹' K) = fraction K := by
  have e : (f ⁻¹' K) ∩ unit = f ⁻¹' (K ∩ unit) := by
    ext v
    simp only [mem_inter_iff,mem_preimage,unit,mem_closedBall,dist_zero_right,f.norm_map]
  change volume.real ((f ⁻¹' K) ∩ unit) / _ = _
  rw [e,measureReal_def,
    f.measurePreserving.measure_preimage_emb f.toHomeomorph.measurableEmbedding]
  rfl

theorem fraction_eq (K : Set E) (h : MeasurableSet K) :
    (volume.restrict unit).real K = fraction K * volume.real unit := by
  rw [measureReal_restrict_apply h]
  exact (div_mul_cancel₀ _ unit_pos.ne').symm

variable {I : Type*} (B : AffineBasis I ℝ E) (J : Finset I)

theorem evaluate (k : ℕ) (f : E ≃ₗᵢ[ℝ] E) :
    IntegrableOn (fun v => votes B J k (f v)) unit ∧
    (∫ v in unit, votes B J k (f v)) = total B J k * volume.real unit := by
  let s := J.powersetCard k
  let F (K : Finset I) := (f ⁻¹' region B K).indicator (fun _ => (1:ℝ))
  have h (K : Finset I) : MeasurableSet (f ⁻¹' region B K) :=
    f.continuous.measurable (region_measurable B K)
  have inte (K : Finset I) (_ : K ∈ s) : Integrable (F K) (volume.restrict unit) :=
    (integrableOn_const (μ := volume) (s := unit) (C := (1:ℝ))
      measure_closedBall_lt_top.ne).integrable.indicator (h K)
  have e : (fun v => votes B J k (f v)) = (fun v => ∑ K ∈ s, F K v) := by
    ext v
    rw [votes_eq]
    apply Finset.sum_congr rfl
    intro K _
    simp only [F,Set.indicator,mem_preimage]
  rw [e, integral_finsetSum s inte, total, Finset.sum_mul]
  refine ⟨integrable_finsetSum s inte, Finset.sum_congr rfl fun K _ => ?_⟩
  rw [show F K = (f ⁻¹' region B K).indicator 1 from rfl, integral_indicator_one (h K),
    fraction_eq _ (h K),fraction_preimage]

theorem paired (k : ℕ) :
    IntegrableOn (fun v => votes B J k v + votes B J k (-v)) unit ∧
    (∫ v in unit, votes B J k v + votes B J k (-v)) = 2 * total B J k * volume.real unit := by
  obtain ⟨ip,ep⟩ := evaluate B J k (LinearIsometryEquiv.refl ℝ E)
  obtain ⟨im,em⟩ := evaluate B J k (LinearIsometryEquiv.neg ℝ)
  exact ⟨ip.add im, (integral_add ip im).trans ((congrArg₂ (· + ·) ep em).trans (by ring))⟩

theorem transfer [Nontrivial I] [Fintype I] (k : ℕ) (c : ℝ)
    (h : ∀ v : E, (∀ i, coefficient B i v ≠ 0) →
      votes B J 2 v + votes B J 2 (-v) = c + 2 * (votes B J k v + votes B J k (-v))) :
    total B J k = total B J 2 / 2 - c / 4 := by
  obtain ⟨_,e₂⟩ := paired B J 2
  obtain ⟨iₖ,eₖ⟩ := paired B J k
  have h₀ : IntegrableOn (fun _ => c) unit (volume : Measure E) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have te : 2 * total B J 2 * volume.real unit = volume.real unit * c +
      2 * (2 * total B J k * volume.real unit) := by
    rw [← e₂, ← eₖ, ← integral_const_mul, ← smul_eq_mul, ← setIntegral_const,
      ← integral_add h₀ (iₖ.integrable.const_mul 2)]
    apply integral_congr_ae
    exact (ae_restrict_of_ae (ae_nonzero B)).mono fun v hv => h v hv
  apply (mul_right_cancel₀ unit_pos.ne')
  linarith only [te]

end D4.Cell.Gram
