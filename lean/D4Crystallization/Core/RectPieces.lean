-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Rectifiable sets, step 2: a Lipschitz map is nearly linear on countably many disjoint compact pieces
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- A compact 4-rectifiable set is the image of a compact set under a Lipschitz map of the whole space. -/
theorem lipschitz_param {n : ℕ} (A : Set (En n)) (hA : IsCompactRectifiable A) :
    ∃ (φ : E4 → En n) (κ : ℝ≥0) (T : Set E4), 1 ≤ κ ∧ LipschitzWith κ φ ∧ IsCompact T ∧ A = φ '' T := by
  obtain ⟨hAc, T, φ, κ, hT, hφ, hAT⟩ := hA
  obtain ⟨ψ, hψ, heq⟩ := hφ.extend_finite_dimension
  refine ⟨ψ, max 1 (lipschitzExtensionConstant (En n) * κ), closure T, le_max_left _ _, hψ.weaken (le_max_right _ _),
    hT.isCompact_closure, ?_⟩
  have himage : A = ψ '' T := hAT.trans (Set.image_congr heq)
  refine Set.Subset.antisymm ?_ ?_
  · rw [himage]
    exact Set.image_mono subset_closure
  · refine (image_closure_subset_closure_image hψ.continuous).trans ?_
    rw [← himage, hAc.isClosed.closure_eq]

/-- Half of a measurable set of finite volume lies in a compact subset. -/
private theorem compact_half (R : Set E4) (hR : MeasurableSet R) (hfin : volume R ≠ ⊤) :
    ∃ K : Set E4, IsCompact K ∧ K ⊆ R ∧ volume (R \ K) ≤ volume R / 2 := by
  rcases eq_or_ne (volume R) 0 with h0 | h0
  · exact ⟨∅, isCompact_empty, Set.empty_subset R, by simp [h0]⟩
  · obtain ⟨K, hKR, hK, hlt⟩ := hR.exists_isCompact_lt_add hfin (ENNReal.half_pos h0).ne'
    refine ⟨K, hK, hKR, ?_⟩
    rw [measure_diff hKR hK.measurableSet.nullMeasurableSet hK.measure_lt_top.ne]
    exact tsub_le_iff_left.mpr hlt.le

/-- A measurable set of finite volume is, up to a null set, a countable disjoint union of compact sets. -/
private theorem compact_exhaustion (P : Set E4) (hP : MeasurableSet P) (hfin : volume P ≠ ⊤) :
    ∃ Q : ℕ → Set E4, (∀ k, IsCompact (Q k)) ∧ (∀ k, Q k ⊆ P) ∧ (∀ j k, j < k → Disjoint (Q j) (Q k)) ∧
      volume (P \ ⋃ k, Q k) = 0 := by
  choose! K hKc hKR hKv using compact_half
  let R : ℕ → Set E4 := fun k => Nat.rec P (fun _ R => R \ K R) k
  have hsucc (k : ℕ) : R (k + 1) = R k \ K (R k) := rfl
  have hR (k : ℕ) : MeasurableSet (R k) ∧ R k ⊆ P ∧ volume (R k) ≤ volume P / 2 ^ k := by
    induction k with
    | zero => exact ⟨hP, le_rfl, by simp [R]⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have h4 : volume (R k) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono h2)
      refine ⟨?_, ?_, ?_⟩
      · rw [hsucc]
        exact h1.diff (hKc _ h1 h4).measurableSet
      · rw [hsucc]
        exact Set.diff_subset.trans h2
      · rw [hsucc]
        refine (hKv _ h1 h4).trans ?_
        calc volume (R k) / 2 ≤ volume P / 2 ^ k / 2 := by gcongr
          _ = volume P / 2 ^ (k + 1) := by
            rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
              ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num))]
  have hfinR (k : ℕ) : volume (R k) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (hR k).2.1)
  have hmono (j k : ℕ) (hjk : j ≤ k) : R k ⊆ R j := by
    induction hjk with
    | refl => exact le_rfl
    | step _ ih => rw [hsucc]; exact Set.diff_subset.trans ih
  have hleft (k : ℕ) : P \ ⋃ k, K (R k) ⊆ R k := by
    induction k with
    | zero => exact Set.diff_subset
    | succ k ih =>
      rw [hsucc]
      exact fun x hx => ⟨ih hx, fun h => hx.2 (Set.mem_iUnion.mpr ⟨k, h⟩)⟩
  refine ⟨fun k => K (R k), fun k => hKc _ (hR k).1 (hfinR k), fun k => (hKR _ (hR k).1 (hfinR k)).trans (hR k).2.1,
    fun j k hjk => ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h := hmono (j + 1) k hjk (hKR _ (hR k).1 (hfinR k) hx')
    rw [hsucc] at h
    exact h.2 hx
  · have hlim : Tendsto (fun k : ℕ => volume P / 2 ^ k) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := volume P)
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)) (Or.inr hfin)
      rw [mul_zero] at h
      refine h.congr fun k => ?_
      rw [div_eq_mul_inv, ENNReal.inv_pow]
    exact le_antisymm (ge_of_tendsto' hlim fun k => (measure_mono (hleft k)).trans (hR k).2.2) zero_le

/-- Up to a null set, a compact set `T` is the union of countably many disjoint compact pieces on which `φ` differs from a
linear map `L i` by at most `ρ (L i)` times the distance. -/
theorem rect_pieces {n : ℕ} (φ : E4 → En n) (κ : ℝ≥0) (hφ : LipschitzWith κ φ) (T : Set E4) (hT : IsCompact T)
    (ρ : (E4 →L[ℝ] En n) → ℝ) (hρ : ∀ L, 0 < ρ L) :
    ∃ (K : ℕ → Set E4) (L : ℕ → E4 →L[ℝ] En n), (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ T) ∧
      (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧ volume (T \ ⋃ i, K i) = 0 ∧
      ∀ i, ∀ t ∈ K i, ∀ t' ∈ K i, ‖φ t - φ t' - L i (t - t')‖ ≤ ρ (L i) * ‖t - t'‖ := by
  let S : Set E4 := T ∩ {t | DifferentiableAt ℝ φ t}
  have hS : MeasurableSet S := hT.measurableSet.inter (measurableSet_of_differentiableAt ℝ φ)
  have hnull : volume (T \ S) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (hφ.ae_differentiableAt (μ := volume)))
    exact fun t ht h => ht.2 ⟨ht.1, h⟩
  obtain ⟨t, L, hdisj, hmeas, hcover, happrox, -⟩ := exists_partition_approximatesLinearOn_of_hasFDerivWithinAt φ S
    (fun x => fderiv ℝ φ x) (fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt) (fun L => (ρ L).toNNReal)
    (fun L => (Real.toNNReal_pos.mpr (hρ L)).ne')
  have hex (m : ℕ) := compact_exhaustion (S ∩ t m) (hS.inter (hmeas m))
    (ne_top_of_le_ne_top hT.measure_lt_top.ne (measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)))
  choose Q hQc hQsub hQdisj hQnull using hex
  refine ⟨fun i => Q i.unpair.1 i.unpair.2, fun i => L i.unpair.1, fun i => hQc _ _,
    fun i => (hQsub _ _).trans (Set.inter_subset_left.trans Set.inter_subset_left), fun i j hij => ?_, ?_, ?_⟩
  · by_cases h1 : i.unpair.1 = j.unpair.1
    · have h2 : i.unpair.2 ≠ j.unpair.2 := fun h2 => hij (by
        rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, h1, h2])
      change Disjoint (Q i.unpair.1 i.unpair.2) (Q j.unpair.1 j.unpair.2)
      rw [h1]
      rcases lt_or_gt_of_ne h2 with h | h
      · exact hQdisj _ _ _ h
      · exact (hQdisj _ _ _ h).symm
    · exact (hdisj h1).mono ((hQsub _ _).trans Set.inter_subset_right) ((hQsub _ _).trans Set.inter_subset_right)
  · refine measure_mono_null (t := (T \ S) ∪ ⋃ m, ((S ∩ t m) \ ⋃ k, Q m k)) ?_
      (measure_union_null hnull (measure_iUnion_null hQnull))
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hcover hxS)
      refine Or.inr (Set.mem_iUnion.mpr ⟨m, ⟨hxS, hm⟩, fun h => hx.2 ?_⟩)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      refine Set.mem_iUnion.mpr ⟨Nat.pair m k, ?_⟩
      simpa using hk
    · exact Or.inl ⟨hx.1, hxS⟩
  · intro i x hx y hy
    have h := happrox i.unpair.1 x (hQsub _ _ hx) y (hQsub _ _ hy)
    rwa [Real.coe_toNNReal _ (hρ _).le] at h

end D4Crystallization
