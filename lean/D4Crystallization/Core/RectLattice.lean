-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Paper.Statements
public import D4Crystallization.Core.StabilityBasis
public import D4Crystallization.Proofs.LatticeSum
public import Mathlib.Tactic

/-!
# Rectifiable sets, step 6: lattice points in a set of positive volume
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Classical

/-- The points of the lattice with basis `b`. -/
private abbrev Points (b : Module.Basis (Fin 4) ℝ E4) : Type := ↥(Submodule.span ℤ (Set.range b))

/-- Averaging over the translates of a lattice: a set of volume at least `N` cells contains `N` points of a translate. -/
private theorem translate_with_points (b : Module.Basis (Fin 4) ℝ E4) (K : Set E4) (hK : MeasurableSet K) (N : ℕ)
    (hN : 0 < N) (hvol : N * volume (ZSpan.fundamentalDomain b) ≤ volume K) :
    ∃ (y : E4) (S : Finset (Points b)), S.card = N ∧ ∀ g ∈ S, (g : E4) + y ∈ K := by
  by_contra! hcon
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  let f : E4 → ℝ≥0∞ := K.indicator 1
  have hf : Measurable f := measurable_one.indicator hK
  have hcount (y : E4) : ∑' g : Points b, f ((g : E4) + y) ≤ k := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have h1 : ∑ g ∈ s, f ((g : E4) + y) = ((s.filter fun g : Points b => (g : E4) + y ∈ K).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : (g : E4) + y ∈ K <;> simp [f, h]
    rw [h1]
    norm_cast
    by_contra! h2
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h2)
    obtain ⟨g, hg, hgK⟩ := hcon y S hcard
    exact hgK (Finset.mem_filter.mp (hS hg)).2
  haveI : VAddInvariantMeasure (Points b) E4 volume := ⟨fun g U _ => measure_preimage_add volume (g : E4) U⟩
  have hF := ZSpan.isAddFundamentalDomain b (volume : Measure E4)
  have hint : volume K = ∫⁻ x in ZSpan.fundamentalDomain b, ∑' g : Points b, f ((g : E4) + x) := by
    have hswap : ∫⁻ x in ZSpan.fundamentalDomain b, ∑' g : Points b, f ((g : E4) + x) =
        ∑' g : Points b, ∫⁻ x in ZSpan.fundamentalDomain b, f ((g : E4) + x) :=
      lintegral_tsum fun g : Points b => (hf.comp (measurable_const_add (g : E4))).aemeasurable
    rw [hswap]
    have h1 : volume K = ∫⁻ x, f x := by simp [f, lintegral_indicator_one hK]
    rw [h1, hF.lintegral_eq_tsum' f, ← (Equiv.neg _).tsum_eq]
    refine tsum_congr fun g => ?_
    simp only [Equiv.neg_apply, neg_neg]
    rfl
  have hle : volume K ≤ k * volume (ZSpan.fundamentalDomain b) := by
    rw [hint, ← setLIntegral_const]
    exact lintegral_mono fun x => hcount x
  have hFfin : volume (ZSpan.fundamentalDomain b) ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have h := hvol.trans hle
  push_cast at h
  rw [add_mul, one_mul] at h
  have h0 := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hFfin)).mp
    (h.trans_eq (add_zero _).symm)
  exact ZSpan.measure_fundamentalDomain_ne_zero b (le_antisymm h0 zero_le)

/-- The energy of one point of a finite part of a translate of `t H`. -/
private theorem site_bound (s : ℝ) (hs : 4 < s) (t : ℝ) (ht : 0 < t) (X : Finset E4) (x : E4)
    (hX : ∀ x' ∈ X, x - x' ∈ (fun v : E4 => t • v) '' H) :
    ∑ x' ∈ X.erase x, ‖x - x'‖ ^ (-s) ≤ t ^ (-s) * Estar fun r => r ^ (-s) := by
  have hsum : Summable fun v : Hnz => ‖(v : E4)‖ ^ (-s) := summable_H_subset (S := Hnz) (fun _ hv => hv.1) hs
  let F : E4 → ℝ := Set.indicator Hnz fun v => ‖v‖ ^ (-s)
  have hF : Summable F := summable_subtype_iff_indicator.mp hsum
  have hE : (Estar fun r => r ^ (-s)) = ∑' v, F v := tsum_subtype Hnz fun v => ‖v‖ ^ (-s)
  let ψ : E4 → E4 := fun x' => t⁻¹ • (x - x')
  have hψ : Function.Injective ψ := fun a b hab => by
    have h := smul_right_injective E4 (inv_ne_zero ht.ne') hab
    exact sub_right_injective h
  have hterm : ∀ x' ∈ X.erase x, ‖x - x'‖ ^ (-s) = t ^ (-s) * F (ψ x') := by
    intro x' hx'
    obtain ⟨v, hv, hvx⟩ := hX x' (Finset.mem_of_mem_erase hx')
    have hvx' : t • v = x - x' := hvx
    have hψv : ψ x' = v := by
      change t⁻¹ • (x - x') = v
      rw [← hvx', smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [smul_zero] at hvx'
      exact Finset.ne_of_mem_erase hx' (sub_eq_zero.mp hvx'.symm).symm
    have hmem : v ∈ Hnz := ⟨hv, hv0⟩
    rw [hψv, ← hvx', norm_smul, Real.norm_eq_abs, abs_of_pos ht, Real.mul_rpow ht.le (norm_nonneg _)]
    simp only [F, Set.indicator_of_mem hmem]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hE, ← Finset.sum_image (f := F) (g := ψ) fun a _ b _ h => hψ h]
  gcongr
  exact hF.sum_le_tsum _ fun v _ => Set.indicator_nonneg (fun v _ => by positivity) v

/-- Every measurable set of finite positive volume contains `N` points of a translate of a multiple of `H` whose cells have volume
`|K| / N`. Their Riesz energy is at most `N` times the energy of a lattice point. -/
theorem lattice_points_in_set (s : ℝ) (hs : 4 < s) (K : Set E4) (hK : MeasurableSet K) (h0 : volume K ≠ 0)
    (ht : volume K ≠ ⊤) (N : ℕ) (hN : 0 < N) :
    ∃ X : Finset E4, (X : Set E4) ⊆ K ∧ X.card = N ∧
      pairEnergy (fun r => r ^ (-s)) X ≤ N * (8 * N / (volume K).toReal) ^ (s / 4) * Estar (fun r => r ^ (-s)) := by
  have hv : 0 < (volume K).toReal := ENNReal.toReal_pos h0 ht
  set v : ℝ := (volume K).toReal
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 < v / (8 * N) := by positivity
  let t : ℝ := (v / (8 * N)) ^ (1 / 4 : ℝ)
  have htpos : 0 < t := by positivity
  have ht4 : t ^ 4 = v / (8 * N) := by
    change ((v / (8 * N)) ^ (1 / 4 : ℝ)) ^ 4 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  have hts : t ^ (-s) = (8 * N / v) ^ (s / 4) := by
    change ((v / (8 * N)) ^ (1 / 4 : ℝ)) ^ (-s) = _
    rw [← Real.rpow_mul hq.le, show 1 / 4 * -s = -(s / 4) by ring, Real.rpow_neg hq.le, ← Real.inv_rpow hq.le, inv_div]
  let b := hBasis t htpos
  have hcell : N * volume (ZSpan.fundamentalDomain b) = volume K := by
    have h1 : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (8 * t ^ 4) := by
      rw [← cellVol_hBasis t htpos, cellVol, ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne]
    rw [h1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN'.le, ← ENNReal.ofReal_toReal ht, ht4]
    congr 1
    change (N : ℝ) * (8 * (v / (8 * N))) = v
    field_simp
  obtain ⟨y, S, hScard, hSK⟩ := translate_with_points b K hK N hN hcell.le
  have hinj : Function.Injective fun g : Points b => (g : E4) + y := fun g g' h =>
    Subtype.ext (add_right_cancel h)
  refine ⟨S.image fun g : Points b => (g : E4) + y, ?_, by rw [Finset.card_image_of_injective S hinj, hScard], ?_⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    exact hSK g hg
  · have hdiff : ∀ x ∈ S.image fun g : Points b => (g : E4) + y, ∀ x' ∈ S.image fun g : Points b => (g : E4) + y,
        x - x' ∈ (fun v : E4 => t • v) '' H := by
      intro x hx x' hx'
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hx'
      rw [(scaledH_periodic t htpos).eq]
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      rw [sub_zero, add_sub_add_right_eq_sub]
      exact Submodule.sub_mem _ g.2 g'.2
    have h1 : pairEnergy (fun r => r ^ (-s)) (S.image fun g : Points b => (g : E4) + y) ≤
        ∑ _x ∈ S.image fun g : Points b => (g : E4) + y, t ^ (-s) * Estar fun r => r ^ (-s) :=
      Finset.sum_le_sum fun x hx => site_bound s hs t htpos _ x (hdiff x hx)
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_image_of_injective S hinj, hScard, nsmul_eq_mul, hts]
    ring

end D4Crystallization
