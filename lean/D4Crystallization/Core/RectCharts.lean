-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.RectBasics
public import D4Crystallization.Core.RectFrames

/-!
# Rectifiable sets, step 4: finitely many disjoint compact charts cover nearly everything
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Topology

private theorem lipschitz_image_le {n : ℕ} {φ : E4 → En n} {κ : ℝ≥0} (hφ : LipschitzWith κ φ) (S : Set E4) :
    (μHE[4] : Measure (En n)) (φ '' S) ≤ ENNReal.ofReal ((κ : ℝ) ^ 4) * volume S := by
  rw [← hausdorff_eq_volume]
  refine hausdorff_image_le κ.coe_nonneg fun x _ y _ => ?_
  simpa [dist_eq_norm] using hφ.dist_le_mul x y

/-- A compact 4-rectifiable set has finite Hausdorff measure. -/
theorem rect_measure_lt_top {n : ℕ} (A : Set (En n)) (hA : IsCompactRectifiable A) :
    (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) A < ⊤ := by
  obtain ⟨φ, κ, T, -, hφ, hT, rfl⟩ := lipschitz_param A hA
  exact (lipschitz_image_le hφ T).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT.measure_lt_top)

/-- The pieces without a chart have a small image. -/
private theorem flat_part {n : ℕ} {φ : E4 → En n} {T : Set E4} {ε : ℝ} {K : ℕ → Set E4} {M : ℕ → E4 ≃L[ℝ] E4} {J : Set ℕ}
    (h : Frames φ T ε K M J) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (μHE[4] : Measure (En n)) (⋃ i, ⋃ _ : i ∉ J, φ '' K i) ≤ ENNReal.ofReal (16 * ε) * volume T := by
  refine (measure_iUnion_le _).trans ?_
  have hterm (i : ℕ) : (μHE[4] : Measure (En n)) (⋃ _ : i ∉ J, φ '' K i) ≤ ENNReal.ofReal (16 * ε) * volume (K i) := by
    by_cases hi : i ∈ J
    · simp [hi]
    · simp only [hi, not_false_eq_true, Set.iUnion_true]
      refine (h.image_le hε i (K i) le_rfl).trans ?_
      rw [volume_linear_image, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      · calc (1 + ε) ^ 4 ≤ (1 + 1) ^ 4 := by gcongr
          _ = 16 := by norm_num
      · exact h.det i hi
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact h.tsum_volume_le

/-- Compact parts of finitely many disjoint measurable sets nearly fill their union. -/
theorem compact_parts {n : ℕ} (A : Set (En n)) (hfin : (μHE[4] : Measure (En n)) A ≠ ⊤) (B : ℕ → Set (En n))
    (hBm : ∀ i, MeasurableSet (B i)) (hBA : ∀ i, B i ⊆ A) (hBd : Pairwise (Function.onFun Disjoint B)) (r : ℝ) (hr : 0 < r) :
    ∃ (m : ℕ) (C : ℕ → Set (En n)), (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ B i) ∧
      (μHE[4] : Measure (En n)) ((⋃ i, B i) \ ⋃ i ∈ Finset.range m, C i) ≤ ENNReal.ofReal (2 * r) := by
  set μ : Measure (En n) := μHE[4]
  have hsum : ∑' i, μ (B i) ≠ ⊤ := by
    rw [← measure_iUnion hBd hBm]
    exact ne_top_of_le_ne_top hfin (measure_mono (Set.iUnion_subset hBA))
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_sum_nat_add _ hsum).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hr))).exists
  haveI : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hex (i : ℕ) : ∃ C ⊆ B i, IsCompact C ∧ μ (B i \ C) ≤ ENNReal.ofReal (r / (m + 1)) := by
    obtain ⟨C, hCB, hC, hlt⟩ := (hBm i).exists_isCompact_lt_add (μ := μ.restrict A) (measure_ne_top _ _)
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < r / ((m : ℝ) + 1))).ne'
    refine ⟨C, hCB, hC, ?_⟩
    rw [Measure.restrict_eq_self μ (hBA i), Measure.restrict_eq_self μ (hCB.trans (hBA i))] at hlt
    rw [measure_diff hCB hC.measurableSet.nullMeasurableSet
      (ne_top_of_le_ne_top hfin (measure_mono (hCB.trans (hBA i))))]
    exact tsub_le_iff_left.mpr hlt.le
  choose C hCB hC hCv using hex
  refine ⟨m, C, hC, hCB, ?_⟩
  have hsub : (⋃ i, B i) \ ⋃ i ∈ Finset.range m, C i ⊆ (⋃ i ∈ Finset.range m, B i \ C i) ∪ ⋃ k, B (k + m) := by
    rintro x ⟨hx, hxC⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    by_cases him : i < m
    · refine Or.inl (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr him, hi, fun h => hxC ?_⟩)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr him, h⟩
    · refine Or.inr (Set.mem_iUnion.mpr ⟨i - m, ?_⟩)
      rwa [Nat.sub_add_cancel (not_lt.mp him)]
  have h1 : μ (⋃ i ∈ Finset.range m, B i \ C i) ≤ ENNReal.ofReal r := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => hCv i).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : μ (⋃ k, B (k + m)) ≤ ENNReal.ofReal r := (measure_iUnion_le _).trans hm.le
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le, two_mul]

/-- Finitely many disjoint compact subsets with charts of distortion `ε` cover `A` up to measure `θ`. -/
theorem rect_charts {n : ℕ} (A : Set (En n)) (hA : IsCompactRectifiable A) (ε : ℝ) (hε : 0 < ε) (θ : ℝ≥0∞)
    (hθ : 0 < θ) :
    ∃ (m : ℕ) (C : Fin m → Set (En n)) (g : Fin m → En n → E4), (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ A) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ (∀ i, IsChart ε (C i) (g i)) ∧
      (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) (A \ ⋃ i, C i) < θ := by
  classical
  have hAfin := (rect_measure_lt_top A hA).ne
  obtain ⟨φ, κ, T, -, hφ, hT, hAT⟩ := lipschitz_param A hA
  -- `4 r ≤ θ`
  obtain ⟨r, hr, hrθ⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (4 * r) ≤ θ := by
    have h1 : min θ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have h2 : 0 < (min θ 1).toReal := ENNReal.toReal_pos (lt_min hθ one_pos).ne' h1
    refine ⟨(min θ 1).toReal / 4, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), ENNReal.ofReal_toReal h1]
    exact min_le_left _ _
  set v : ℝ := (volume T).toReal
  have hv : volume T = ENNReal.ofReal v := (ENNReal.ofReal_toReal hT.measure_lt_top.ne).symm
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  let δ : ℝ := min (min ε 1) (r / (16 * (v + 1)))
  have hδ : 0 < δ := by positivity
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδv : 16 * δ * v ≤ r := by
    have h1 : δ * (16 * (v + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨K, M, J, hF⟩ := exists_frames φ κ hφ T hT δ hδ
  let F : ℕ → Set (En n) := fun i => if i ∈ J then φ '' K i else ∅
  have hFm (i : ℕ) : MeasurableSet (F i) := by
    by_cases hi : i ∈ J
    · simpa only [F, hi, if_true] using ((hF.compact i).image hφ.continuous).measurableSet
    · simp [F, hi]
  have hFA (i : ℕ) : F i ⊆ A := by
    by_cases hi : i ∈ J
    · simp only [F, hi, if_true, hAT]
      exact Set.image_mono (hF.subset i)
    · simp [F, hi]
  obtain ⟨m, C, hC, hCB, hCv⟩ := compact_parts A hAfin (disjointed F) (MeasurableSet.disjointed hFm)
    (fun i => (disjointed_subset F i).trans (hFA i)) (disjoint_disjointed F) r hr
  have hCF (i : ℕ) : C i ⊆ F i := (hCB i).trans (disjointed_subset F i)
  have hpre (i : ℕ) (x : En n) (hx : x ∈ C i) : i ∈ J ∧ ∃ t ∈ K i, φ t = x := by
    have h := hCF i hx
    by_cases hi : i ∈ J
    · simp only [F, hi, if_true] at h
      exact ⟨hi, h⟩
    · simp [F, hi] at h
  choose! t ht using fun i x hx => (hpre i x hx).2
  refine ⟨m, fun i => C i, fun i x => M i (t i x), fun i => hC i, fun i => (hCF i).trans (hFA i), fun i j hij => ?_,
    fun i x hx y hy => ?_, ?_⟩
  · exact (disjoint_disjointed F (fun h => hij (Fin.ext h))).mono (hCB i) (hCB j)
  · obtain ⟨hx1, hx2⟩ := ht i x hx
    obtain ⟨hy1, hy2⟩ := ht i y hy
    have h1 := hF.upper i _ hx1 _ hy1
    have h2 := hF.lower i (hpre i x hx).1 _ hx1 _ hy1
    rw [hx2, hy2] at h1 h2
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩
  · have hsub : A \ ⋃ i : Fin m, C i ⊆ (φ '' (T \ ⋃ i, K i) ∪ ⋃ i, ⋃ _ : i ∉ J, φ '' K i) ∪
        ((⋃ i, disjointed F i) \ ⋃ i ∈ Finset.range m, C i) := by
      rintro x ⟨hx, hxC⟩
      rw [hAT] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      by_cases huK : u ∈ ⋃ i, K i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp huK
        by_cases hiJ : i ∈ J
        · refine Or.inr ⟨?_, fun h => hxC ?_⟩
          · rw [iUnion_disjointed]
            refine Set.mem_iUnion.mpr ⟨i, ?_⟩
            simp only [F, hiJ, if_true]
            exact Set.mem_image_of_mem φ hi
          · obtain ⟨k, hk, hkC⟩ := Set.mem_iUnion₂.mp h
            exact Set.mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hk⟩, hkC⟩
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hiJ, Set.mem_image_of_mem φ hi⟩))
      · exact Or.inl (Or.inl (Set.mem_image_of_mem φ ⟨hu, huK⟩))
    have h1 : (μHE[4] : Measure (En n)) (φ '' (T \ ⋃ i, K i)) = 0 := by
      have := lipschitz_image_le hφ (T \ ⋃ i, K i)
      rw [hF.null, mul_zero] at this
      exact le_antisymm this zero_le
    have h2 : (μHE[4] : Measure (En n)) (⋃ i, ⋃ _ : i ∉ J, φ '' K i) ≤ ENNReal.ofReal r := by
      refine (flat_part hF hδ.le hδ1).trans ?_
      rw [hv, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hδv
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ (0 + ENNReal.ofReal r) + ENNReal.ofReal (2 * r) := by
        gcongr
        exact (measure_union_le _ _).trans (add_le_add h1.le h2)
      _ = ENNReal.ofReal (3 * r) := by
        rw [zero_add, ← ENNReal.ofReal_add hr.le (by positivity)]
        congr 1
        ring
      _ < ENNReal.ofReal (4 * r) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      _ ≤ θ := hrθ

/-- A chart changes the measure of a compact piece by at most the factor `(1 + ε)⁴`. -/
theorem chart_volume {n : ℕ} (ε : ℝ) (hε : 0 < ε) (C : Set (En n)) (hC : IsCompact C) (g : En n → E4)
    (hg : IsChart ε C g) : IsCompact (g '' C) ∧
      volume (g '' C) ≤ ENNReal.ofReal ((1 + ε) ^ 4) * (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C ∧
      (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C ≤ ENNReal.ofReal ((1 + ε) ^ 4) * volume (g '' C) := by
  classical
  have h1ε : (0 : ℝ) ≤ 1 + ε := by positivity
  have hcont : ContinuousOn g C := (lipschitzOn_of_norm h1ε fun x hx y hy => (hg x hx y hy).2).continuousOn
  refine ⟨hC.image_of_continuousOn hcont, ?_, ?_⟩
  · rw [← hausdorff_eq_volume]
    exact hausdorff_image_le h1ε fun x hx y hy => (hg x hx y hy).2
  · have hinj : Set.InjOn g C := by
      intro x hx y hy hxy
      have h := (hg x hx y hy).1
      rw [hxy, sub_self, norm_zero, mul_zero] at h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    have himage : C = Function.invFunOn g C '' (g '' C) := by
      rw [Set.image_image]
      refine Set.Subset.antisymm (fun x hx => ⟨x, hx, hinj.leftInvOn_invFunOn hx⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      change Function.invFunOn g C (g x) ∈ C
      rwa [hinj.leftInvOn_invFunOn hx]
    conv_lhs => rw [himage]
    rw [← hausdorff_eq_volume]
    refine hausdorff_image_le h1ε ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy]
    exact (hg x hx y hy).1

end D4Crystallization
