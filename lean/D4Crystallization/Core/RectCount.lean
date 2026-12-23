-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.RectLinear
public import D4Crystallization.Core.RectPieces
public import D4Crystallization.Core.RectFrames

/-!
# Rectifiable sets, step 3: few separated points lie away from a compact subset of nearly full measure
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Topology

private def unitVol : ℝ := (volume (Metric.ball (0 : E4) 1)).toReal

private theorem unitVol_pos : 0 < unitVol :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- Small neighborhoods of a compact set have nearly its volume. -/
private theorem small_thickening (G : Set E4) (hG : IsCompact G) (τ : ℝ) (hτ : 0 < τ) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ0 → volume (Metric.thickening ρ G) ≠ ⊤ ∧
      (volume (Metric.thickening ρ G)).toReal ≤ (volume G).toReal + τ := by
  have hGfin : volume G ≠ ⊤ := hG.measure_lt_top.ne
  have hlim := tendsto_measure_thickening_of_isClosed (μ := (volume : Measure E4)) (s := G)
    ⟨1, one_pos, (hG.isBounded.thickening.measure_lt_top).ne⟩ hG.isClosed
  have hev := hlim.eventually (gt_mem_nhds (ENNReal.lt_add_right hGfin (ENNReal.ofReal_pos.mpr hτ).ne'))
  obtain ⟨i, hi, hball⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  refine ⟨i, hi, fun ρ hρ hρi => ?_⟩
  have h1 := (hball ⟨hρ, hρi⟩).le
  have h2 : volume G + ENNReal.ofReal τ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hGfin, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top h2 h1, ?_⟩
  have h3 := ENNReal.toReal_mono h2 h1
  rwa [ENNReal.toReal_add hGfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hτ.le] at h3

private theorem finite_min (S : Finset ℕ) (h : ℕ → ℝ) (hpos : ∀ i, 0 < h i) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i ∈ S, ρ ≤ h i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨ρ, hρ, hle⟩ := ih
    refine ⟨min ρ (h a), lt_min hρ (hpos a), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle i hi)

variable {n : ℕ} {φ : E4 → En n} {T : Set E4} {ε : ℝ} {K : ℕ → Set E4} {M : ℕ → E4 ≃L[ℝ] E4} {J : Set ℕ}

/-- Few separated points lie near the image of a flat piece. -/
private theorem flat_count (h : Frames φ T ε K M J) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (i : ℕ) (hi : i ∉ J) (τ : ℝ) (hτ : 0 < τ) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 → ∀ Y : Finset (En n), (∀ x ∈ Y, ∃ k ∈ K i, ‖x - φ k‖ ≤ r / 8) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → r ≤ ‖x - y‖) →
      Y.card * (r ^ 4 * unitVol) ≤ 1000 * (ε * (volume (K i)).toReal + τ) := by
  obtain ⟨ρ0, hρ0, hthick⟩ := small_thickening (M i '' K i) ((h.compact i).image (M i).continuous) τ hτ
  refine ⟨ρ0, hρ0, fun r hr hr0 Y hnear hsep => ?_⟩
  have ha : 0 < 3 * r / 16 := by positivity
  obtain ⟨hfin, hvol⟩ := hthick (3 * r / 16) ha (by linarith)
  choose! k hkK hkd using hnear
  have hsep' : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 * (3 * r / 16) ≤ ‖M i (k x) - M i (k y)‖ := by
    intro x hx y hy hxy
    have h1 := hsep x hx y hy hxy
    have h2 := h.upper i _ (hkK x hx) _ (hkK y hy)
    have h3 : (1 + ε) * ‖M i (k x) - M i (k y)‖ ≤ 2 * ‖M i (k x) - M i (k y)‖ := by gcongr; linarith
    have h4 := norm_add_le (x - φ (k x)) (φ (k x) - φ (k y))
    have h5 := norm_add_le (x - φ (k x) + (φ (k x) - φ (k y))) (φ (k y) - y)
    rw [show x - φ (k x) + (φ (k x) - φ (k y)) + (φ (k y) - y) = x - y by abel] at h5
    have h6 := hkd x hx
    have h7 := hkd y hy
    rw [norm_sub_rev] at h7
    linarith
  have h1 := packing_count Y (fun x => M i (k x)) _ ha _ hfin hsep'
    fun x hx => Metric.ball_subset_thickening (Set.mem_image_of_mem _ (hkK x hx)) _
  have h2 : (volume (M i '' K i)).toReal ≤ ε * (volume (K i)).toReal := by
    rw [volume_linear_image, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    gcongr
    exact h.det i hi
  have h3 : Y.card * ((3 * r / 16) ^ 4 * unitVol) ≤ ε * (volume (K i)).toReal + τ := h1.trans (hvol.trans (by linarith))
  have h4 : 0 ≤ Y.card * (r ^ 4 * unitVol) := by have := unitVol_pos; positivity
  have h5 : Y.card * ((3 * r / 16) ^ 4 * unitVol) = 81 / 65536 * (Y.card * (r ^ 4 * unitVol)) := by ring
  rw [h5] at h3
  linarith

/-- Few separated points of `T` lie away from a compact subset. -/
private theorem rest_count (hT : IsCompact T) (W : Set E4) (hW : IsCompact W) (hWT : W ⊆ T) (κ : ℝ) (hκ : 1 ≤ κ) (τ : ℝ)
    (hτ : 0 < τ) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 → ∀ (Y : Finset (En n)) (t : En n → E4), (∀ x ∈ Y, t x ∈ T) →
      (∀ x ∈ Y, ∀ u ∈ W, r / (8 * κ) ≤ ‖t x - u‖) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → r / κ ≤ ‖t x - t y‖) →
      Y.card * (r ^ 4 * unitVol) ≤ 65536 * κ ^ 4 * ((volume (T \ W)).toReal + τ) := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨ρ0, hρ0, hthick⟩ := small_thickening T hT τ hτ
  refine ⟨ρ0, hρ0, fun r hr hr0 Y t htT hfar hsep => ?_⟩
  have ha : 0 < r / (16 * κ) := by positivity
  have har : r / (16 * κ) ≤ r := div_le_self hr.le (by linarith)
  have h2a : 2 * (r / (16 * κ)) = r / (8 * κ) := by field_simp; ring
  obtain ⟨hfin, hvol⟩ := hthick (r / (16 * κ)) ha (by linarith)
  have hWfin : volume W ≠ ⊤ := hW.measure_lt_top.ne
  have hTfin : volume T ≠ ⊤ := hT.measure_lt_top.ne
  have hWth : W ⊆ Metric.thickening (r / (16 * κ)) T := hWT.trans (Metric.self_subset_thickening ha T)
  have h1 := packing_count Y t _ ha (Metric.thickening (r / (16 * κ)) T \ W)
    (ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset))
    (fun x hx y hy hxy => by
      rw [h2a]
      refine le_trans ?_ (hsep x hx y hy hxy)
      gcongr
      linarith)
    (fun x hx z hz => ⟨Metric.ball_subset_thickening (htT x hx) _ hz, fun hzW => by
      have h3 := hfar x hx z hzW
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
      linarith⟩)
  have hd1 : (volume (Metric.thickening (r / (16 * κ)) T \ W)).toReal =
      (volume (Metric.thickening (r / (16 * κ)) T)).toReal - (volume W).toReal := by
    rw [measure_diff hWth hW.measurableSet.nullMeasurableSet hWfin, ENNReal.toReal_sub_of_le (measure_mono hWth) hfin]
  have hd2 : (volume (T \ W)).toReal = (volume T).toReal - (volume W).toReal := by
    rw [measure_diff hWT hW.measurableSet.nullMeasurableSet hWfin, ENNReal.toReal_sub_of_le (measure_mono hWT) hTfin]
  have h3 : Y.card * ((r / (16 * κ)) ^ 4 * unitVol) ≤ (volume (T \ W)).toReal + τ := h1.trans (by linarith)
  calc Y.card * (r ^ 4 * unitVol) = 65536 * κ ^ 4 * (Y.card * ((r / (16 * κ)) ^ 4 * unitVol)) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- Finitely many pieces miss a small volume. -/
private theorem finite_pieces (h : Frames φ T ε K M J) (hT : IsCompact T) (τ : ℝ) (hτ : 0 < τ) :
    ∃ m : ℕ, volume (T \ ⋃ i ∈ Finset.range m, K i) ≤ ENNReal.ofReal τ := by
  have hsum : ∑' i, volume (K i) ≠ ⊤ := ne_top_of_le_ne_top hT.measure_lt_top.ne h.tsum_volume_le
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_sum_nat_add _ hsum).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hτ))).exists
  refine ⟨m, ?_⟩
  have hsub : T \ ⋃ i ∈ Finset.range m, K i ⊆ (T \ ⋃ i, K i) ∪ ⋃ k, K (k + m) := by
    rintro x ⟨hx, hxK⟩
    by_cases hall : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hall
      have him : m ≤ i := not_lt.mp fun hlt => hxK (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hi⟩)
      exact Or.inr (Set.mem_iUnion.mpr ⟨i - m, by rwa [Nat.sub_add_cancel him]⟩)
    · exact Or.inl ⟨hx, hall⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal τ := add_le_add h.null.le ((measure_iUnion_le _).trans hm.le)
    _ = ENNReal.ofReal τ := zero_add _

/-- A part of a chart piece is small if its image is small. -/
private theorem part_volume (h : Frames φ T ε K M J) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (i : ℕ) (hi : i ∈ J) (B : Set E4)
    (hB : B ⊆ K i) : volume B ≤
      ENNReal.ofReal (16 * |LinearMap.det ((M i).symm : E4 →ₗ[ℝ] E4)|) * (μHE[4] : Measure (En n)) (φ '' B) := by
  have h1 : B = (M i).symm '' (M i '' B) := by
    rw [Set.image_image]
    simp
  conv_lhs => rw [h1]
  rw [volume_linear_image, mul_comm (16 : ℝ), ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  gcongr
  refine (h.volume_le hε hi B hB).trans ?_
  gcongr
  calc (1 + ε) ^ 4 ≤ (1 + 1) ^ 4 := by gcongr
    _ = 16 := by norm_num

/-- If the compact set `K ⊆ A` misses little of the Hausdorff measure of `A`, then for small `r` a set of points of `A` with
distances at least `r` from each other and from `K` has at most `θ r^{-4}` points. -/
theorem remainder_count {n : ℕ} (A : Set (En n)) (hA : IsCompactRectifiable A) (θ : ℝ) (hθ : 0 < θ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ K : Set (En n), IsCompact K → K ⊆ A →
      (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) (A \ K) < δ →
      ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 → ∀ X : Finset (En n), (X : Set (En n)) ⊆ A →
        (∀ x ∈ X, ∀ y ∈ K, r ≤ ‖x - y‖) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x - y‖) → (X.card : ℝ) * r ^ 4 ≤ θ := by
  classical
  obtain ⟨φ, κ, T, hκ, hφ, hT, hAT⟩ := lipschitz_param A hA
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hω := unitVol_pos
  set v : ℝ := (volume T).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  set D₀ : ℝ := 65536 * (κ : ℝ) ^ 4
  have hD₀ : 1000 ≤ D₀ := by
    have : (1 : ℝ) ≤ (κ : ℝ) ^ 4 := one_le_pow₀ hκ1
    simp only [D₀]
    linarith
  have hD₀p : 0 < D₀ := by linarith
  let ε : ℝ := min 1 (θ * unitVol / (2 * D₀ * (v + 1)))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεv : D₀ * (ε * v) ≤ θ * unitVol / 2 := by
    have h1 : ε * (2 * D₀ * (v + 1)) ≤ θ * unitVol := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_pos hε hD₀p]
  let τ : ℝ := θ * unitVol / (8 * D₀)
  have hτ : 0 < τ := by positivity
  have hτD : D₀ * (4 * τ) = θ * unitVol / 2 := by simp only [τ]; field_simp; ring
  obtain ⟨K₀, M, J, hF⟩ := exists_frames φ κ hφ T hT ε hε
  obtain ⟨m, hm⟩ := finite_pieces hF hT τ hτ
  let c : ℕ → ℝ := fun i => 16 * |LinearMap.det ((M i).symm : E4 →ₗ[ℝ] E4)|
  have hc (i : ℕ) : 0 ≤ c i := by positivity
  have hcs : 0 ≤ ∑ i ∈ Finset.range m, c i := Finset.sum_nonneg fun i _ => hc i
  refine ⟨ENNReal.ofReal (τ / (∑ i ∈ Finset.range m, c i + 1)), ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  intro K hK hKA hKδ
  -- the part of `T` that is accounted for
  let L : Set E4 := T ∩ φ ⁻¹' K
  have hL : IsCompact L := hT.inter_right (hK.isClosed.preimage hφ.continuous)
  let D : Finset ℕ := (Finset.range m).filter fun i => i ∉ J
  let W : Set E4 := L ∪ ⋃ i ∈ D, K₀ i
  have hW : IsCompact W := hL.union (D.isCompact_biUnion fun i _ => hF.compact i)
  have hWT : W ⊆ T := Set.union_subset Set.inter_subset_left (Set.iUnion₂_subset fun i _ => hF.subset i)
  have hrest : volume (T \ W) ≤ ENNReal.ofReal (2 * τ) := by
    have hsub : T \ W ⊆ (T \ ⋃ i ∈ Finset.range m, K₀ i) ∪ ⋃ i ∈ (Finset.range m).filter fun i => i ∈ J, K₀ i \ L := by
      rintro x ⟨hx, hxW⟩
      by_cases hall : x ∈ ⋃ i ∈ Finset.range m, K₀ i
      · obtain ⟨i, him, hi⟩ := Set.mem_iUnion₂.mp hall
        by_cases hiJ : i ∈ J
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨him, hiJ⟩, hi, fun h => hxW (Or.inl h)⟩)
        · exact absurd (Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨him, hiJ⟩, hi⟩)) hxW
      · exact Or.inl ⟨hx, hall⟩
    have hpart : volume (⋃ i ∈ (Finset.range m).filter fun i => i ∈ J, K₀ i \ L) ≤ ENNReal.ofReal τ := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have h1 : ∀ i ∈ (Finset.range m).filter fun i => i ∈ J, volume (K₀ i \ L) ≤
          ENNReal.ofReal (c i * (τ / (∑ i ∈ Finset.range m, c i + 1))) := by
        intro i hi
        refine (part_volume hF hε.le hε1 i (Finset.mem_filter.mp hi).2 _ Set.diff_subset).trans ?_
        rw [ENNReal.ofReal_mul (hc i)]
        gcongr
        refine (measure_mono ?_).trans hKδ.le
        rintro _ ⟨u, ⟨hu, huL⟩, rfl⟩
        refine ⟨by rw [hAT]; exact Set.mem_image_of_mem φ (hF.subset i hu), fun h => huL ⟨hF.subset i hu, h⟩⟩
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc i) (by positivity), ← Finset.sum_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ∑ i ∈ (Finset.range m).filter (fun i => i ∈ J), c i ≤ ∑ i ∈ Finset.range m, c i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hc i
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal τ + ENNReal.ofReal τ := add_le_add hm hpart
      _ = ENNReal.ofReal (2 * τ) := by rw [← ENNReal.ofReal_add hτ.le hτ.le, two_mul]
  have hrest' : (volume (T \ W)).toReal ≤ 2 * τ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrest
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  -- the scales
  obtain ⟨r1, hr1, hrestc⟩ := rest_count (n := n) hT W hW hWT κ hκ1 τ hτ
  have hflat (i : ℕ) : ∃ r0 : ℝ, 0 < r0 ∧ (i ∉ J → ∀ r : ℝ, 0 < r → r < r0 → ∀ Y : Finset (En n),
      (∀ x ∈ Y, ∃ k ∈ K₀ i, ‖x - φ k‖ ≤ r / 8) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → r ≤ ‖x - y‖) →
      Y.card * (r ^ 4 * unitVol) ≤ 1000 * (ε * (volume (K₀ i)).toReal + τ / (m + 1))) := by
    by_cases hi : i ∈ J
    · exact ⟨1, one_pos, fun h => absurd hi h⟩
    · obtain ⟨r0, hr0, h⟩ := flat_count hF hε.le hε1 i hi (τ / (m + 1)) (by positivity)
      exact ⟨r0, hr0, fun _ => h⟩
  choose r2 hr2 hflatc using hflat
  obtain ⟨ρ, hρ, hρle⟩ := finite_min D r2 hr2
  refine ⟨min r1 ρ, lt_min hr1 hρ, fun r hr hrr X hXA hXK hXsep => ?_⟩
  have hpre : ∀ x ∈ X, ∃ t ∈ T, φ t = x := fun x hx => by
    have h := hXA hx
    rw [hAT] at h
    exact h
  choose! t htT htx using hpre
  have hlip (a b : E4) : ‖φ a - φ b‖ ≤ κ * ‖a - b‖ := by simpa [dist_eq_norm] using hφ.dist_le_mul a b
  have hκ0 : (0 : ℝ) < κ := by linarith
  let near : ℕ → En n → Prop := fun i x => ∃ k ∈ K₀ i, ‖t x - k‖ ≤ r / (8 * κ)
  let Xb : Finset (En n) := X.filter fun x => ∀ i ∈ D, ¬ near i x
  have hcover : X ⊆ Xb ∪ D.biUnion fun i => X.filter (near i) := by
    intro x hx
    by_cases h : ∀ i ∈ D, ¬ near i x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · push Not at h
      obtain ⟨i, hi, hn⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hx, hn⟩⟩)
  have hcard : (X.card : ℝ) ≤ Xb.card + ∑ i ∈ D, ((X.filter (near i)).card : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast h1
  have hb : Xb.card * (r ^ 4 * unitVol) ≤ D₀ * (3 * τ) := by
    refine (hrestc r hr (hrr.trans_le (min_le_left _ _)) Xb t (fun x hx => htT x (Finset.mem_filter.mp hx).1) ?_ ?_).trans ?_
    · intro x hx u hu
      obtain ⟨hxX, hxn⟩ := Finset.mem_filter.mp hx
      rcases hu with hu | hu
      · have h0 := hXK x hxX _ hu.2
        have h1 := hlip (t x) u
        rw [htx x hxX] at h1
        have h2 : 0 ≤ (κ : ℝ) * ‖t x - u‖ := mul_nonneg hκ0.le (norm_nonneg _)
        rw [div_le_iff₀ (by positivity)]
        linarith
      · obtain ⟨i, hi, hui⟩ := Set.mem_iUnion₂.mp hu
        have h1 := hxn i hi
        by_contra hlt
        exact h1 ⟨u, hui, (not_le.mp hlt).le⟩
    · intro x hx y hy hxy
      have hxX := (Finset.mem_filter.mp hx).1
      have hyX := (Finset.mem_filter.mp hy).1
      have h1 := hXsep x hxX y hyX hxy
      rw [div_le_iff₀ hκ0]
      have h2 := hlip (t x) (t y)
      rw [htx x hxX, htx y hyX] at h2
      linarith
    · change D₀ * ((volume (T \ W)).toReal + τ) ≤ D₀ * (3 * τ)
      gcongr
      linarith
  have hf : ∑ i ∈ D, ((X.filter (near i)).card : ℝ) * (r ^ 4 * unitVol) ≤ 1000 * (ε * v + τ) := by
    have h1 : ∀ i ∈ D, ((X.filter (near i)).card : ℝ) * (r ^ 4 * unitVol) ≤
        1000 * (ε * (volume (K₀ i)).toReal + τ / (m + 1)) := by
      intro i hi
      refine hflatc i (Finset.mem_filter.mp hi).2 r hr (hrr.trans_le ((min_le_right _ _).trans (hρle i hi))) _ ?_ ?_
      · intro x hx
        obtain ⟨hxX, k, hk, hxk⟩ := Finset.mem_filter.mp hx
        refine ⟨k, hk, ?_⟩
        have h2 := hlip (t x) k
        rw [htx x hxX] at h2
        refine h2.trans ?_
        calc (κ : ℝ) * ‖t x - k‖ ≤ κ * (r / (8 * κ)) := by gcongr
          _ = r / 8 := by field_simp
      · exact fun x hx y hy hxy => hXsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ D, (volume (K₀ i)).toReal ≤ v := by
      rw [← ENNReal.toReal_sum fun i _ => (hF.compact i).measure_lt_top.ne]
      refine ENNReal.toReal_mono hT.measure_lt_top.ne ?_
      exact (ENNReal.sum_le_tsum D).trans hF.tsum_volume_le
    have h3 : (D.card : ℝ) * (τ / (m + 1)) ≤ τ := by
      have h4 : (D.card : ℝ) ≤ m := by
        have := Finset.card_filter_le (Finset.range m) fun i => i ∉ J
        rw [Finset.card_range] at this
        exact_mod_cast this
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    gcongr
  have hfinal : (X.card * r ^ 4) * unitVol ≤ θ * unitVol := by
    have hP : 0 ≤ r ^ 4 * unitVol := by positivity
    have h1 : (X.card : ℝ) * (r ^ 4 * unitVol) ≤
        Xb.card * (r ^ 4 * unitVol) + ∑ i ∈ D, ((X.filter (near i)).card : ℝ) * (r ^ 4 * unitVol) := by
      rw [← Finset.sum_mul, ← add_mul]
      gcongr
    have h2 : 1000 * (ε * v + τ) ≤ D₀ * (ε * v + τ) := by
      have : 0 ≤ ε * v + τ := by positivity
      gcongr
    nlinarith
  exact le_of_mul_le_mul_right hfinal hω

end D4Crystallization
