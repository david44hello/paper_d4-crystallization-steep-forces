-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.RectCharts

/-!
# Rectifiable sets, step 5: charts on which the weight is nearly constant
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Topology

private theorem rpow_anti {a b : ℝ≥0∞} (h : a ≤ b) {p : ℝ} (hp : 0 ≤ p) : b ^ (-p) ≤ a ^ (-p) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h hp)

private theorem rpow_back {s : ℝ} (hs : 4 < s) (a : ℝ≥0∞) : (a ^ (-4 / s)) ^ (-s / 4) = a := by
  rw [← ENNReal.rpow_mul, show -4 / s * (-s / 4) = 1 by field_simp, ENNReal.rpow_one]

/-- A CPD-weight is bounded below by a positive constant for all pairs of near points. -/
theorem weight_pos_near {n : ℕ} (A : Set (En n)) (hA : IsCompactRectifiable A) (w : En n → En n → ℝ≥0∞)
    (hw : IsCPDWeight A w) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 < r ∧ ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ < r → ENNReal.ofReal κ ≤ w x y := by
  obtain ⟨G, hG, hdiag, κ₀, hκ₀, hle⟩ := hw.pos_near_diag
  have hD : IsCompact ((fun x : En n => (x, x)) '' A) := hA.1.image (by fun_prop)
  obtain ⟨r, hr, hsub⟩ := hD.exists_thickening_subset_open hG (by rintro _ ⟨x, hx, rfl⟩; exact hdiag x hx)
  have h1 : min κ₀ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min κ₀ 1).toReal, r, ENNReal.toReal_pos (lt_min hκ₀ one_pos).ne' h1, hr, fun x hx y hy hxy => ?_⟩
  rw [ENNReal.ofReal_toReal h1]
  refine (min_le_left _ _).trans (hle (x, y) ⟨hsub ?_, hx, hy⟩)
  refine Metric.mem_thickening_iff.mpr ⟨(x, x), Set.mem_image_of_mem _ hx, ?_⟩
  rw [Prod.dist_eq, dist_self, dist_comm, dist_eq_norm]
  exact max_lt hr hxy

/-- `w(x, x)^{-4/s}` is bounded on `A`. -/
private theorem diag_bound {n : ℕ} {s : ℝ} (hs : 4 < s) (A : Set (En n)) (hA : IsCompactRectifiable A)
    (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w) : ∃ q : ℝ, 0 ≤ q ∧ ∀ x ∈ A, w x x ^ (-4 / s) ≤ ENNReal.ofReal q := by
  obtain ⟨κ, r, hκ, hr, h⟩ := weight_pos_near A hA w hw
  refine ⟨κ ^ (-4 / s), by positivity, fun x hx => ?_⟩
  rw [← ENNReal.ofReal_rpow_of_pos hκ, neg_div]
  exact rpow_anti (h x hx x hx (by simpa using hr)) (by positivity)

/-- The weighted Hausdorff measure of a compact 4-rectifiable set is finite. -/
theorem weightedHausdorff_lt_top {n : ℕ} (s : ℝ) (hs : 4 < s) (A : Set (En n)) (hA : IsCompactRectifiable A)
    (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w) : weightedHausdorff s w A < ⊤ := by
  obtain ⟨q, -, hq⟩ := diag_bound hs A hA w hw
  refine (setLIntegral_mono' hA.1.measurableSet hq).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (rect_measure_lt_top A hA)

/-- Near a point where the weight is continuous, `w(x, y)^{-4/s}` is nearly constant. -/
private theorem local_radius {n : ℕ} {s : ℝ} {A : Set (En n)} {w : En n → En n → ℝ≥0∞} {x : En n}
    (hcont : ContinuousWithinAt (fun q : En n × En n => w q.1 q.2) (A ×ˢ A) (x, x))
    (hfin : w x x ^ (-4 / s) ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ A, ∀ y' ∈ A, dist y x < 2 * r → dist y' x < 2 * r →
      w y y' ^ (-4 / s) ≤ ENNReal.ofReal ((w x x ^ (-4 / s)).toReal + ε) ∧
        ENNReal.ofReal ((w x x ^ (-4 / s)).toReal - ε) ≤ w y y' ^ (-4 / s) := by
  have h1 : ContinuousWithinAt (fun q : En n × En n => w q.1 q.2 ^ (-4 / s)) (A ×ˢ A) (x, x) :=
    (ENNReal.continuous_rpow_const (y := -4 / s)).continuousAt.comp_continuousWithinAt hcont
  have h2 := h1 (ENNReal.Icc_mem_nhds hfin (ENNReal.ofReal_pos.mpr hε).ne')
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h2
  refine ⟨R / 2, by positivity, fun y hy y' hy' hyx hyx' => ?_⟩
  have hmem : (y, y') ∈ Metric.ball (x, x) R ∩ A ×ˢ A := by
    refine ⟨?_, hy, hy'⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [mul_div_cancel₀] using hyx) (by simpa [mul_div_cancel₀] using hyx')
  obtain ⟨h3, h4⟩ := hsub hmem
  constructor
  · rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hfin]
    exact h4
  · rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_toReal hfin]
    exact h3

/-- The integral of a nearly constant function. -/
private theorem integral_piece {n : ℕ} (μ : Measure (En n)) (C : Set (En n)) (hC : MeasurableSet C) (hfin : μ C ≠ ⊤)
    (q : En n → ℝ≥0∞) (b ε : ℝ) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (h : ∀ x ∈ C, q x ≤ ENNReal.ofReal (b + ε) ∧ ENNReal.ofReal (b - ε) ≤ q x) :
    ∫⁻ x in C, q x ∂μ ≠ ⊤ ∧ |b * (μ C).toReal - (∫⁻ x in C, q x ∂μ).toReal| ≤ ε * (μ C).toReal := by
  have h1 : ∫⁻ x in C, q x ∂μ ≤ ENNReal.ofReal (b + ε) * μ C := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hC fun x hx => (h x hx).1
  have h2 : ENNReal.ofReal (b - ε) * μ C ≤ ∫⁻ x in C, q x ∂μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hC fun x hx => (h x hx).2
  have h3 : ENNReal.ofReal (b + ε) * μ C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have h4 : ∫⁻ x in C, q x ∂μ ≠ ⊤ := ne_top_of_le_ne_top h3 h1
  refine ⟨h4, ?_⟩
  have h5 := ENNReal.toReal_mono h3 h1
  have h6 := ENNReal.toReal_mono h4 h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at h6
  have h7 : (b - ε) * (μ C).toReal ≤ max (b - ε) 0 * (μ C).toReal := by gcongr; exact le_max_left _ _
  rw [abs_le]
  constructor <;> linarith

/-- The integral over `A` is near the sum over disjoint pieces that nearly fill `A`. -/
private theorem integral_sum {n : ℕ} (μ : Measure (En n)) (A : Set (En n)) (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    (q : En n → ℝ≥0∞) (Q : ℝ) (hQ : 0 ≤ Q) (hq : ∀ x ∈ A, q x ≤ ENNReal.ofReal Q) (m : ℕ) (C : Fin m → Set (En n))
    (hC : ∀ i, MeasurableSet (C i)) (hCA : ∀ i, C i ⊆ A) (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (ε r : ℝ) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (h : ∀ i, ∀ x ∈ C i, q x ≤ ENNReal.ofReal (b i + ε) ∧ ENNReal.ofReal (b i - ε) ≤ q x)
    (hrest : μ (A \ ⋃ i, C i) ≤ ENNReal.ofReal r) :
    |∑ i, b i * (μ (C i)).toReal - (∫⁻ x in A, q x ∂μ).toReal| ≤ ε * (μ A).toReal + Q * r := by
  have hCfin (i : Fin m) : μ (C i) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (hCA i))
  have hD : MeasurableSet (⋃ i, C i) := MeasurableSet.iUnion hC
  have hDA : A ∩ ⋃ i, C i = ⋃ i ∈ Finset.univ, C i := by
    rw [Set.inter_eq_right.mpr (Set.iUnion_subset hCA)]
    simp
  have hsplit : ∫⁻ x in A, q x ∂μ = ∑ i, ∫⁻ x in C i, q x ∂μ + ∫⁻ x in A \ ⋃ i, C i, q x ∂μ := by
    rw [← lintegral_inter_add_diff q A hD, hDA,
      lintegral_biUnion_finset (fun i _ j _ hij => hdisj i j hij) fun i _ => hC i]
  have hR : ∫⁻ x in A \ ⋃ i, C i, q x ∂μ ≤ ENNReal.ofReal (Q * r) := by
    refine (setLIntegral_mono' (hA.diff hD) fun x hx => hq x hx.1).trans ?_
    rw [setLIntegral_const, ENNReal.ofReal_mul hQ]
    gcongr
  have hR' : ∫⁻ x in A \ ⋃ i, C i, q x ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  have hRr : (∫⁻ x in A \ ⋃ i, C i, q x ∂μ).toReal ≤ Q * r := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hp (i : Fin m) := integral_piece μ (C i) (hC i) (hCfin i) q (b i) ε (hb i) hε (h i)
  have hsum : ∑ i, (μ (C i)).toReal ≤ (μ A).toReal := by
    rw [← ENNReal.toReal_sum fun i _ => hCfin i, ← measure_biUnion_finset (fun i _ j _ hij => hdisj i j hij) fun i _ => hC i]
    refine ENNReal.toReal_mono hfin (measure_mono ?_)
    exact Set.iUnion₂_subset fun i _ => hCA i
  rw [hsplit, ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun i _ => (hp i).1) hR',
    ENNReal.toReal_sum fun i _ => (hp i).1]
  have h1 : |∑ i, b i * (μ (C i)).toReal - ∑ i, (∫⁻ x in C i, q x ∂μ).toReal| ≤ ε * (μ A).toReal := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (hp i).2).trans ?_)
    rw [← Finset.mul_sum]
    gcongr
  have h2 : 0 ≤ (∫⁻ x in A \ ⋃ i, C i, q x ∂μ).toReal := ENNReal.toReal_nonneg
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- The decomposition of a compact 4-rectifiable set for a CPD-weight. The sum over the pieces is near the weighted measure. -/
theorem rect_decomposition {n : ℕ} (s : ℝ) (hs : 4 < s) (A : Set (En n)) (hA : IsCompactRectifiable A)
    (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w) (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (hθ : 0 < θ) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ (m : ℕ) (C : Fin m → Set (En n)) (g : Fin m → En n → E4) (b : Fin m → ℝ) (ρ : ℝ), ChartPieces s ε A w C g b ρ ∧
      (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) (A \ ⋃ i, C i) < δ ∧
      |∑ i, b i * ((Measure.euclideanHausdorffMeasure 4 : Measure (En n)) (C i)).toReal -
        (weightedHausdorff s w A).toReal| ≤ θ := by
  classical
  have hAm := hA.1.measurableSet
  have hAfin := (rect_measure_lt_top A hA).ne
  obtain ⟨Q, hQ, hQb⟩ := diag_bound hs A hA w hw
  set μ : Measure (En n) := Measure.euclideanHausdorffMeasure 4 with hμ
  set a : ℝ := (μ A).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  -- the small numbers
  let ε₁ : ℝ := min ε (θ / (2 * (a + 1)))
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  have hε₁θ : ε₁ * a ≤ θ / 2 := by
    have h1 : ε₁ * (2 * (a + 1)) ≤ θ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨r, hr, hrδ, hrθ⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (4 * r) ≤ δ ∧ Q * (4 * r) ≤ θ / 2 := by
    have h1 : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have h2 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' h1
    refine ⟨min ((min δ 1).toReal / 4) (θ / (8 * (Q + 1))), by positivity, ?_, ?_⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal (q := (min δ 1).toReal) ?_) ?_
      · linarith [min_le_left ((min δ 1).toReal / 4) (θ / (8 * (Q + 1)))]
      · rw [ENNReal.ofReal_toReal h1]
        exact min_le_left _ _
    · have h3 : min ((min δ 1).toReal / 4) (θ / (8 * (Q + 1))) * (8 * (Q + 1)) ≤ θ :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have h4 : 0 < min ((min δ 1).toReal / 4) (θ / (8 * (Q + 1))) := by positivity
      nlinarith
  -- points where the weight is continuous, and their radii
  let G : Set (En n) := {x | x ∈ A ∧ ContinuousWithinAt (fun q : En n × En n => w q.1 q.2) (A ×ˢ A) (x, x)}
  have hGnull : μ (A \ G) = 0 := by
    have h1 := (ae_restrict_iff' hAm).mp hw.continuous_diag
    refine measure_mono_null ?_ (ae_iff.mp h1)
    exact fun x hx h => hx.2 ⟨hx.1, h hx.1⟩
  have hqfin : ∀ x ∈ A, w x x ^ (-4 / s) ≠ ⊤ := fun x hx => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQb x hx)
  choose! R hR hRb using fun (x : En n) (hx : x ∈ G) => local_radius hx.2 (hqfin x hx.1) ε₁ hε₁
  obtain ⟨t, htc, htG, htcover⟩ := (HereditarilyLindelofSpace.isLindelof G).elim_nhds_subcover
    (fun x => Metric.ball x (R x)) fun x hx => Metric.ball_mem_nhds x (hR x hx)
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp htc
  let U : ℕ → Set (En n) := fun k => if f k ∈ G then Metric.ball (f k) (R (f k)) else ∅
  have hUm (k : ℕ) : MeasurableSet (U k) := by
    by_cases hk : f k ∈ G
    · simpa only [U, hk, if_true] using measurableSet_ball
    · simp [U, hk]
  have hU (k : ℕ) (x : En n) (hx : x ∈ U k) : f k ∈ G ∧ dist x (f k) < R (f k) := by
    by_cases hk : f k ∈ G
    · simp only [U, hk, if_true] at hx
      exact ⟨hk, hx⟩
    · simp [U, hk] at hx
  have hUcover : G ⊆ ⋃ k, U k := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (htcover hx)
    obtain ⟨k, rfl⟩ := hf hy
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    simpa only [U, htG _ hy, if_true] using hxy
  -- the charts, cut along the balls
  obtain ⟨m₀, C₀, g₀, hC₀c, hC₀A, hC₀d, hC₀g, hC₀v⟩ := rect_charts A hA ε hε (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
  let B : ℕ → Set (En n) := fun j =>
    if h : j.unpair.1 < m₀ then C₀ ⟨j.unpair.1, h⟩ ∩ disjointed U j.unpair.2 else ∅
  have hBmem (j : ℕ) (x : En n) (hx : x ∈ B j) :
      ∃ h : j.unpair.1 < m₀, x ∈ C₀ ⟨j.unpair.1, h⟩ ∧ x ∈ disjointed U j.unpair.2 := by
    by_cases hj : j.unpair.1 < m₀
    · simp only [B, hj, dif_pos] at hx
      exact ⟨hj, hx⟩
    · simp [B, hj] at hx
  have hBm (j : ℕ) : MeasurableSet (B j) := by
    by_cases hj : j.unpair.1 < m₀
    · simp only [B, hj, dif_pos]
      exact (hC₀c _).measurableSet.inter (MeasurableSet.disjointed hUm _)
    · simp [B, hj]
  have hBA (j : ℕ) : B j ⊆ A := by
    intro x hx
    obtain ⟨h, hx1, -⟩ := hBmem j x hx
    exact hC₀A _ hx1
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun x hx hx' => hjk ?_
    obtain ⟨h1, hx1, hx2⟩ := hBmem j x hx
    obtain ⟨h1', hx1', hx2'⟩ := hBmem k x hx'
    have e1 : j.unpair.1 = k.unpair.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hC₀d ⟨_, h1⟩ ⟨_, h1'⟩ fun h => hne (congrArg Fin.val h)) hx1 hx1'
    have e2 : j.unpair.2 = k.unpair.2 := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_disjointed U hne) hx2 hx2'
    rw [← Nat.pair_unpair j, ← Nat.pair_unpair k, e1, e2]
  obtain ⟨m, C, hC, hCB, hCv⟩ := compact_parts A hAfin B hBm hBA hBd r hr
  have hCA (i : ℕ) : C i ⊆ A := (hCB i).trans (hBA i)
  have hCdata (i : ℕ) (x : En n) (hx : x ∈ C i) : f i.unpair.2 ∈ G ∧ dist x (f i.unpair.2) < R (f i.unpair.2) := by
    obtain ⟨-, -, h⟩ := hBmem i x (hCB i hx)
    exact hU _ x (disjointed_subset U _ h)
  let b : ℕ → ℝ := fun i => (w (f i.unpair.2) (f i.unpair.2) ^ (-4 / s)).toReal
  let ρi : ℕ → ℝ := fun i => if f i.unpair.2 ∈ G then R (f i.unpair.2) else 1
  have hρi (i : ℕ) : 0 < ρi i := by
    by_cases hi : f i.unpair.2 ∈ G
    · simpa only [ρi, hi, if_true] using hR _ hi
    · simp [ρi, hi]
  let ρ : ℝ := (Finset.range (m + 1)).inf' ⟨0, by simp⟩ ρi
  have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun i _ => hρi i
  have hρle (i : Fin m) : ρ ≤ ρi i := Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  have hnear (i : Fin m) (x : En n) (hx : ∃ c ∈ C i, ‖x - c‖ < ρ) :
      f (i : ℕ).unpair.2 ∈ G ∧ dist x (f (i : ℕ).unpair.2) < 2 * R (f (i : ℕ).unpair.2) := by
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨h1, h2⟩ := hCdata i c hc
    refine ⟨h1, ?_⟩
    have h3 := hρle i
    simp only [ρi, h1, if_true] at h3
    rw [← dist_eq_norm] at hxc
    linarith [dist_triangle x c (f (i : ℕ).unpair.2)]
  have hself (i : Fin m) (x : En n) (hx : x ∈ C i) : ∃ c ∈ C i, ‖x - c‖ < ρ := ⟨x, hx, by simpa using hρ⟩
  have hbounds (i : Fin m) (x : En n) (hxA : x ∈ A) (y : En n) (hyA : y ∈ A) (hx : ∃ c ∈ C i, ‖x - c‖ < ρ)
      (hy : ∃ c ∈ C i, ‖y - c‖ < ρ) :
      w x y ^ (-4 / s) ≤ ENNReal.ofReal (b i + ε₁) ∧ ENNReal.ofReal (b i - ε₁) ≤ w x y ^ (-4 / s) :=
    hRb _ (hnear i x hx).1 x hxA y hyA (hnear i x hx).2 (hnear i y hy).2
  have hbnn (i : ℕ) : 0 ≤ b i := ENNReal.toReal_nonneg
  have hs4 : 0 ≤ s / 4 := by linarith
  have hrest : μ (A \ ⋃ i : Fin m, C i) ≤ ENNReal.ofReal (3 * r) := by
    have hsub : A \ ⋃ i : Fin m, C i ⊆ ((A \ ⋃ i, C₀ i) ∪ (A \ G)) ∪ ((⋃ j, B j) \ ⋃ i ∈ Finset.range m, C i) := by
      rintro x ⟨hx, hxC⟩
      by_cases h1 : x ∈ ⋃ i, C₀ i
      · by_cases h2 : x ∈ G
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h1
          have h3 : x ∈ ⋃ k, disjointed U k := by
            rw [iUnion_disjointed]
            exact hUcover h2
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h3
          refine Or.inr ⟨Set.mem_iUnion.mpr ⟨Nat.pair i k, ?_⟩, fun h => hxC ?_⟩
          · simp only [B, Nat.unpair_pair, i.isLt, dif_pos]
            exact ⟨hi, hk⟩
          · obtain ⟨j, hj, hjC⟩ := Set.mem_iUnion₂.mp h
            exact Set.mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj⟩, hjC⟩
        · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ (ENNReal.ofReal r + 0) + ENNReal.ofReal (2 * r) := by
        gcongr
        exact (measure_union_le _ _).trans (add_le_add hC₀v.le hGnull.le)
      _ = ENNReal.ofReal (3 * r) := by
        rw [add_zero, ← ENNReal.ofReal_add hr.le (by positivity)]
        congr 1
        ring
  refine ⟨m, fun i => C i, fun i => if h : (i : ℕ).unpair.1 < m₀ then g₀ ⟨_, h⟩ else 0, fun i => b i, ρ, ?_, ?_, ?_⟩
  · refine ⟨fun i => hC i, fun i => hCA i, fun i j hij => ?_, fun i x hx y hy => ?_, fun i => hbnn i, hρ, ?_, ?_⟩
    · exact (hBd fun h => hij (Fin.ext h)).mono (hCB i) (hCB j)
    · obtain ⟨h1, hx1, -⟩ := hBmem i x (hCB i hx)
      obtain ⟨_, hy1, -⟩ := hBmem i y (hCB i hy)
      simp only [h1, dif_pos]
      exact hC₀g _ x hx1 y hy1
    · intro i x hxA y hyA hx hy
      have h1 := (hbounds i x hxA y hyA hx hy).1.trans
        (ENNReal.ofReal_le_ofReal (by linarith : b i + ε₁ ≤ b i + ε))
      have h2 := rpow_anti h1 hs4
      rw [← neg_div, rpow_back hs, ENNReal.ofReal_rpow_of_pos (by linarith [hbnn i])] at h2
      exact h2
    · intro i hi x hx y hy
      have h1 := (ENNReal.ofReal_le_ofReal (by linarith : b i - ε ≤ b i - ε₁)).trans
        (hbounds i x (hCA i hx) y (hCA i hy) (hself i x hx) (hself i y hy)).2
      have h2 := rpow_anti h1 hs4
      rw [← neg_div, rpow_back hs, ENNReal.ofReal_rpow_of_pos (by linarith)] at h2
      exact h2
  · exact hrest.trans_lt (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le hrδ)
  · have h := integral_sum μ A hAm hAfin (fun x => w x x ^ (-4 / s)) Q hQ hQb m (fun i => C i)
      (fun i => (hC i).measurableSet) (fun i => hCA i) (fun i j hij => (hBd fun h => hij (Fin.ext h)).mono (hCB i) (hCB j))
      (fun i => b i) (fun i => hbnn i) ε₁ (3 * r) hε₁.le (by positivity)
      (fun i x hx => hbounds i x (hCA i hx) x (hCA i hx) (hself i x hx) (hself i x hx)) hrest
    refine h.trans ?_
    have : Q * (3 * r) ≤ Q * (4 * r) := by gcongr; norm_num
    linarith

end D4Crystallization
