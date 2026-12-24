-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Paper.Statements
public import D4Crystallization.Proofs.Riesz
public import D4Crystallization.Proofs.Steep
public import D4Crystallization.Proofs.LatticeSum
public import D4Crystallization.Core.RectBasics
public import D4Crystallization.Core.RectCharts

/-!
# Rectifiable sets, step 7: the pressure inequality at every scale, and on one chart
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Classical Topology Pointwise

private theorem ppress_rpow (s : ℝ) : Ppress (fun r => r ^ (-s)) = s / 32 * Estar fun r => r ^ (-s) := by
  have h (v : Hnz) : ‖(v : E4)‖ * deriv (fun r : ℝ => r ^ (-s)) ‖(v : E4)‖ = -s * ‖(v : E4)‖ ^ (-s) := by
    have hr : 0 < ‖(v : E4)‖ := norm_pos_iff.mpr v.property.2
    rw [(D4Steep.riesz_deriv s _ hr).deriv, Real.rpow_sub_one hr.ne']
    field_simp
  rw [Ppress, Estar, tsum_congr h, tsum_mul_left]
  ring

private theorem estar_rpow_nonneg (s : ℝ) : 0 ≤ Estar fun r => r ^ (-s) :=
  tsum_nonneg fun v => Real.rpow_nonneg (norm_nonneg _) _

theorem estar_rpow_pos {s : ℝ} (hs : 4 < s) : 0 < Estar fun r => r ^ (-s) := by
  have hsum : Summable fun v : Hnz => ‖(v : E4)‖ ^ (-s) := summable_H_subset (S := Hnz) (fun _ hv => hv.1) hs
  have hmem : (EuclideanSpace.single 0 2 : E4) ∈ Hnz := by
    refine ⟨Or.inl ⟨fun i => if i = 0 then 1 else 0, fun i => ?_⟩, ?_⟩
    · by_cases hi : i = 0 <;> simp [hi]
    · simp
  refine hsum.tsum_pos (fun v => by positivity) ⟨_, hmem⟩ ?_
  have : (0 : ℝ) < ‖(EuclideanSpace.single 0 2 : E4)‖ := norm_pos_iff.mpr hmem.2
  positivity

private theorem unionVolume_scaled (X : Finset E4) {l : ℝ} (hl : 0 < l) :
    unionVolume (X.image fun x => l⁻¹ • x) = (volume (⋃ x ∈ X, Metric.ball x (√2 * l))).toReal / l ^ 4 := by
  have hset : (⋃ y ∈ X.image fun x => l⁻¹ • x, Metric.ball y (√2)) = l⁻¹ • ⋃ x ∈ X, Metric.ball x (√2 * l) := by
    rw [Finset.set_biUnion_finset_image, Set.smul_set_iUnion₂]
    refine Set.iUnion₂_congr fun x _ => ?_
    rw [smul_ball (inv_ne_zero hl.ne'), Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
    congr 1
    field_simp
  rw [unionVolume, hset, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), inv_pow]
  field_simp

/-- The pressure inequality for `r^{-s}` and the set `X / l`. -/
theorem scaled_lower (s : ℝ) (hs : 4 < s) (hP : WeakPressure fun r => r ^ (-s)) (X : Finset E4) (l : ℝ) (hl : 0 < l) :
    l ^ (-s) * Estar (fun r => r ^ (-s)) *
        ((1 + s / 4) * X.card - s / 32 * (volume (⋃ x ∈ X, Metric.ball x (√2 * l))).toReal / l ^ 4) ≤
      pairEnergy (fun r => r ^ (-s)) X := by
  have h := hP (X.image fun x => l⁻¹ • x)
  have hinj : Function.Injective fun x : E4 => l⁻¹ • x := smul_right_injective E4 (inv_ne_zero hl.ne')
  rw [pressureLHS, Finset.card_image_of_injective X hinj, unionVolume_scaled X hl, ppress_rpow,
    riesz_dilate s (inv_pos.mpr hl) X] at h
  set e : ℝ := Estar fun r => r ^ (-s)
  set U : ℝ := (volume (⋃ x ∈ X, Metric.ball x (√2 * l))).toReal
  set E : ℝ := pairEnergy (fun r => r ^ (-s)) X
  have hone : l ^ (-s) * l⁻¹ ^ (-s) = 1 := by
    rw [← Real.mul_rpow hl.le (by positivity), mul_inv_cancel₀ hl.ne', Real.one_rpow]
  have hstep : e * ((1 + s / 4) * X.card - s / 32 * U / l ^ 4) ≤ l⁻¹ ^ (-s) * E := by linear_combination h
  calc l ^ (-s) * e * ((1 + s / 4) * X.card - s / 32 * U / l ^ 4)
      = l ^ (-s) * (e * ((1 + s / 4) * X.card - s / 32 * U / l ^ 4)) := by ring
    _ ≤ l ^ (-s) * (l⁻¹ ^ (-s) * E) := by gcongr
    _ = E := by rw [← mul_assoc, hone, one_mul]

private theorem sum_erase_image {n : ℕ} (X : Finset (En n)) (f : En n → E4) (hf : Set.InjOn f X) {x : En n} (hx : x ∈ X)
    (F : E4 → ℝ) : ∑ y ∈ (X.image f).erase (f x), F y = ∑ x' ∈ X.erase x, F (f x') := by
  rw [← Finset.sum_image (f := F) (g := f) (s := X.erase x)
    (hf.mono (by simpa using Finset.coe_subset.mpr (Finset.erase_subset x X)))]
  congr 1
  ext z
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hz, a, ha, rfl⟩
    exact ⟨a, ⟨fun h => hz (by rw [h]), ha⟩, rfl⟩
  · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
    exact ⟨fun h => hax (hf ha hx h), a, ha, rfl⟩

theorem pairEnergy_image {n : ℕ} (s : ℝ) (X : Finset (En n)) (f : En n → E4) (hf : Set.InjOn f X) :
    pairEnergy (fun r => r ^ (-s)) (X.image f) = ∑ x ∈ X, ∑ x' ∈ X.erase x, ‖f x - f x'‖ ^ (-s) := by
  rw [pairEnergy, Finset.sum_image hf]
  exact Finset.sum_congr rfl fun x hx => sum_erase_image X f hf hx fun y => ‖f x - y‖ ^ (-s)

/-- Volumes of small neighborhoods of the image of a chart. -/
private theorem thickening_volume {n : ℕ} (ε : ℝ) (hε : 0 < ε) (C : Set (En n)) (hC : IsCompact C) (g : En n → E4)
    (hg : IsChart ε C g) (σ : ℝ) (hσ : 0 < σ) :
    ∃ l0 : ℝ, 0 < l0 ∧ ∀ l : ℝ, 0 < l → l < l0 → volume (Metric.thickening (√2 * l) (g '' C)) ≠ ⊤ ∧
      (volume (Metric.thickening (√2 * l) (g '' C))).toReal ≤
        (1 + ε) ^ 4 * ((Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C).toReal + σ := by
  obtain ⟨hG, hle, hge⟩ := chart_volume ε hε C hC g hg
  have hGfin : volume (g '' C) ≠ ⊤ := hG.measure_lt_top.ne
  have hCfin : (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin) hge
  have hlim := tendsto_measure_thickening_of_isClosed (μ := (volume : Measure E4)) (s := g '' C)
    ⟨1, one_pos, (hG.isBounded.thickening.measure_lt_top).ne⟩ hG.isClosed
  have hev := hlim.eventually (gt_mem_nhds (ENNReal.lt_add_right hGfin (ENNReal.ofReal_pos.mpr hσ).ne'))
  obtain ⟨i, hi, hball⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  refine ⟨i / √2, by positivity, fun l hl hl0 => ?_⟩
  have hmem : √2 * l ∈ Set.Ioo 0 i := ⟨by positivity, by rw [lt_div_iff₀ (by positivity)] at hl0; linarith⟩
  have h1 := (hball hmem).le
  have h2 : volume (Metric.thickening (√2 * l) (g '' C)) ≤
      ENNReal.ofReal ((1 + ε) ^ 4) * (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C + ENNReal.ofReal σ :=
    h1.trans (by gcongr)
  have h3 : ENNReal.ofReal ((1 + ε) ^ 4) * (Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCfin
  refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h3, ENNReal.ofReal_ne_top⟩) h2, ?_⟩
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h3, ENNReal.ofReal_ne_top⟩) h2
  rwa [ENNReal.toReal_add h3 ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hσ.le] at h4

private theorem dist_compare {ε D G c l η a b P : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hl : 0 < l) (hηc : 4 * η ≤ ε * c)
    (hsep : c * l ≤ D) (hD : D ≤ a + P + b) (ha : a ≤ η * l) (hb : b ≤ η * l) (hP : P ≤ (1 + ε) * G) (hD0 : 0 ≤ D) :
    D ≤ (1 + ε) ^ 2 * G := by
  have h1 : 4 * η * l ≤ ε * D := calc
    4 * η * l ≤ ε * c * l := by gcongr
    _ = ε * (c * l) := by ring
    _ ≤ ε * D := by gcongr
  have h2 : (1 - ε / 2) * D ≤ (1 + ε) * G := by linarith
  have h3 : D ≤ (1 + ε) * ((1 - ε / 2) * D) := by nlinarith [mul_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hε1)) hD0]
  calc D ≤ (1 + ε) * ((1 - ε / 2) * D) := h3
    _ ≤ (1 + ε) * ((1 + ε) * G) := by gcongr
    _ = (1 + ε) ^ 2 * G := by ring

private theorem term_compare {ε D G s : ℝ} (hε : 0 < ε) (hs : 0 < s) (hD : 0 < D) (hG : 0 ≤ G) (h : D ≤ (1 + ε) ^ 2 * G) :
    (1 + ε) ^ (-2 * s) * G ^ (-s) ≤ D ^ (-s) := by
  have h1 := Real.rpow_le_rpow_of_nonpos hD h (by linarith : -s ≤ 0)
  rw [Real.mul_rpow (by positivity) hG, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
  have h2 : ((2 : ℕ) : ℝ) * -s = -2 * s := by push_cast; ring
  rwa [h2] at h1

/-- The lower bound for separated points near one piece with a chart. -/
theorem piece_lower {n : ℕ} (s : ℝ) (hs : 4 < s) (hP : WeakPressure fun r => r ^ (-s)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (C : Set (En n)) (hC : IsCompact C) (g : En n → E4) (hg : IsChart ε C g) (c η : ℝ) (hc : 0 < c) (hη : 0 < η)
    (hηc : 4 * η ≤ ε * c) (σ : ℝ) (hσ : 0 < σ) :
    ∃ l0 : ℝ, 0 < l0 ∧ ∀ l : ℝ, 0 < l → l < l0 → ∀ X : Finset (En n),
      (∀ x ∈ X, ∃ p ∈ C, ‖x - p‖ ≤ η * l) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → c * l ≤ ‖x - y‖) →
      (1 + ε) ^ (-2 * s) * (l ^ (-s) * Estar (fun r => r ^ (-s)) * ((1 + s / 4) * X.card -
          s / 32 * ((1 + ε) ^ 4 * ((Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C).toReal + σ) / l ^ 4)) ≤
        ∑ x ∈ X, ∑ y ∈ X.erase x, ‖x - y‖ ^ (-s) := by
  obtain ⟨l0, hl0, hvol⟩ := thickening_volume ε hε C hC g hg σ hσ
  refine ⟨l0, hl0, fun l hl hll X hnear hsep => ?_⟩
  obtain ⟨hfin, hV⟩ := hvol l hl hll
  choose! p hpC hpd using hnear
  have hcomp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ≤ (1 + ε) ^ 2 * ‖g (p x) - g (p y)‖ := by
    intro x hx y hy hxy
    refine dist_compare (a := ‖x - p x‖) (b := ‖p y - y‖) (P := ‖p x - p y‖) hε hε1 hl hηc (hsep x hx y hy hxy) ?_
      (hpd x hx) (by rw [norm_sub_rev]; exact hpd y hy) (hg _ (hpC x hx) _ (hpC y hy)).1 (norm_nonneg _)
    have h1 := norm_add_le (x - p x) (p x - p y)
    have h2 := norm_add_le (x - p x + (p x - p y)) (p y - y)
    rw [show x - p x + (p x - p y) + (p y - y) = x - y by abel] at h2
    linarith
  have hpos : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 0 < ‖x - y‖ := fun x _ y _ hxy => norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hinj : Set.InjOn (fun x => g (p x)) (X : Set (En n)) := by
    intro x hx y hy hxy
    by_contra hne
    have h := hcomp x hx y hy hne
    rw [show g (p x) = g (p y) from hxy, sub_self, norm_zero, mul_zero] at h
    exact absurd h (not_le.mpr (hpos x hx y hy hne))
  have hlow := scaled_lower s hs hP (X.image fun x => g (p x)) l hl
  rw [Finset.card_image_of_injOn hinj, pairEnergy_image s X _ hinj] at hlow
  have hU : (volume (⋃ y ∈ X.image fun x => g (p x), Metric.ball y (√2 * l))).toReal ≤
      (1 + ε) ^ 4 * ((Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C).toReal + σ := by
    refine (ENNReal.toReal_mono hfin (measure_mono ?_)).trans hV
    refine Set.iUnion₂_subset fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Metric.ball_subset_thickening (Set.mem_image_of_mem g (hpC x hx)) _
  have he := estar_rpow_nonneg s
  have hsum : (1 + ε) ^ (-2 * s) * ∑ x ∈ X, ∑ y ∈ X.erase x, ‖g (p x) - g (p y)‖ ^ (-s) ≤
      ∑ x ∈ X, ∑ y ∈ X.erase x, ‖x - y‖ ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyX := Finset.mem_of_mem_erase hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    exact term_compare hε (by linarith) (hpos x hx y hyX hxy) (norm_nonneg _) (hcomp x hx y hyX hxy)
  refine le_trans ?_ hsum
  gcongr
  refine le_trans ?_ hlow
  gcongr

end D4Crystallization
