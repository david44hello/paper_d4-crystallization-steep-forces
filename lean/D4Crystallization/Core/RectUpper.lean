-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.RectWeight
public import D4Crystallization.Core.RectLattice
public import D4Crystallization.Core.RectScaled

/-!
# Rectifiable sets, step 9: configurations of small energy
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Classical Topology

private theorem estar_nonneg (s : ℝ) : 0 ≤ Estar fun r => r ^ (-s) :=
  tsum_nonneg fun v => Real.rpow_nonneg (norm_nonneg _) _

/-- An upper bound for the weighted energy where the weight is bounded. -/
private theorem weighted_le {n : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (Y : Finset (En n)) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, w x y ≤ ENNReal.ofReal a) :
    weightedEnergy s w Y ≤ ENNReal.ofReal (a * ∑ x ∈ Y, ∑ y ∈ Y.erase x, ‖x - y‖ ^ (-s)) := by
  have hnn (x y : En n) : 0 ≤ ‖x - y‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
  rw [weightedEnergy, ENNReal.ofReal_mul ha, ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hnn x y,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => hnn x y, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  gcongr
  exact h x hx y (Finset.mem_of_mem_erase hy)

/-- Lattice points in one piece with a chart. -/
private theorem piece_points {n : ℕ} (s : ℝ) (hs : 4 < s) (w : En n → En n → ℝ≥0∞) (ε : ℝ) (hε : 0 < ε) (C : Set (En n))
    (hC : IsCompact C) (g : En n → E4) (hg : IsChart ε C g) (β : ℝ) (hβ : 0 < β)
    (hw : ∀ x ∈ C, ∀ y ∈ C, w x y ≤ ENNReal.ofReal (β ^ (-s / 4)))
    (hC0 : 0 < ((Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C).toReal) (N : ℕ) (hN : 0 < N) :
    ∃ X : Finset (En n), (X : Set (En n)) ⊆ C ∧ X.card = N ∧ weightedEnergy s w X ≤
      ENNReal.ofReal ((1 + ε) ^ (2 * s) * (N * (8 * N / (β * ((Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C).toReal)) ^ (s / 4) *
        Estar fun r => r ^ (-s))) := by
  obtain ⟨hG, -, hge⟩ := chart_volume ε hε C hC g hg
  have he := estar_nonneg s
  set e : ℝ := Estar fun r => r ^ (-s)
  set c : ℝ := ((Measure.euclideanHausdorffMeasure 4 : Measure (En n)) C).toReal
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hGfin : volume (g '' C) ≠ ⊤ := hG.measure_lt_top.ne
  have hc : c ≤ (1 + ε) ^ 4 * (volume (g '' C)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin) hge
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hv : 0 < (volume (g '' C)).toReal := by
    by_contra hle
    have h0 : (volume (g '' C)).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
    rw [h0, mul_zero] at hc
    linarith
  obtain ⟨Y, hYG, hYcard, hYE⟩ := lattice_points_in_set s hs (g '' C) hG.measurableSet
    (fun h => by rw [h] at hv; simp at hv) hGfin N hN
  have hinj : Set.InjOn g C := by
    intro x hx y hy hxy
    have h := (hg x hx y hy).1
    rw [hxy, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let X : Finset (En n) := Y.image (Function.invFunOn g C)
  have hXC : (X : Set (En n)) ⊆ C := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Function.invFunOn_mem (hYG hy)
  have hgX : X.image g = Y := by
    rw [Finset.image_image]
    refine (Finset.image_congr fun y hy => ?_).trans Finset.image_id
    exact Function.invFunOn_eq (hYG hy)
  have hXinj : Set.InjOn g X := hinj.mono hXC
  have hXcard : X.card = N := by rw [← hYcard, ← hgX, Finset.card_image_of_injOn hXinj]
  refine ⟨X, hXC, hXcard, ?_⟩
  refine (weighted_le s w X (β ^ (-s / 4)) (by positivity) fun x hx y hy => hw x (hXC hx) y (hXC hy)).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have h1ε : (0 : ℝ) < 1 + ε := by positivity
  have hsum : ∑ x ∈ X, ∑ y ∈ X.erase x, ‖x - y‖ ^ (-s) ≤ (1 + ε) ^ s * pairEnergy (fun r => r ^ (-s)) Y := by
    rw [← hgX, pairEnergy_image s X g hXinj, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyX := Finset.mem_of_mem_erase hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hgpos : 0 < ‖g x - g y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hxy (hXinj hx hyX h))
    have h1 := Real.rpow_le_rpow_of_nonpos hgpos (hg x (hXC hx) y (hXC hyX)).2 (by linarith : -s ≤ 0)
    rw [Real.mul_rpow h1ε.le (norm_nonneg _)] at h1
    calc ‖x - y‖ ^ (-s) = (1 + ε) ^ s * ((1 + ε) ^ (-s) * ‖x - y‖ ^ (-s)) := by
          rw [← mul_assoc, ← Real.rpow_add h1ε, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (1 + ε) ^ s * ‖g x - g y‖ ^ (-s) := by gcongr
  have hbase : 8 * N / (volume (g '' C)).toReal ≤ (1 + ε) ^ 4 * (8 * N / c) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hv hC0]
    nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 8 * N)]
  have hpow : (8 * N / (volume (g '' C)).toReal) ^ (s / 4) ≤ (1 + ε) ^ s * (8 * N / c) ^ (s / 4) := by
    refine (Real.rpow_le_rpow (by positivity) hbase (by linarith)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h1ε.le]
    congr 2
    push_cast
    ring
  have hβc : β ^ (-s / 4) * (8 * N / c) ^ (s / 4) = (8 * N / (β * c)) ^ (s / 4) := by
    rw [neg_div, Real.rpow_neg hβ.le, ← Real.inv_rpow hβ.le, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  calc β ^ (-s / 4) * ∑ x ∈ X, ∑ y ∈ X.erase x, ‖x - y‖ ^ (-s)
      ≤ β ^ (-s / 4) * ((1 + ε) ^ s * (N * ((1 + ε) ^ s * (8 * N / c) ^ (s / 4)) * e)) := by
        gcongr
        refine hsum.trans ?_
        gcongr
        refine hYE.trans ?_
        gcongr
    _ = ((1 + ε) ^ s * (1 + ε) ^ s) * (N * (β ^ (-s / 4) * (8 * N / c) ^ (s / 4)) * e) := by ring
    _ = _ := by rw [hβc, ← Real.rpow_add h1ε, two_mul]

/-- The terms between two disjoint compact parts are bounded. -/
private theorem cross_bound {n : ℕ} (s : ℝ) (hs : 4 < s) (A : Set (En n)) (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w)
    (C C' : Set (En n)) (hC : IsCompact C) (hC' : IsCompact C') (hCA : C ⊆ A) (hCA' : C' ⊆ A) (hd : Disjoint C C') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ C, ∀ y ∈ C', w x y * ENNReal.ofReal (‖x - y‖ ^ (-s)) ≤ ENNReal.ofReal D := by
  obtain ⟨κ, hκ, hle⟩ := hw.bounded_off_diag (C ×ˢ C') (hC.isClosed.prod hC'.isClosed) (Set.prod_mono hCA hCA')
    fun x hx => Set.disjoint_left.mp hd hx.1 hx.2
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist hC hC'.isClosed hd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨κ.toReal * (r : ℝ) ^ (-s), by positivity, fun x hx y hy => ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hκ.ne]
  refine mul_le_mul' (hle (x, y) ⟨hx, hy⟩) (ENNReal.ofReal_le_ofReal ?_)
  refine Real.rpow_le_rpow_of_nonpos hr' ?_ (by linarith)
  have h := hdist x hx y hy
  rw [edist_nndist, ENNReal.coe_lt_coe] at h
  have h' : (r : ℝ) < dist x y := by exact_mod_cast h
  rw [dist_eq_norm] at h'
  exact h'.le

/-- The energy of a union of finite sets in the parts. -/
private theorem union_energy {n : ℕ} {ι : Type*} (s : ℝ) (w : En n → En n → ℝ≥0∞) (J : Finset ι) (X : ι → Finset (En n))
    (D : ℝ≥0∞) (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (X i) (X j))
    (hD : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, w x y * ENNReal.ofReal (‖x - y‖ ^ (-s)) ≤ D) :
    weightedEnergy s w (J.biUnion X) ≤
      ∑ i ∈ J, weightedEnergy s w (X i) + ((J.biUnion X).card : ℝ≥0∞) * (((J.biUnion X).card : ℝ≥0∞) * D) := by
  set U : Finset (En n) := J.biUnion X
  set f : En n → En n → ℝ≥0∞ := fun x y => w x y * ENNReal.ofReal (‖x - y‖ ^ (-s))
  have hpoint : ∀ i ∈ J, ∀ x ∈ X i, ∑ y ∈ U.erase x, f x y ≤ ∑ y ∈ (X i).erase x, f x y + U.card * D := by
    intro i hi x hx
    have hsub : U.erase x ⊆ (X i).erase x ∪ (U \ X i) := by
      intro y hy
      obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
      by_cases h : y ∈ X i
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyU, h⟩)
    have hdis : Disjoint ((X i).erase x) (U \ X i) :=
      Finset.disjoint_sdiff.mono_left (Finset.erase_subset _ _)
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_union hdis]
    gcongr
    have h1 : ∀ y ∈ U \ X i, f x y ≤ D := by
      intro y hy
      obtain ⟨hyU, hyi⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hyU
      exact hD i hi j hj (fun h => hyi (h ▸ hyj)) x hx y hyj
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact Finset.sdiff_subset
  have hcard : (U.card : ℝ≥0∞) = ∑ i ∈ J, ((X i).card : ℝ≥0∞) := by
    rw [Finset.card_biUnion hd, Nat.cast_sum]
  change ∑ x ∈ U, ∑ y ∈ U.erase x, f x y ≤ _
  rw [Finset.sum_biUnion fun i hi j hj hij => hd i hi j hj hij]
  calc ∑ i ∈ J, ∑ x ∈ X i, ∑ y ∈ U.erase x, f x y
      ≤ ∑ i ∈ J, (weightedEnergy s w (X i) + (X i).card * (U.card * D)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine (Finset.sum_le_sum (hpoint i hi)).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        exact le_rfl
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hcard]

/-- The limit in real numbers. -/
private theorem real_limit {ι : Type*} (J : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ J, 0 < p i) (S : ℝ) (hS : 0 < S)
    (hSp : ∑ i ∈ J, p i = S) (q : ℝ) (hq : 1 < q) (a B D : ℝ) (hB : a * (8 / S) ^ q < B) :
    ∀ᶠ N : ℕ in atTop, a * ∑ i ∈ J, (N * p i / S + 1) * (8 * (N * p i / S + 1) / p i) ^ q + D * (N : ℝ) ^ 2 ≤
      B * (N : ℝ) ^ (1 + q) := by
  let φ : ι → ℝ → ℝ := fun i u => (p i / S + u) * (8 * (p i / S + u) / p i) ^ q
  have hu : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hφ (i : ι) : Tendsto (fun N : ℕ => φ i (1 / N)) atTop (𝓝 (φ i 0)) := by
    have hc : Continuous (φ i) := by
      refine Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop) fun u => Or.inr (by linarith))
    exact (hc.tendsto 0).comp hu
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(q - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => a * ∑ i ∈ J, φ i (1 / N) + D * (N : ℝ) ^ (-(q - 1))) atTop
      (𝓝 (a * ∑ i ∈ J, φ i 0 + D * 0)) :=
    ((tendsto_finsetSum J fun i _ => hφ i).const_mul a).add (hpow.const_mul D)
  have h0 : a * ∑ i ∈ J, φ i 0 + D * 0 = a * (8 / S) ^ q := by
    have h1 : ∀ i ∈ J, φ i 0 = p i * ((8 / S) ^ q / S) := by
      intro i hi
      have hpi := (hp i hi).ne'
      simp only [φ, add_zero]
      rw [show 8 * (p i / S) / p i = 8 / S by field_simp]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hSp, mul_zero, add_zero]
    congr 1
    field_simp
  rw [h0] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hB), eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hterm : ∀ i ∈ J, (N * p i / S + 1) * (8 * (N * p i / S + 1) / p i) ^ q = (N : ℝ) ^ (1 + q) * φ i (1 / N) := by
    intro i hi
    have hpi := hp i hi
    have h1 : N * p i / S + 1 = N * (p i / S + 1 / N) := by field_simp
    have h2 : 8 * (N * (p i / S + 1 / N)) / p i = N * (8 * (p i / S + 1 / N) / p i) := by ring
    rw [h1, h2, Real.mul_rpow hN'.le (by positivity), Real.rpow_add hN', Real.rpow_one]
    ring
  have hsq : (N : ℝ) ^ 2 = (N : ℝ) ^ (1 + q) * (N : ℝ) ^ (-(q - 1)) := by
    rw [← Real.rpow_add hN', show 1 + q + -(q - 1) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsq]
  have hpos : 0 < (N : ℝ) ^ (1 + q) := by positivity
  calc a * ((N : ℝ) ^ (1 + q) * ∑ i ∈ J, φ i (1 / N)) + D * ((N : ℝ) ^ (1 + q) * (N : ℝ) ^ (-(q - 1)))
      = (N : ℝ) ^ (1 + q) * (a * ∑ i ∈ J, φ i (1 / N) + D * (N : ℝ) ^ (-(q - 1))) := by ring
    _ ≤ (N : ℝ) ^ (1 + q) * B := by gcongr
    _ = _ := mul_comm _ _

/-- The bound for the union, with the bounds of the pieces put in. -/
private theorem upper_finish {ι : Type*} (J : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ J, 0 < p i) (S : ℝ) (hS : 0 < S) (s : ℝ)
    (hs : 0 ≤ s) (Q e D B : ℝ) (hQ : 0 ≤ Q) (he : 0 ≤ e) (hD : 0 ≤ D) (N : ℕ) (M : ι → ℕ)
    (hM : ∀ i ∈ J, (M i : ℝ) ≤ N * p i / S + 1) (u : ℕ) (E : ι → ℝ≥0∞)
    (hE : ∀ i ∈ J, E i ≤ ENNReal.ofReal (Q * (M i * (8 * M i / p i) ^ (s / 4) * e)))
    (hu : (u : ℝ) ≤ (1 + J.card) * N)
    (hN : Q * e * ∑ i ∈ J, (N * p i / S + 1) * (8 * (N * p i / S + 1) / p i) ^ (s / 4) +
      (1 + (J.card : ℝ)) ^ 2 * D * (N : ℝ) ^ 2 ≤ B) :
    ∑ i ∈ J, E i + (u : ℝ≥0∞) * ((u : ℝ≥0∞) * ENNReal.ofReal D) ≤ ENNReal.ofReal B := by
  have hterm : ∀ i ∈ J, 0 ≤ (N * p i / S + 1) * (8 * (N * p i / S + 1) / p i) ^ (s / 4) := by
    intro i hi
    have := hp i hi
    positivity
  have h1 : ∑ i ∈ J, E i ≤ ENNReal.ofReal
      (Q * e * ∑ i ∈ J, (N * p i / S + 1) * (8 * (N * p i / S + 1) / p i) ^ (s / 4)) := by
    refine (Finset.sum_le_sum hE).trans ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg (mul_nonneg hQ he) (hterm i hi)]
    refine Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal ?_
    have hpi := hp i hi
    have hMi := hM i hi
    calc Q * (M i * (8 * M i / p i) ^ (s / 4) * e)
        ≤ Q * ((N * p i / S + 1) * (8 * (N * p i / S + 1) / p i) ^ (s / 4) * e) := by gcongr
      _ = _ := by ring
  have h2 : (u : ℝ≥0∞) * ((u : ℝ≥0∞) * ENNReal.ofReal D) ≤ ENNReal.ofReal ((1 + (J.card : ℝ)) ^ 2 * D * (N : ℝ) ^ 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (u : ℝ) * (u * D) ≤ ((1 + J.card) * N) * (((1 + J.card) * N) * D) := by gcongr
      _ = _ := by ring
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hQ he) (Finset.sum_nonneg hterm)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hN

/-- The choice of the distortion. -/
private theorem choose_eps' (s a σ : ℝ) (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ (2 * s) ≤ 1 + σ / 2 ∧ ε * a ≤ σ / 4 := by
  have h1 : ContinuousAt (fun ε : ℝ => (1 + ε) ^ (2 * s)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
  have h2 : ContinuousAt (fun ε : ℝ => ε * a) 0 := by fun_prop
  have p1 : (1 + (0 : ℝ)) ^ (2 * s) < 1 + σ / 2 := by
    rw [add_zero, Real.one_rpow]
    linarith
  have p2 : (0 : ℝ) * a < σ / 4 := by
    rw [zero_mul]
    linarith
  have e4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((1 + ε) ^ (2 * s) < 1 + σ / 2 ∧ ε * a < σ / 4) ∧ ε ∈ Set.Ioi (0 : ℝ) :=
    (eventually_nhdsWithin_of_eventually_nhds
      ((h1.tendsto.eventually (gt_mem_nhds p1)).and (h2.tendsto.eventually (gt_mem_nhds p2)))).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := e4.exists
  exact ⟨ε, h5, h3.le, h4.le⟩

/-- For every large `N` a compact 4-rectifiable set of positive weighted measure has `N` points whose energy is at most
slightly larger than the lattice value for this measure. -/
theorem upper_step {n : ℕ} (s : ℝ) (hs : 4 < s) (A : Set (En n)) (hA : IsCompactRectifiable A)
    (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w) (σ : ℝ) (hσ : 0 < σ) (hσW : σ < (weightedHausdorff s w A).toReal) :
    ∀ᶠ N : ℕ in atTop, ∃ X : Finset (En n), (X : Set (En n)) ⊆ A ∧ X.card = N ∧
      weightedEnergy s w X ≤ ENNReal.ofReal ((1 + σ) * (N * (8 * N / ((weightedHausdorff s w A).toReal - σ)) ^ (s / 4) *
        Estar (fun r => r ^ (-s)))) := by
  have he : 0 < Estar fun r => r ^ (-s) := estar_rpow_pos hs
  set e : ℝ := Estar fun r => r ^ (-s)
  set W : ℝ := (weightedHausdorff s w A).toReal
  set μ : Measure (En n) := Measure.euclideanHausdorffMeasure 4
  have hAfin : μ A ≠ ⊤ := (rect_measure_lt_top A hA).ne
  obtain ⟨ε, hε, hεs, hεa⟩ := choose_eps' s (μ A).toReal σ hσ
  obtain ⟨m, C, g, b, ρ, hCP, -, hCW⟩ := rect_decomposition s hs A hA w hw ε hε (σ / 4) (by positivity) 1 one_pos
  let c : Fin m → ℝ := fun i => (μ (C i)).toReal
  have hc (i : Fin m) : 0 ≤ c i := ENNReal.toReal_nonneg
  let J : Finset (Fin m) := Finset.univ.filter fun i => ε < b i ∧ 0 < c i
  have hJ (i : Fin m) (hi : i ∈ J) : ε < b i ∧ 0 < c i := (Finset.mem_filter.mp hi).2
  let p : Fin m → ℝ := fun i => (b i - ε) * c i
  have hp : ∀ i ∈ J, 0 < p i := fun i hi => mul_pos (sub_pos.mpr (hJ i hi).1) (hJ i hi).2
  let S : ℝ := ∑ i ∈ J, p i
  have hcsum : ∑ i, c i ≤ (μ A).toReal := by
    have hfin (i : Fin m) : μ (C i) ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono (hCP.subset i))
    simp only [c]
    rw [← ENNReal.toReal_sum fun i _ => hfin i, ← measure_biUnion_finset (fun i _ j _ hij => hCP.disjoint i j hij)
      fun i _ => (hCP.compact i).measurableSet]
    exact ENNReal.toReal_mono hAfin (measure_mono (Set.iUnion₂_subset fun i _ => hCP.subset i))
  have hSW : W - σ / 2 ≤ S := by
    have h1 : ∑ i, b i * c i ≤ S + ε * ∑ i, c i := by
      have h2 : ∀ i, b i * c i ≤ (if ε < b i ∧ 0 < c i then p i else 0) + ε * c i := by
        intro i
        split_ifs with h
        · simp only [p]
          linarith
        · rw [zero_add]
          rcases not_and_or.mp h with h | h
          · exact mul_le_mul_of_nonneg_right (not_lt.mp h) (hc i)
          · rw [le_antisymm (not_lt.mp h) (hc i), mul_zero, mul_zero]
      refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      exact (Finset.sum_filter _ _).symm
    have h3 : ε * ∑ i, c i ≤ ε * (μ A).toReal := by gcongr
    have h4 := (abs_le.mp hCW).1
    change -(σ / 4) ≤ ∑ i, b i * c i - W at h4
    linarith
  have hS : 0 < S := by linarith
  have hWσ : 0 < W - σ := by linarith
  -- bounds between different pieces
  have hcross (i j : Fin m) : ∃ D : ℝ, 0 ≤ D ∧ (i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j,
      w x y * ENNReal.ofReal (‖x - y‖ ^ (-s)) ≤ ENNReal.ofReal D) := by
    by_cases hij : i = j
    · exact ⟨0, le_rfl, fun h => absurd hij h⟩
    · obtain ⟨D, hD, h⟩ := cross_bound s hs A w hw (C i) (C j) (hCP.compact i) (hCP.compact j) (hCP.subset i)
        (hCP.subset j) (hCP.disjoint i j hij)
      exact ⟨D, hD, fun _ => h⟩
  choose D hD hDb using hcross
  let D₀ : ℝ := ∑ i, ∑ j, D i j
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j
  have hDle (i j : Fin m) : D i j ≤ D₀ :=
    (Finset.single_le_sum (f := fun j => D i j) (fun j _ => hD i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, D i j) (fun i _ => Finset.sum_nonneg fun j _ => hD i j) (Finset.mem_univ i))
  -- the constant
  have hs4 : 1 < s / 4 := by linarith
  have hB : (1 + ε) ^ (2 * s) * e * (8 / S) ^ (s / 4) < (1 + σ) * (8 / (W - σ)) ^ (s / 4) * e := by
    have h1 : (8 / S) ^ (s / 4) ≤ (8 / (W - σ)) ^ (s / 4) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      exact div_le_div_of_nonneg_left (by norm_num) hWσ (by linarith)
    have h2 : 0 < (8 / (W - σ)) ^ (s / 4) := by positivity
    calc (1 + ε) ^ (2 * s) * e * (8 / S) ^ (s / 4) ≤ (1 + σ / 2) * e * (8 / (W - σ)) ^ (s / 4) := by gcongr
      _ < (1 + σ) * e * (8 / (W - σ)) ^ (s / 4) := by gcongr; linarith
      _ = _ := by ring
  have hev := real_limit J p hp S hS rfl (s / 4) hs4 _ _ ((1 + (J.card : ℝ)) ^ 2 * D₀) hB
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  let M : Fin m → ℕ := fun i => ⌈N * p i / S⌉₊
  have hM (i : Fin m) (hi : i ∈ J) : 0 < M i := Nat.ceil_pos.mpr (by have := hp i hi; positivity)
  have hM1 (i : Fin m) (hi : i ∈ J) : (M i : ℝ) ≤ N * p i / S + 1 :=
    (Nat.ceil_lt_add_one (by have := hp i hi; positivity)).le
  have hpts : ∀ i ∈ J, ∃ X : Finset (En n), (X : Set (En n)) ⊆ C i ∧ X.card = M i ∧ weightedEnergy s w X ≤
      ENNReal.ofReal ((1 + ε) ^ (2 * s) * (M i * (8 * M i / p i) ^ (s / 4) * e)) := fun i hi =>
    piece_points s hs w ε hε (C i) (hCP.compact i) (g i) (hCP.chart i) (b i - ε) (sub_pos.mpr (hJ i hi).1)
      (hCP.upper i (hJ i hi).1) (hJ i hi).2 (M i) (hM i hi)
  choose! X hXC hXcard hXE using hpts
  have hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (X i) (X j) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    exact Set.disjoint_left.mp (hCP.disjoint i j hij) (hXC i hi hx) (hXC j hj hx')
  have hU := union_energy s w J X (ENNReal.ofReal D₀) hdisj fun i hi j hj hij x hx y hy =>
    (hDb i j hij x (hXC i hi hx) y (hXC j hj hy)).trans (ENNReal.ofReal_le_ofReal (hDle i j))
  set U : Finset (En n) := J.biUnion X
  have hUcard : (U.card : ℝ) = ∑ i ∈ J, (M i : ℝ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hXcard i hi]
  have hUge : N ≤ U.card := by
    have h1 : (N : ℝ) ≤ U.card := by
      rw [hUcard]
      calc (N : ℝ) = ∑ i ∈ J, N * p i / S := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
            exact (mul_div_cancel_right₀ _ hS.ne').symm
        _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.le_ceil _
    exact_mod_cast h1
  have hUle : (U.card : ℝ) ≤ (1 + J.card) * N := by
    rw [hUcard]
    calc ∑ i ∈ J, (M i : ℝ) ≤ ∑ i ∈ J, (N * p i / S + 1) := Finset.sum_le_sum hM1
      _ = N + J.card := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        exact mul_div_cancel_right₀ _ hS.ne'
      _ ≤ (1 + J.card) * N := by nlinarith [Nat.cast_nonneg (α := ℝ) J.card]
  obtain ⟨Z, hZU, hZcard⟩ := Finset.exists_subset_card_eq hUge
  refine ⟨Z, fun x hx => ?_, hZcard, ?_⟩
  · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hZU hx)
    exact hCP.subset i (hXC i hi hxi)
  refine (weightedEnergy_mono s w hZU).trans (hU.trans ?_)
  refine (upper_finish J p hp S hS s (by linarith) _ e D₀ _ (by positivity) he.le hD₀ N M hM1 U.card _ hXE hUle hN).trans ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Real.rpow_add hN', Real.rpow_one, show 8 * (N : ℝ) / (W - σ) = N * (8 / (W - σ)) by ring,
    Real.mul_rpow hN'.le (by positivity)]
  ring

end D4Crystallization
