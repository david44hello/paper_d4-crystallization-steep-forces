-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import D4Crystallization.Proofs.Thermo

/-!
# The density of scaled copies of H
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma smul_mem_ball_zero_iff {t ρ : ℝ} (ht : 0 < t) (x : E4) :
    t • x ∈ Metric.ball (0 : E4) ρ ↔
      x ∈ Metric.ball (0 : E4) (ρ / t) := by
  simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]
  rw [lt_div_iff₀ ht, mul_comm t ‖x‖]

private lemma scaled_inter_ball (Λ : Set E4) (t ρ : ℝ) (ht : 0 < t) :
    ((fun x : E4 => t • x) '' Λ) ∩ Metric.ball 0 ρ =
      (fun x : E4 => t • x) '' (Λ ∩ Metric.ball 0 (ρ / t)) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hball⟩
    exact ⟨y, ⟨hy, (smul_mem_ball_zero_iff ht y).mp hball⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hball⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (smul_mem_ball_zero_iff ht y).mpr hball⟩

private lemma ballCount_scaled (Λ : Set E4) (t ρ : ℝ) (ht : 0 < t) :
    ballCount ((fun x : E4 => t • x) '' Λ) ρ = ballCount Λ (ρ / t) := by
  have hinj : Function.Injective (fun x : E4 => t • x) := by
    intro x y hxy
    have h := congrArg (fun z : E4 => t⁻¹ • z) hxy
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using h
  unfold ballCount
  rw [scaled_inter_ball Λ t ρ ht, hinj.encard_image]

/-! ## Coordinate descriptions of the half-open tilings -/

/-- The coset `s(1,1,1,1) + 2ℤ⁴`. -/
private def Lsh (s : ℝ) : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, ∀ i, x i = s + 2 * z i}

/-- The half-open cube `[0,2)⁴`. -/
private def cube : Set E4 :=
  {x | ∀ i, 0 ≤ x i ∧ x i < 2}

/-- The half-open cube with lower corner `q` and side length two. -/
private def tile (q : E4) : Set E4 :=
  {x | ∀ i, q i ≤ x i ∧ x i < q i + 2}

private lemma H_eq_union : H = Lsh 0 ∪ Lsh 1 := by
  simp only [H, Lsh, zero_add]

private lemma Lsh_disjoint : Disjoint (Lsh 0) (Lsh 1) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := hx'
  have hr : (2 : ℝ) * (z 0 : ℝ) = 1 + 2 * (w 0 : ℝ) := by
    linarith [hz 0, hw 0]
  have hi : (2 : ℤ) * z 0 = 1 + 2 * w 0 := by
    exact_mod_cast hr
  omega

private lemma mem_tile_iff_sub_mem_cube (q x : E4) :
    x ∈ tile q ↔ x - q ∈ cube := by
  change (∀ i, q i ≤ x i ∧ x i < q i + 2) ↔
    (∀ i, 0 ≤ x i - q i ∧ x i - q i < 2)
  constructor
  · intro hx i
    obtain ⟨hlo, hhi⟩ := hx i
    constructor <;> linarith
  · intro hx i
    obtain ⟨hlo, hhi⟩ := hx i
    constructor <;> linarith

/-- Taking the coordinatewise floor selects a tile in any prescribed coset. -/
private lemma Lsh_tiles_cover (s : ℝ) (x : E4) :
    ∃ q ∈ Lsh s, x ∈ tile q := by
  let z : Fin 4 → ℤ := fun i => ⌊(x i - s) / 2⌋
  let q : E4 := WithLp.toLp 2 (fun i => s + 2 * (z i : ℝ))
  refine ⟨q, ⟨z, fun i => rfl⟩, ?_⟩
  change ∀ i, q i ≤ x i ∧ x i < q i + 2
  intro i
  have hlo : (z i : ℝ) ≤ (x i - s) / 2 := Int.floor_le _
  have hhi : (x i - s) / 2 < (z i : ℝ) + 1 := Int.lt_floor_add_one _
  change s + 2 * (z i : ℝ) ≤ x i ∧
    x i < s + 2 * (z i : ℝ) + 2
  constructor <;> linarith

/-- Distinct corners in the same coset give disjoint half-open tiles. -/
private lemma Lsh_tiles_disjoint {s : ℝ} {q q' : E4}
    (hq : q ∈ Lsh s) (hq' : q' ∈ Lsh s) (hne : q ≠ q') :
    Disjoint (tile q) (tile q') := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  apply hne
  obtain ⟨z, hz⟩ := hq
  obtain ⟨w, hw⟩ := hq'
  ext i
  obtain ⟨hxlo, hxhi⟩ := hx i
  obtain ⟨hx'lo, hx'hi⟩ := hx' i
  rw [hz i] at hxlo hxhi
  rw [hw i] at hx'lo hx'hi
  have hzwR : (z i : ℝ) < (w i : ℝ) + 1 := by
    linarith
  have hwzR : (w i : ℝ) < (z i : ℝ) + 1 := by
    linarith
  have hzw : z i < w i + 1 := by
    exact_mod_cast hzwR
  have hwz : w i < z i + 1 := by
    exact_mod_cast hwzR
  have heq : z i = w i := by omega
  calc
    q i = s + 2 * (z i : ℝ) := hz i
    _ = s + 2 * (w i : ℝ) := by rw [heq]
    _ = q' i := (hw i).symm

private lemma Lsh_countable (s : ℝ) : (Lsh s).Countable := by
  refine (Set.countable_range
    (fun z : Fin 4 → ℤ =>
      (WithLp.toLp 2 (fun i => s + 2 * (z i : ℝ)) : E4))).mono ?_
  rintro x ⟨z, hz⟩
  exact ⟨z, by ext i; exact (hz i).symm⟩

/-! ## Volumes and sizes of the tiles -/

private lemma measurableSet_cube : MeasurableSet cube := by
  have hc :
      cube = (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹'
        (Set.univ.pi fun _ => Set.Ico 0 2) := by
    ext y
    simp [cube]
  rw [hc]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin 4)).measurable

private lemma volume_cube : volume cube = 16 := by
  have hc :
      cube = (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹'
        (Set.univ.pi fun _ => Set.Ico 0 2) := by
    ext y
    simp [cube]
  have hpi := Real.volume_pi_Ico
    (ι := Fin 4) (a := fun _ => 0) (b := fun _ => 2)
  rw [hc, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, hpi]
  simp
  norm_num

private lemma cube_norm_lt {y : E4} (hy : y ∈ cube) : ‖y‖ < 4 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
  calc
    ∑ i, ‖y i‖ ^ 2 < ∑ _i : Fin 4, (2 : ℝ) ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
      have h := hy i
      nlinarith [h.1, h.2]
    _ = 4 ^ 2 := by simp; norm_num

private lemma tile_eq_preimage (q : E4) :
    tile q = (fun x : E4 => -q + x) ⁻¹' cube := by
  ext x
  change x ∈ tile q ↔ -q + x ∈ cube
  rw [neg_add_eq_sub]
  exact mem_tile_iff_sub_mem_cube q x

private lemma measurableSet_tile (q : E4) : MeasurableSet (tile q) := by
  rw [tile_eq_preimage]
  exact measurableSet_cube.preimage (measurable_const.add measurable_id)

private lemma volume_tile (q : E4) : volume (tile q) = 16 := by
  rw [tile_eq_preimage, measure_preimage_add, volume_cube]

/-! ## Inner and outer volume bounds for each coset -/

private lemma cover_count (s ρ : ℝ) :
    volume (Metric.ball (0 : E4) (ρ - 4)) ≤
      16 * ((Lsh s ∩ Metric.ball 0 ρ).encard : ENNReal) := by
  set S := Lsh s ∩ Metric.ball (0 : E4) ρ
  have hScount : S.Countable :=
    (Lsh_countable s).mono Set.inter_subset_left
  have hcover : Metric.ball (0 : E4) (ρ - 4) ⊆ ⋃ p ∈ S, tile p := by
    intro x hx
    obtain ⟨q, hq, hxt⟩ := Lsh_tiles_cover s x
    have hqx : dist q x < 4 := by
      rw [dist_comm, dist_eq_norm]
      exact cube_norm_lt ((mem_tile_iff_sub_mem_cube q x).mp hxt)
    have hqS : q ∈ S := by
      refine ⟨hq, ?_⟩
      rw [Metric.mem_ball] at hx ⊢
      calc
        dist q 0 ≤ dist q x + dist x 0 := dist_triangle _ _ _
        _ < ρ := by linarith
    exact Set.mem_biUnion hqS hxt
  calc
    volume (Metric.ball (0 : E4) (ρ - 4)) ≤
        volume (⋃ p ∈ S, tile p) := measure_mono hcover
    _ ≤ ∑' p : S, volume (tile (p : E4)) :=
      measure_biUnion_le _ hScount _
    _ = ∑' _p : S, (16 : ENNReal) := by
      congr 1
      ext p
      exact volume_tile _
    _ = (S.encard : ENNReal) * 16 := ENNReal.tsum_set_const S 16
    _ = 16 * (S.encard : ENNReal) := mul_comm _ _

private lemma outer_count (s ρ : ℝ) :
    16 * ((Lsh s ∩ Metric.ball (0 : E4) ρ).encard : ENNReal) ≤
      volume (Metric.ball (0 : E4) (ρ + 4)) := by
  set S := Lsh s ∩ Metric.ball (0 : E4) ρ
  have hScount : S.Countable :=
    (Lsh_countable s).mono Set.inter_subset_left
  letI : Countable S := hScount.to_subtype
  have hdisj :
      Pairwise (fun p q : S => Disjoint (tile (p : E4)) (tile (q : E4))) := by
    intro p q hpq
    exact Lsh_tiles_disjoint p.property.1 q.property.1
      (fun h => hpq (Subtype.ext h))
  have hvol :
      volume (⋃ p : S, tile (p : E4)) =
        ∑' p : S, volume (tile (p : E4)) :=
    measure_iUnion hdisj (fun p => measurableSet_tile (p : E4))
  calc
    16 * (S.encard : ENNReal) = ∑' _p : S, (16 : ENNReal) := by
      rw [ENNReal.tsum_set_const S 16, mul_comm]
    _ = ∑' p : S, volume (tile (p : E4)) := by
      congr 1
      ext p
      exact (volume_tile _).symm
    _ = volume (⋃ p : S, tile (p : E4)) := hvol.symm
    _ ≤ volume (Metric.ball (0 : E4) (ρ + 4)) := by
      apply measure_mono
      intro x hx
      obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hx
      have hxpdist : dist x (p : E4) < 4 := by
        rw [dist_eq_norm]
        exact cube_norm_lt ((mem_tile_iff_sub_mem_cube (p : E4) x).mp hxp)
      have hpball := p.property.2
      rw [Metric.mem_ball] at hpball ⊢
      calc
        dist x 0 ≤ dist x (p : E4) + dist (p : E4) 0 :=
          dist_triangle _ _ _
        _ < ρ + 4 := by linarith

/-! ## Combining the two cosets -/

private lemma ballCount_H_split (ρ : ℝ) :
    ballCount H ρ =
      ((Lsh 0 ∩ Metric.ball (0 : E4) ρ).encard : ENNReal) +
        ((Lsh 1 ∩ Metric.ball (0 : E4) ρ).encard : ENNReal) := by
  have hd :
      Disjoint (Lsh 0 ∩ Metric.ball (0 : E4) ρ)
        (Lsh 1 ∩ Metric.ball (0 : E4) ρ) :=
    Lsh_disjoint.mono Set.inter_subset_left Set.inter_subset_left
  unfold ballCount
  rw [H_eq_union, Set.union_inter_distrib_right, Set.encard_union_eq hd]
  simp

private lemma H_volume_bounds (ρ : ℝ) :
    volume (Metric.ball (0 : E4) (ρ - 4)) ≤ 8 * ballCount H ρ ∧
      8 * ballCount H ρ ≤ volume (Metric.ball (0 : E4) (ρ + 4)) := by
  let N0 : ENNReal := (Lsh 0 ∩ Metric.ball (0 : E4) ρ).encard
  let N1 : ENNReal := (Lsh 1 ∩ Metric.ball (0 : E4) ρ).encard
  let A : ENNReal := volume (Metric.ball (0 : E4) (ρ - 4))
  let B : ENNReal := volume (Metric.ball (0 : E4) (ρ + 4))
  have h0L : A ≤ 16 * N0 := cover_count 0 ρ
  have h1L : A ≤ 16 * N1 := cover_count 1 ρ
  have h0U : 16 * N0 ≤ B := outer_count 0 ρ
  have h1U : 16 * N1 ≤ B := outer_count 1 ρ
  have hsplit : ballCount H ρ = N0 + N1 := ballCount_H_split ρ
  have hhalf2 : (1 / 2 : ENNReal) * 2 = 1 := by
    rw [one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hhalf16 : (1 / 2 : ENNReal) * 16 = 8 := by
    rw [show (16 : ENNReal) = 2 * 8 by norm_num,
      ← mul_assoc, hhalf2, one_mul]
  change A ≤ 8 * ballCount H ρ ∧ 8 * ballCount H ρ ≤ B
  constructor
  · rw [hsplit]
    calc
      A = (1 / 2 : ENNReal) * (A + A) := by
        rw [← two_mul, ← mul_assoc, hhalf2, one_mul]
      _ ≤ (1 / 2 : ENNReal) * (16 * N0 + 16 * N1) := by
        gcongr <;> assumption
      _ = 8 * (N0 + N1) := by
        rw [← mul_add, ← mul_assoc, hhalf16]
  · rw [hsplit]
    calc
      8 * (N0 + N1) = (1 / 2 : ENNReal) * (16 * N0 + 16 * N1) := by
        rw [← mul_add, ← mul_assoc, hhalf16]
      _ ≤ (1 / 2 : ENNReal) * (B + B) := by
        gcongr <;> assumption
      _ = B := by
        rw [← two_mul, ← mul_assoc, hhalf2, one_mul]

/-! ## Normalizing the geometric bounds -/

private lemma volume_ball_eq (c : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) =
      ENNReal.ofReal (r ^ 4) * volume (Metric.ball (0 : E4) 1) := by
  rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin]

private lemma volume_ball_toReal (c : E4) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball c r)).toReal =
      r ^ 4 * (volume (Metric.ball (0 : E4) 1)).toReal := by
  rw [volume_ball_eq c hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- Normalize the volume bounds by passing through finite real quantities. -/
private lemma normalize_volume_bounds (N : ENNReal) (a b ρ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hinner : volume (Metric.ball (0 : E4) a) ≤ 8 * N)
    (houter : 8 * N ≤ volume (Metric.ball (0 : E4) b)) :
    ENNReal.ofReal (a ^ 4 / (8 * ρ ^ 4)) ≤
        N / volume (Metric.ball (0 : E4) ρ) ∧
      N / volume (Metric.ball (0 : E4) ρ) ≤
        ENNReal.ofReal (b ^ 4 / (8 * ρ ^ 4)) := by
  let C : ℝ := (volume (Metric.ball (0 : E4) 1)).toReal
  have hC : 0 < C := by
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : E4) (by norm_num : (0 : ℝ) < 1)).ne'
      measure_ball_lt_top.ne
  have hNle : N ≤ 8 * N := by
    calc
      N = 1 * N := (one_mul N).symm
      _ ≤ 8 * N := by
        gcongr <;> norm_num
  have hNtop : N ≠ ⊤ :=
    (lt_of_le_of_lt (hNle.trans houter) measure_ball_lt_top).ne
  have h8Ntop : (8 : ENNReal) * N ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hNtop
  have hinnerR : a ^ 4 * C ≤ 8 * N.toReal := by
    have h := ENNReal.toReal_mono h8Ntop hinner
    rw [volume_ball_toReal 0 ha, ENNReal.toReal_mul] at h
    norm_num at h
    exact h
  have houterR : 8 * N.toReal ≤ b ^ 4 * C := by
    have hBtop : volume (Metric.ball (0 : E4) b) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have h := ENNReal.toReal_mono hBtop houter
    rw [ENNReal.toReal_mul, volume_ball_toReal 0 hb] at h
    norm_num at h
    exact h
  have hVzero : volume (Metric.ball (0 : E4) ρ) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E4) hρ).ne'
  have hqtop : N / volume (Metric.ball (0 : E4) ρ) ≠ ⊤ :=
    ENNReal.div_ne_top hNtop hVzero
  have hquot :
      N / volume (Metric.ball (0 : E4) ρ) =
        ENNReal.ofReal (N.toReal / (ρ ^ 4 * C)) := by
    calc
      N / volume (Metric.ball (0 : E4) ρ) =
          ENNReal.ofReal ((N / volume (Metric.ball (0 : E4) ρ)).toReal) :=
        (ENNReal.ofReal_toReal hqtop).symm
      _ = ENNReal.ofReal (N.toReal / (ρ ^ 4 * C)) := by
        rw [ENNReal.toReal_div, volume_ball_toReal 0 hρ.le]
  have hden8 : 0 < 8 * ρ ^ 4 := by positivity
  have hdenC : 0 < ρ ^ 4 * C := by positivity
  constructor
  · rw [hquot]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ hden8 hdenC).mpr
    calc
      a ^ 4 * (ρ ^ 4 * C) = (a ^ 4 * C) * ρ ^ 4 := by ring
      _ ≤ (8 * N.toReal) * ρ ^ 4 :=
        mul_le_mul_of_nonneg_right hinnerR (by positivity)
      _ = N.toReal * (8 * ρ ^ 4) := by ring
  · rw [hquot]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ hdenC hden8).mpr
    calc
      N.toReal * (8 * ρ ^ 4) = (8 * N.toReal) * ρ ^ 4 := by ring
      _ ≤ (b ^ 4 * C) * ρ ^ 4 :=
        mul_le_mul_of_nonneg_right houterR (by positivity)
      _ = b ^ 4 * (ρ ^ 4 * C) := by ring

/-- The geometric estimate: the two cosets of `H`, tiled by
half-open cubes of side two, give matching inner and outer ball bounds. -/
private lemma scaled_H_density_bounds (t : ℝ) (ht : 0 < t) (ρ : ℝ)
    (hρ : 4 * t ≤ ρ) :
    ENNReal.ofReal ((1 / (8 * t ^ 4)) * (1 - 4 * t / ρ) ^ 4) ≤
        ballCount ((fun x : E4 => t • x) '' H) ρ /
          volume (Metric.ball (0 : E4) ρ) ∧
      ballCount ((fun x : E4 => t • x) '' H) ρ /
          volume (Metric.ball (0 : E4) ρ) ≤
        ENNReal.ofReal ((1 / (8 * t ^ 4)) * (1 + 4 * t / ρ) ^ 4) := by
  simp only [ballCount_scaled H t ρ ht]
  have hρpos : 0 < ρ := by linarith
  have hminus_nonneg : 0 ≤ ρ / t - 4 := by
    have hdiv : (4 : ℝ) ≤ ρ / t := (le_div_iff₀ ht).mpr hρ
    linarith
  have hplus_nonneg : 0 ≤ ρ / t + 4 := by positivity
  obtain ⟨hinner, houter⟩ := H_volume_bounds (ρ / t)
  have h := normalize_volume_bounds
    (ballCount H (ρ / t)) (ρ / t - 4) (ρ / t + 4) ρ
    hminus_nonneg hplus_nonneg hρpos hinner houter
  have hminus_eq :
      (ρ / t - 4) ^ 4 / (8 * ρ ^ 4) =
        (1 / (8 * t ^ 4)) * (1 - 4 * t / ρ) ^ 4 := by
    field_simp [ht.ne', hρpos.ne'] <;> ring
  have hplus_eq :
      (ρ / t + 4) ^ 4 / (8 * ρ ^ 4) =
        (1 / (8 * t ^ 4)) * (1 + 4 * t / ρ) ^ 4 := by
    field_simp [ht.ne', hρpos.ne'] <;> ring
  simpa only [hminus_eq, hplus_eq] using h

/-- The lattice `t H` has density `1/(8 t⁴)`: its lower and upper densities agree. -/
theorem density_scaled_H (t : ℝ) (ht : 0 < t) :
    lowerDensity ((fun x : E4 => t • x) '' H) = ENNReal.ofReal (1 / (8 * t ^ 4)) ∧
      upperDensity ((fun x : E4 => t • x) '' H) = ENNReal.ofReal (1 / (8 * t ^ 4)) := by
  let c : ℝ := 1 / (8 * t ^ 4)
  have hinv : Tendsto (fun ρ : ℝ => ρ⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hshift : Tendsto (fun ρ : ℝ => 4 * t / ρ) atTop (nhds (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul hinv :
        Tendsto (fun ρ : ℝ => (4 * t) * ρ⁻¹) atTop
          (nhds ((4 * t) * 0)))
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds (1 : ℝ)) :=
    tendsto_const_nhds
  have hminus :
      Tendsto (fun ρ : ℝ => 1 - 4 * t / ρ) atTop (nhds (1 : ℝ)) := by
    simpa only [sub_zero] using hone.sub hshift
  have hplus :
      Tendsto (fun ρ : ℝ => 1 + 4 * t / ρ) atTop (nhds (1 : ℝ)) := by
    simpa only [add_zero] using hone.add hshift
  have hc : Tendsto (fun _ : ℝ => c) atTop (nhds c) :=
    tendsto_const_nhds
  have hloReal :
      Tendsto (fun ρ : ℝ => c * (1 - 4 * t / ρ) ^ 4) atTop (nhds c) := by
    simpa only [one_pow, mul_one] using hc.mul (hminus.pow 4)
  have hhiReal :
      Tendsto (fun ρ : ℝ => c * (1 + 4 * t / ρ) ^ 4) atTop (nhds c) := by
    simpa only [one_pow, mul_one] using hc.mul (hplus.pow 4)
  have hlo :
      Tendsto (fun ρ : ℝ => ENNReal.ofReal (c * (1 - 4 * t / ρ) ^ 4))
        atTop (nhds (ENNReal.ofReal c)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hloReal
  have hhi :
      Tendsto (fun ρ : ℝ => ENNReal.ofReal (c * (1 + 4 * t / ρ) ^ 4))
        atTop (nhds (ENNReal.ofReal c)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hhiReal
  have hbounds := (eventually_ge_atTop (4 * t)).mono
    (fun ρ hρ => scaled_H_density_bounds t ht ρ hρ)
  have hlim :
      Tendsto
        (fun ρ : ℝ =>
          ballCount ((fun x : E4 => t • x) '' H) ρ /
            volume (Metric.ball (0 : E4) ρ))
        atTop (nhds (ENNReal.ofReal c)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hbounds.mono fun _ h => h.1)
      (hbounds.mono fun _ h => h.2)
  exact ⟨hlim.liminf_eq, hlim.limsup_eq⟩

end D4Crystallization
