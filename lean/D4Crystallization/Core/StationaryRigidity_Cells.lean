-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.StationaryRigidity_Law
public import D4Crystallization.Proofs.Lattice

/-!
# Volumes of cubes, and the number of points of a rigid motion of H in a cube

The translates of `[0,2)³ × [0,1)` by `H` are disjoint. So a rigid motion of `H` has at most `(2n+8)⁴/8` points in the cube
`[-n, n)⁴`.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical

theorem volume_coordBox (a b : Fin 4 → ℝ) :
    volume {x : E4 | ∀ i, a i ≤ x i ∧ x i < b i} = ∏ i, ENNReal.ofReal (b i - a i) := by
  have hc : {x : E4 | ∀ i, a i ≤ x i ∧ x i < b i} =
      (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹' (Set.univ.pi fun i => Set.Ico (a i) (b i)) := by
    ext y
    simp
  rw [hc, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]

theorem volume_cube_symm (c : ℝ) (hc : 0 ≤ c) :
    volume {x : E4 | ∀ i, -c ≤ x i ∧ x i < c} = ENNReal.ofReal ((2 * c) ^ 4) := by
  rw [volume_coordBox (fun _ => -c) fun _ => c, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by linarith)]
  congr 2
  ring

/-- The sides of the fundamental cell of `H`. -/
def motifSide : Fin 4 → ℝ := ![2, 2, 2, 1]

/-- The fundamental cell `[0,2)³ × [0,1)` of `H`. -/
def motif : Set E4 := {x | ∀ i, 0 ≤ x i ∧ x i < motifSide i}

theorem motifSide_le (i : Fin 4) : motifSide i ≤ 2 := by fin_cases i <;> norm_num [motifSide]

theorem measurableSet_motif : MeasurableSet motif := by
  have h : motif = ⋂ i, {x : E4 | 0 ≤ x i} ∩ {x : E4 | x i < motifSide i} := by
    ext x; simp [motif]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable fun x : E4 => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

theorem volume_motif : volume motif = 8 := by
  have h := volume_coordBox (fun _ => 0) motifSide
  rw [motif, h, Fin.prod_univ_four]
  simp only [motifSide, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem norm_le_of_mem_motif {x : E4} (hx : x ∈ motif) : ‖x‖ ≤ 4 := by
  have h := norm_le_two_mul x 2 (by norm_num) fun i => by
    rw [abs_of_nonneg (hx i).1]
    exact (hx i).2.le.trans (motifSide_le i)
  linarith

/-- Two vectors of `H` whose cells have a common point agree. -/
theorem motif_unique {h k y : E4} (hh : h ∈ H) (hk : k ∈ H) (h1 : y - h ∈ motif) (h2 : y - k ∈ motif) : h = k := by
  have hd : ∀ i, |(h - k) i| < motifSide i := by
    intro i
    have h3 := h1 i
    have h4 := h2 i
    simp only [PiLp.sub_apply] at h3 h4 ⊢
    rw [abs_lt]
    constructor <;> linarith
  rcases sec1_1_H_lattice_covolume_proof.2.1 h hh k hk with ⟨z, hz⟩ | ⟨z, hz⟩
  · have hz0 : ∀ i, z i = 0 := by
      intro i
      have h5 := (hd i).trans_le (motifSide_le i)
      rw [hz i, abs_mul, abs_two] at h5
      have h6 : |(z i : ℝ)| < 1 := by linarith
      have h7 : |z i| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 h7
    refine sub_eq_zero.1 (PiLp.ext fun i => ?_)
    rw [hz i, hz0 i]
    simp
  · exfalso
    have h5 := hd 3
    rw [hz 3] at h5
    have h6 : |1 + 2 * (z 3 : ℝ)| < 1 := by simpa [motifSide] using h5
    have h7 : |1 + 2 * z 3| < 1 := by exact_mod_cast h6
    have h8 := Int.abs_lt_one_iff.1 h7
    omega

/-- The cell at the point `p` of the rigid motion `f '' H`. -/
def movedMotif (f : E4 ≃ᵢ E4) (p : E4) : Set E4 := f '' {y | y - f.symm p ∈ motif}

theorem movedMotif_eq (f : E4 ≃ᵢ E4) (p : E4) : movedMotif f p = f.symm ⁻¹' ((fun y => y - f.symm p) ⁻¹' motif) := by
  rw [movedMotif, ← f.preimage_symm]
  rfl

theorem measurableSet_movedMotif (f : E4 ≃ᵢ E4) (p : E4) : MeasurableSet (movedMotif f p) := by
  rw [movedMotif_eq]
  exact f.symm.continuous.measurable ((measurable_id.sub_const _) measurableSet_motif)

theorem measurePreserving_isometry (f : E4 ≃ᵢ E4) : MeasurePreserving f (volume : Measure E4) volume := by
  have h := f.measurePreserving_euclideanHausdorffMeasure 4
  have h2 : (Measure.euclideanHausdorffMeasure 4 : Measure E4) = volume := by
    exact EuclideanSpace.euclideanHausdorffMeasure_eq_volume 4
  rwa [h2] at h

theorem volume_movedMotif (f : E4 ≃ᵢ E4) (p : E4) : volume (movedMotif f p) = 8 := by
  have hm : MeasurableSet ((fun y : E4 => y - f.symm p) ⁻¹' motif) := (measurable_id.sub_const _) measurableSet_motif
  rw [movedMotif_eq, (measurePreserving_isometry f.symm).measure_preimage hm.nullMeasurableSet,
    (measurePreserving_sub_right volume (f.symm p)).measure_preimage measurableSet_motif.nullMeasurableSet, volume_motif]

theorem movedMotif_subset (f : E4 ≃ᵢ E4) {p : E4} {n : ℕ} (hp : p ∈ box n) :
    movedMotif f p ⊆ {x : E4 | ∀ i, -((n : ℝ) + 4) ≤ x i ∧ x i < (n : ℝ) + 4} := by
  rintro _ ⟨y, hy, rfl⟩ i
  have h1 : ‖f y - p‖ ≤ 4 := by
    have h2 : dist (f y) (f (f.symm p)) = dist y (f.symm p) := f.isometry.dist_eq _ _
    rw [f.apply_symm_apply, dist_eq_norm, dist_eq_norm] at h2
    rw [h2]
    exact norm_le_of_mem_motif hy
  have h3 := (coord_abs_le (f y - p) i).trans h1
  rw [PiLp.sub_apply, abs_le] at h3
  have h4 := hp i
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- A rigid motion of `H` has at most `(2n+8)⁴/8` points in `[-n, n)⁴`. -/
theorem card_motion_le (f : E4 ≃ᵢ E4) (n : ℕ) (S : Finset E4) (hS : ∀ p ∈ S, p ∈ f '' H ∧ p ∈ box n) :
    8 * (S.card : ℝ) ≤ (2 * n + 8) ^ 4 := by
  have hdisj : (S : Set E4).PairwiseDisjoint (movedMotif f) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
    obtain rfl := f.injective he
    obtain ⟨h, hh, rfl⟩ := (hS p hp).1
    obtain ⟨k, hk, rfl⟩ := (hS q hq).1
    simp only [Set.mem_setOf_eq, f.symm_apply_apply] at hy hy'
    exact hpq (congrArg f (motif_unique hh hk hy hy'))
  have h1 := measure_biUnion_finset (μ := volume) hdisj fun p _ => measurableSet_movedMotif f p
  simp_rw [volume_movedMotif, Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : volume (⋃ p ∈ S, movedMotif f p) ≤ ENNReal.ofReal ((2 * ((n : ℝ) + 4)) ^ 4) := by
    rw [← volume_cube_symm _ (by positivity)]
    exact measure_mono (Set.iUnion₂_subset fun p hp => movedMotif_subset f (hS p hp).2)
  rw [h1] at h2
  have h3 : (S.card : ℝ≥0∞) * 8 = ENNReal.ofReal ((S.card : ℝ) * 8) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    norm_num
  rw [h3, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  calc 8 * (S.card : ℝ) = S.card * 8 := by ring
    _ ≤ _ := h2
    _ = _ := by ring

end D4Crystallization
