-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The three volumes of the contact pyramid
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-! ### Counting the images of one region under isometries -/

/-- If the isometries `T i` move `K` onto pieces that cover `B`, lie in `B` and meet only in a null set, then the volume of `B` is the number
of the pieces times the volume of `K`. -/
private lemma card_mul_volume {ι : Type} [Fintype ι] (T : ι → E4 ≃ₗᵢ[ℝ] E4) {K B N : Set E4}
    (hK : MeasurableSet K) (hN : volume N = 0) (hsub : ∀ i x, T i x ∈ K → x ∈ B)
    (hcov : ∀ x ∈ B, ∃ i, T i x ∈ K)
    (huniq : ∀ x, x ∉ N → ∀ i j, T i x ∈ K → T j x ∈ K → i = j) :
    (Fintype.card ι : ℝ≥0∞) * volume K = volume B := by
  have hB : B = ⋃ i, T i ⁻¹' K := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage]
    exact ⟨hcov x, fun ⟨i, hi⟩ => hsub i x hi⟩
  have hvol : ∀ i, volume (T i ⁻¹' K) = volume K := fun i =>
    (T i).measurePreserving.measure_preimage hK.nullMeasurableSet
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun i => T i ⁻¹' K) :=
    fun i j hij => measure_mono_null
      (fun x hx => by_contra fun hxN => hij (huniq x hxN i j hx.1 hx.2)) hN
  have hmeas : ∀ i, NullMeasurableSet (T i ⁻¹' K) volume := fun i =>
    ((T i).continuous.measurable hK).nullMeasurableSet
  rw [hB, measure_iUnion₀ hdisj hmeas, tsum_fintype]
  simp [hvol]

private lemma null_of_linear (f : E4 →ₗ[ℝ] ℝ) (v : E4) (hv : f v ≠ 0) :
    volume {x : E4 | f x = 0} = 0 := by
  have h : LinearMap.ker f ≠ ⊤ := by
    intro htop
    exact hv (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  exact Measure.addHaar_submodule volume (LinearMap.ker f) h

private def coordMap (i : Fin 4) : E4 →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coordMap_apply (i : Fin 4) (x : E4) : coordMap i x = x i := rfl

private lemma null_coord (i : Fin 4) : volume {x : E4 | x i = 0} = 0 :=
  null_of_linear (coordMap i) (WithLp.toLp 2 fun _ => 1) (by simp [coordMap_apply])

private lemma null_eq {i j : Fin 4} (hij : i ≠ j) : volume {x : E4 | x i = x j} = 0 := by
  have h := null_of_linear (coordMap i - coordMap j)
    (WithLp.toLp 2 fun k => if k = i then 1 else 0) (by simp [coordMap_apply, hij.symm])
  simpa [coordMap_apply, sub_eq_zero] using h

/-- The points with two equal coordinates. -/
private def eqSet : Set E4 := {x | ¬ Function.Injective fun i => x i}

private lemma eqSet_null : volume eqSet = 0 := by
  have h : eqSet ⊆ ⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ _ : i ≠ j, {x : E4 | x i = x j} := by
    intro x hx
    simp only [eqSet, Function.Injective, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨i, j, hxy, hij⟩ := hx
    simp only [Set.mem_iUnion]
    exact ⟨i, j, hij, hxy⟩
  refine measure_mono_null h ?_
  exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => null_eq hij

/-- The points with a zero coordinate. -/
private def zeroSet : Set E4 := {x | ∃ i, x i = 0}

private lemma zeroSet_null : volume zeroSet = 0 := by
  have h : zeroSet = ⋃ i : Fin 4, {x : E4 | x i = 0} := by
    ext x
    simp [zeroSet]
  rw [h]
  exact measure_iUnion_null fun i => null_coord i

/-! ### Permutations -/

private def permIso (σ : Equiv.Perm (Fin 4)) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm

private lemma permIso_apply (σ : Equiv.Perm (Fin 4)) (x : E4) (i : Fin 4) :
    permIso σ x i = x (σ i) := rfl

private def monoSet : Set E4 := {y | y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3}

private lemma mem_monoSet (y : E4) : y ∈ monoSet ↔ Monotone fun i => y i := by
  rw [Fin.monotone_iff_le_succ]
  simp [Fin.forall_fin_succ, monoSet]

private lemma monoSet_measurable : MeasurableSet monoSet := by
  have h : ∀ i j : Fin 4, MeasurableSet {y : E4 | y i ≤ y j} := fun i j =>
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  exact (h 0 1).inter ((h 1 2).inter (h 2 3))

/-- The ordered part of a set that is invariant under permutations has `1/24` of the volume. -/
private lemma perm_volume {S : Set E4} (hS : MeasurableSet S)
    (hinv : ∀ σ x, permIso σ x ∈ S ↔ x ∈ S) :
    24 * volume (S ∩ monoSet) = volume S := by
  have h := card_mul_volume permIso (K := S ∩ monoSet) (B := S) (N := eqSet)
    (hS.inter monoSet_measurable) eqSet_null (fun σ x hx => (hinv σ x).mp hx.1) ?_ ?_
  · simpa [Fintype.card_perm, Nat.factorial] using h
  · intro x hx
    refine ⟨Tuple.sort fun i => x i, (hinv _ x).mpr hx, ?_⟩
    rw [mem_monoSet]
    exact Tuple.monotone_sort fun i => x i
  · intro x hx σ τ hσ hτ
    have hinj : Function.Injective fun i => x i := not_not.mp hx
    have h1 := (mem_monoSet _).mp hσ.2
    have h2 := (mem_monoSet _).mp hτ.2
    have h3 := Tuple.unique_monotone (f := fun i => x i) (σ := σ) (τ := τ) h1 h2
    exact Equiv.ext fun i => hinj (congrFun h3 i)

/-! ### Sign changes -/

private def signIso (ε : Fin 4 → Bool) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if ε i = true then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private lemma signIso_apply (ε : Fin 4 → Bool) (x : E4) (i : Fin 4) :
    signIso ε x i = if ε i = true then -x i else x i := by
  have h : signIso ε x i =
      (if ε i = true then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x i) := rfl
  rw [h]
  split_ifs <;> simp

/-- The part of the ball in the orthant `x ≥ 0`. -/
private def orthant : Set E4 := {x | ‖x‖ ≤ 1 ∧ ∀ i, 0 ≤ x i}

private lemma ball_measurable : MeasurableSet {x : E4 | ‖x‖ ≤ 1} :=
  (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

private lemma nonneg_measurable : MeasurableSet {x : E4 | ∀ i, 0 ≤ x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

private lemma orthant_measurable : MeasurableSet orthant :=
  ball_measurable.inter nonneg_measurable

private lemma orthant_volume : 16 * volume orthant = volume {x : E4 | ‖x‖ ≤ 1} := by
  have h := card_mul_volume signIso (K := orthant) (B := {x : E4 | ‖x‖ ≤ 1}) (N := zeroSet)
    orthant_measurable zeroSet_null
    (fun ε x hx => by simpa using hx.1) ?_ ?_
  · simpa using h
  · intro x hx
    refine ⟨fun i => decide (x i < 0), by simpa using hx, fun i => ?_⟩
    rw [signIso_apply]
    by_cases h : x i < 0
    · simp [h, h.le]
    · simpa [h] using not_lt.mp h
  · intro x hx ε δ hε hδ
    funext i
    have hxi : x i ≠ 0 := fun h => hx ⟨i, h⟩
    have h1 := hε.2 i
    have h2 := hδ.2 i
    rw [signIso_apply] at h1 h2
    cases hεi : ε i <;> cases hδi : δ i <;> simp [hεi, hδi] at h1 h2 ⊢ <;>
      exact hxi (le_antisymm (by assumption) (by assumption))

private lemma ordered_volume :
    384 * volume (orthant ∩ monoSet) = volume {x : E4 | ‖x‖ ≤ 1} := by
  have h := perm_volume orthant_measurable (fun σ x => by
    simp only [orthant, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map, permIso_apply]
    exact and_congr_right fun _ => σ.forall_congr_right (q := fun i => 0 ≤ x i))
  rw [← orthant_volume, ← h, ← mul_assoc]
  norm_num

private def flipIso (b : Bool) : E4 ≃ₗᵢ[ℝ] E4 := signIso fun i => b && decide (i = 0)

/-- The ordered part of the ball with `|x 0| ≤ x 1 ≤ x 2 ≤ x 3`. -/
private def absSet : Set E4 := {y | ‖y‖ ≤ 1 ∧ |y 0| ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3}

private lemma mem_ordered (y : E4) :
    y ∈ orthant ∩ monoSet ↔ ‖y‖ ≤ 1 ∧ 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3 := by
  simp only [orthant, monoSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
    Fin.forall_fin_zero]
  constructor
  · rintro ⟨⟨h, h0, -⟩, h1, h2, h3⟩
    exact ⟨h, h0, h1, h2, h3⟩
  · rintro ⟨h, h0, h1, h2, h3⟩
    exact ⟨⟨h, h0, h0.trans h1, (h0.trans h1).trans h2, ((h0.trans h1).trans h2).trans h3,
      trivial⟩, h1, h2, h3⟩

private lemma mem_flip (b : Bool) (x : E4) :
    flipIso b x ∈ orthant ∩ monoSet ↔ ‖x‖ ≤ 1 ∧ 0 ≤ (if b = true then -x 0 else x 0) ∧
      (if b = true then -x 0 else x 0) ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 := by
  rw [mem_ordered, flipIso, LinearIsometryEquiv.norm_map]
  simp [signIso_apply]

private lemma abs_volume : 2 * volume (orthant ∩ monoSet) = volume absSet := by
  have h := card_mul_volume flipIso (K := orthant ∩ monoSet) (B := absSet) (N := zeroSet)
    (orthant_measurable.inter monoSet_measurable) zeroSet_null ?_ ?_ ?_
  · simpa using h
  · intro b x hx
    rw [mem_flip] at hx
    obtain ⟨h, h0, h1, h2, h3⟩ := hx
    refine ⟨h, ?_, h2, h3⟩
    cases b <;> simp at h0 h1
    · rwa [abs_of_nonneg h0]
    · rwa [abs_of_nonpos h0]
  · rintro x ⟨h, h1, h2, h3⟩
    by_cases h0 : 0 ≤ x 0
    · refine ⟨false, (mem_flip _ _).mpr ⟨h, ?_⟩⟩
      rw [abs_of_nonneg h0] at h1
      simpa using ⟨h0, h1, h2, h3⟩
    · refine ⟨true, (mem_flip _ _).mpr ⟨h, ?_⟩⟩
      have h0' := (not_le.mp h0).le
      rw [abs_of_nonpos h0'] at h1
      simpa using ⟨h0', h1, h2, h3⟩
  · intro x hx b c hb hc
    have hx0 : x 0 ≠ 0 := fun h => hx ⟨0, h⟩
    have h1 := ((mem_flip _ _).mp hb).2.1
    have h2 := ((mem_flip _ _).mp hc).2.1
    cases b <;> cases c <;> simp at h1 h2 ⊢ <;>
      exact hx0 (le_antisymm (by assumption) (by assumption))

/-! ### Matrices of determinant `±1` -/

private lemma volume_matrix (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : |M.det| = 1) (s : Set E4) :
    volume {x : E4 | WithLp.toLp 2 (M.mulVec fun i => x i) ∈ s} = volume s := by
  have hdet : LinearMap.det (Matrix.toEuclideanLin M) = M.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have h := Measure.addHaar_preimage_linearMap (volume : Measure E4)
    (f := Matrix.toEuclideanLin M) (by rw [hdet]; intro h; simp [h] at hM) s
  rw [hdet, abs_inv, hM] at h
  simp only [inv_one, ENNReal.ofReal_one, one_mul] at h
  rw [← h]
  rfl

private lemma norm_le_one_iff (x : E4) :
    ‖x‖ ≤ 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

private def edgeMat : Matrix (Fin 4) (Fin 4) ℝ :=
  (√2)⁻¹ • !![1, 0, 0, -1; 1, 0, 0, 1; 0, -1, -1, 0; 0, -1, 1, 0]

private def vertexMat : Matrix (Fin 4) (Fin 4) ℝ :=
  (√2)⁻¹ • !![0, 0, -1, 1; 0, 0, 1, 1; -1, -1, 0, 0; -1, 1, 0, 0]

private def shareMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 1, 1; 1, 1, 1, 1]

private lemma inv_sqrt_two_sq : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_pow : ((√2)⁻¹ : ℝ) ^ 4 = 1 / 4 := by
  rw [show ((√2)⁻¹ : ℝ) ^ 4 = (((√2)⁻¹ : ℝ) ^ 2) ^ 2 by ring, inv_sqrt_two_sq]
  norm_num

private lemma edgeMat_det : |edgeMat.det| = 1 := by
  rw [edgeMat, Matrix.det_smul, Fintype.card_fin, inv_sqrt_two_pow]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

private lemma vertexMat_det : |vertexMat.det| = 1 := by
  rw [vertexMat, Matrix.det_smul, Fintype.card_fin, inv_sqrt_two_pow]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

private lemma shareMat_det : |shareMat.det| = 1 := by
  rw [shareMat]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

private lemma edge_mem (d : E4) :
    WithLp.toLp 2 (edgeMat.mulVec fun i => d i) ∈ {x : E4 | ‖x‖ ≤ 1} ∩ monoSet ↔
      ‖d‖ ≤ 1 ∧ 0 ≤ d 2 ∧ 0 ≤ d 3 ∧ ∑ i, d i ≤ 0 := by
  have hc : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hsq := inv_sqrt_two_sq
  have e0 : edgeMat.mulVec (fun i => d i) 0 = (√2)⁻¹ * (d 0 - d 3) := by
    simp [edgeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have e1 : edgeMat.mulVec (fun i => d i) 1 = (√2)⁻¹ * (d 0 + d 3) := by
    simp [edgeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have e2 : edgeMat.mulVec (fun i => d i) 2 = (√2)⁻¹ * (-d 1 - d 2) := by
    simp [edgeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have e3 : edgeMat.mulVec (fun i => d i) 3 = (√2)⁻¹ * (d 2 - d 1) := by
    simp [edgeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, monoSet, norm_le_one_iff, Fin.sum_univ_four,
    e0, e1, e2, e3, mul_le_mul_iff_of_pos_left hc]
  have hn : ((√2)⁻¹ * (d 0 - d 3)) ^ 2 + ((√2)⁻¹ * (d 0 + d 3)) ^ 2 + ((√2)⁻¹ * (-d 1 - d 2)) ^ 2 +
      ((√2)⁻¹ * (d 2 - d 1)) ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 := by
    linear_combination 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) * hsq
  rw [hn]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma forall_ne_zero (d : E4) :
    (∀ j, j ≠ 0 → 0 ≤ d j) ↔ 0 ≤ d 1 ∧ 0 ≤ d 2 ∧ 0 ≤ d 3 := by
  refine ⟨fun h => ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ j hj
  fin_cases j
  · exact absurd rfl hj
  · exact h1
  · exact h2
  · exact h3

private lemma vertex_mem (d : E4) :
    WithLp.toLp 2 (vertexMat.mulVec fun i => d i) ∈ absSet ↔
      ‖d‖ ≤ 1 ∧ (∀ j, j ≠ 0 → 0 ≤ d j) ∧ ∑ i, d i ≤ 0 := by
  have hc : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hsq := inv_sqrt_two_sq
  have e0 : vertexMat.mulVec (fun i => d i) 0 = (√2)⁻¹ * (d 3 - d 2) := by
    simp [vertexMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have e1 : vertexMat.mulVec (fun i => d i) 1 = (√2)⁻¹ * (d 2 + d 3) := by
    simp [vertexMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have e2 : vertexMat.mulVec (fun i => d i) 2 = (√2)⁻¹ * (-d 0 - d 1) := by
    simp [vertexMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have e3 : vertexMat.mulVec (fun i => d i) 3 = (√2)⁻¹ * (d 1 - d 0) := by
    simp [vertexMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  simp only [forall_ne_zero, Set.mem_ofPred_eq, absSet, norm_le_one_iff, Fin.sum_univ_four,
    e0, e1, e2, e3, abs_le, ← mul_neg, mul_le_mul_iff_of_pos_left hc]
  have hn : ((√2)⁻¹ * (d 3 - d 2)) ^ 2 + ((√2)⁻¹ * (d 2 + d 3)) ^ 2 + ((√2)⁻¹ * (-d 0 - d 1)) ^ 2 +
      ((√2)⁻¹ * (d 1 - d 0)) ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 := by
    linear_combination 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) * hsq
  rw [hn]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> linarith
  · obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### The simplex -/

/-- The cube `[0, √2]⁴`. -/
private def cube : Set E4 := {x | ∀ i, 0 ≤ x i ∧ x i ≤ √2}

private def simplexSet : Set E4 := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ √2}

private lemma cube_eq : cube = WithLp.ofLp ⁻¹' (Set.Icc (0 : Fin 4 → ℝ) fun _ => √2) := by
  ext x
  simp [cube, Set.mem_Icc, Pi.le_def, forall_and]

private lemma cube_measurable : MeasurableSet cube := by
  rw [cube_eq]
  exact measurableSet_Icc.preimage (by fun_prop)

private lemma cube_volume : volume cube = 4 := by
  rw [cube_eq, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity),
    show (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma forall_four (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩ i
  fin_cases i <;> assumption

private lemma share_mem (x : E4) :
    WithLp.toLp 2 (shareMat.mulVec fun i => x i) ∈ cube ∩ monoSet ↔ x ∈ simplexSet := by
  have e0 : shareMat.mulVec (fun i => x i) 0 = x 3 := by
    simp [shareMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have e1 : shareMat.mulVec (fun i => x i) 1 = x 2 + x 3 := by
    simp [shareMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have e2 : shareMat.mulVec (fun i => x i) 2 = x 1 + x 2 + x 3 := by
    simp [shareMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have e3 : shareMat.mulVec (fun i => x i) 3 = x 0 + x 1 + x 2 + x 3 := by
    simp [shareMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cube, simplexSet, monoSet, Fin.sum_univ_four,
    forall_four, e0, e1, e2, e3]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩ <;> linarith

private lemma simplex_volume : 24 * volume simplexSet = 4 := by
  have h1 := perm_volume cube_measurable (fun σ x => by
    simp only [cube, Set.mem_ofPred_eq, permIso_apply]
    exact σ.forall_congr_right (q := fun i => 0 ≤ x i ∧ x i ≤ √2))
  have h2 := volume_matrix shareMat shareMat_det (cube ∩ monoSet)
  simp only [share_mem, Set.ofPred_mem_eq] at h2
  rw [h2, h1, cube_volume]

/-- The part of the simplex where the coordinate `0` is the largest. -/
private def shareSet : Set E4 := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ √2 ∧ ∀ j, x j ≤ x 0}

private lemma shareSet_measurable : MeasurableSet shareSet := by
  have h1 : MeasurableSet {x : E4 | ∑ i, x i ≤ √2} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h2 : MeasurableSet {x : E4 | ∀ j, x j ≤ x 0} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  exact nonneg_measurable.inter (h1.inter h2)

private lemma mem_swap (i : Fin 4) (x : E4) :
    permIso (Equiv.swap 0 i) x ∈ shareSet ↔ x ∈ simplexSet ∧ ∀ j, x j ≤ x i := by
  simp only [shareSet, simplexSet, Set.mem_ofPred_eq, permIso_apply, Equiv.swap_apply_left]
  rw [Equiv.sum_comp (Equiv.swap 0 i) fun k => x k,
    (Equiv.swap 0 i).forall_congr_right (q := fun k => 0 ≤ x k),
    (Equiv.swap 0 i).forall_congr_right (q := fun k => x k ≤ x i), and_assoc]

private lemma share_volume : 4 * volume shareSet = volume simplexSet := by
  have h := card_mul_volume (fun i : Fin 4 => permIso (Equiv.swap 0 i)) (K := shareSet)
    (B := simplexSet) (N := eqSet) shareSet_measurable eqSet_null
    (fun i x hx => ((mem_swap i x).mp hx).1) ?_ ?_
  · simpa using h
  · intro x hx
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => x i
    exact ⟨i, (mem_swap i x).mpr ⟨hx, hi⟩⟩
  · intro x hx i j hi hj
    have hinj : Function.Injective fun i => x i := not_not.mp hx
    exact hinj (le_antisymm (((mem_swap j x).mp hj).2 i) (((mem_swap i x).mp hi).2 j))

private lemma unitBall_eq : {x : E4 | ‖x‖ ≤ 1} = Metric.closedBall (0 : E4) 1 := by
  ext x
  simp

/-- The part of the simplex `{x ≥ 0, ∑ x ≤ √2}` that is nearest to the vertex `√2 e₀` among the four base vertices has volume `1/24`. -/
theorem simplex_share : (volume {x : E4 | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ √2 ∧ ∀ j, x j ≤ x 0}).toReal = 1 / 24 := by
  have h := congrArg ENNReal.toReal simplex_volume
  rw [← share_volume, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  norm_num at h
  change (volume shareSet).toReal = 1 / 24
  linarith

/-- The direction cone of the simplex at the vertex `√2 e₀` fills `1/192` of the ball. -/
theorem simplex_vertex_angle : (volume {d : E4 | ‖d‖ ≤ 1 ∧ (∀ j, j ≠ 0 → 0 ≤ d j) ∧ ∑ i, d i ≤ 0}).toReal =
    1 / 192 * (volume (Metric.closedBall (0 : E4) 1)).toReal := by
  have h1 := volume_matrix vertexMat vertexMat_det absSet
  simp only [vertex_mem] at h1
  have h2 := congrArg ENNReal.toReal ordered_volume
  have h3 := congrArg ENNReal.toReal abs_volume
  rw [ENNReal.toReal_mul] at h2 h3
  rw [h1, ← h3, ← unitBall_eq, ← h2]
  norm_num
  ring

/-- The direction cone at the midpoint of the edge from `√2 e₀` to `√2 e₁` fills `1/24` of the ball. -/
theorem simplex_edge_angle : (volume {d : E4 | ‖d‖ ≤ 1 ∧ 0 ≤ d 2 ∧ 0 ≤ d 3 ∧ ∑ i, d i ≤ 0}).toReal =
    1 / 24 * (volume (Metric.closedBall (0 : E4) 1)).toReal := by
  have h1 := volume_matrix edgeMat edgeMat_det ({x : E4 | ‖x‖ ≤ 1} ∩ monoSet)
  simp only [edge_mem] at h1
  have h2 := congrArg ENNReal.toReal (perm_volume ball_measurable fun σ x => by
    simp only [Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map])
  rw [ENNReal.toReal_mul] at h2
  rw [h1, ← unitBall_eq, ← h2]
  norm_num
  ring

end D4Crystallization
