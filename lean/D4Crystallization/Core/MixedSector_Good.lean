-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.MixedSector_Score
public import D4Crystallization.Core.MixedSector_Dual
public import D4Crystallization.Core.IdealSimplex
public import D4Crystallization.Core.SlabStability

/-!
# The score of a simplex near the contact pyramid
-/

@[expose] public section
noncomputable section
namespace D4Crystallization.MixedSector

open Real MeasureTheory Filter Metric
open scoped ENNReal Classical InnerProductSpace
open _root_.D4.Cell

/-- `polytope_stable` for an arbitrary finite index type and `volume.real`. -/
lemma poly_stable (ι : Type) [Fintype ι] (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m) : ∃ C : ℝ, 0 < C ∧
    ∀ (n n' : ι → E4) (c c' : ι → ℝ) (ε : ℝ), 0 ≤ ε → (∀ i, m ≤ ‖n i‖) → (∀ i, ‖n' i - n i‖ ≤ ε) →
      (∀ i, |c' i - c i| ≤ ε) →
        |volume.real {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n' i, x⟫_ℝ ≤ c' i} -
          volume.real {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i}| ≤ C * ε := by
  obtain ⟨C, hC, h⟩ := polytope_stable (Fintype.card ι) ρ m hρ hm
  refine ⟨C, hC, fun n n' c c' ε hε h1 h2 h3 => ?_⟩
  let e := (Fintype.equivFin ι).symm
  have key := h (n ∘ e) (n' ∘ e) (c ∘ e) (c' ∘ e) ε hε (fun i => h1 _) (fun i => h2 _) (fun i => h3 _)
  have r : ∀ (n : ι → E4) (c : ι → ℝ), {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪(n ∘ e) i, x⟫_ℝ ≤ (c ∘ e) i} =
      {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i} := by
    intro n c
    ext x
    exact and_congr_right fun _ => e.forall_congr_right (q := fun i => ⟪n i, x⟫_ℝ ≤ c i)
  rwa [r, r] at key

lemma vol_repr (u : OrthonormalBasis (Fin 4) ℝ E4) {A : Set E4} (hA : MeasurableSet A) :
    volume.real {y | u.repr y ∈ A} = volume.real A := by
  rw [measureReal_def, measureReal_def]
  congr 1
  exact u.repr.measurePreserving.measure_preimage hA.nullMeasurableSet

lemma closed_sum (c : ℝ) : IsClosed {x : E4 | ∑ i, x i ≤ c} := isClosed_le (by fun_prop) continuous_const

lemma closed_coord (i : Fin 4) : IsClosed {x : E4 | 0 ≤ x i} := isClosed_le continuous_const (by fun_prop)

lemma closed_ball (c : ℝ) : IsClosed {x : E4 | ‖x‖ ≤ c} := isClosed_le (by fun_prop) continuous_const

lemma closed_all {ι : Type*} {f g : ι → E4 → ℝ} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsClosed {x | ∀ i, f i x ≤ g i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (hf i) (hg i)

variable {s : Fin 4 → E4} {z : E4} {u : OrthonormalBasis (Fin 4) ℝ E4} {ε : ℝ} {d : Fin 4 → E4}

lemma Corner.simp4_norm (h : Corner s z u ε) (hε : ε ≤ 1 / 20) {x : E4} (hx : x ∈ simp4 s z) : ‖x - z‖ ≤ 2 := by
  obtain ⟨w, hw, hs, rfl⟩ := hx
  rw [add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ i ∈ Finset.univ, ‖w i • (s i - z)‖ ≤ w i * 2 := by
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw i)]
    refine mul_le_mul_of_nonneg_left ?_ (hw i).le
    have := (abs_le.mp (h.norm_near i)).2
    linarith [sqrt_two_bounds.2]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  linarith

lemma Corner.simp4_ne_top (h : Corner s z u ε) (hε : ε ≤ 1 / 20) : volume (simp4 s z) ≠ ∞ := by
  refine measure_ne_top_of_subset (s := closedBall z 2) (fun x hx => ?_)
    (measure_closedBall_lt_top (μ := volume) (x := z) (r := 2)).ne
  rw [mem_closedBall, dist_eq_norm]
  exact h.simp4_norm hε hx

/-! ## Volume of the nearest region -/

/-- Normals of the nearest region of `√2 u 0` in the ideal pyramid. -/
def nVol (u : OrthonormalBasis (Fin 4) ℝ E4) : Fin 4 ⊕ Unit ⊕ Fin 3 → E4 :=
  Sum.elim (fun i => -((√2 / 2) • u i)) (Sum.elim (fun _ => ∑ i, (√2 / 2) • u i) fun j => √2 • (u j.succ - u 0))

def cVol : Fin 4 ⊕ Unit ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)

lemma nVol_norm (u : OrthonormalBasis (Fin 4) ℝ E4) (i) : 1 / 2 ≤ ‖nVol u i‖ := by
  have h2 := sqrt_two_bounds
  rcases i with i | i | i
  · simp only [nVol, Sum.elim_inl, norm_neg, norm_smul, u.norm_eq_one, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    linarith
  · simp only [nVol, Sum.elim_inl, Sum.elim_inr]
    nlinarith [u_sum_norm u, norm_nonneg (∑ i, (√2 / 2) • u i)]
  · simp only [nVol, Sum.elim_inr]
    rw [u_diff_norm u (Fin.succ_ne_zero i)]
    norm_num

lemma sum_smul_inner (u : OrthonormalBasis (Fin 4) ℝ E4) (y : E4) :
    ⟪∑ i, (√2 / 2) • u i, y⟫_ℝ = (√2 / 2) * ∑ i, u.repr y i := by
  rw [_root_.sum_inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, u.repr_apply_apply]

lemma sum_le_sqrt_iff (t : ℝ) : (√2 / 2) * t ≤ 1 ↔ t ≤ √2 := by
  have h2 := sqrt_two_bounds
  have := sqrt_two_mul
  constructor <;> intro h <;> nlinarith

lemma nVol_ideal (u : OrthonormalBasis (Fin 4) ℝ E4) :
    volume.real {y : E4 | ‖y‖ ≤ 2 ∧ ∀ i, ⟪nVol u i, y⟫_ℝ ≤ cVol i} = 1 / 24 := by
  have h2 := sqrt_two_bounds
  have h0 : 0 < √2 / 2 := by linarith
  have e : {y : E4 | ‖y‖ ≤ 2 ∧ ∀ i, ⟪nVol u i, y⟫_ℝ ≤ cVol i} =
      {y | u.repr y ∈ {x : E4 | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ √2 ∧ ∀ j, x j ≤ x 0}} := by
    ext y
    simp only [Set.mem_ofPred_eq, Sum.forall, nVol, cVol, Sum.elim_inl, Sum.elim_inr, sum_smul_inner,
      sum_le_sqrt_iff, inner_neg_left, real_inner_smul_left, inner_sub_left, ← u.repr_apply_apply]
    constructor
    · rintro ⟨_, a, b, c⟩
      refine ⟨fun i => ?_, b (), fun j => ?_⟩
      · have := a i
        by_contra! hn
        nlinarith
      · refine Fin.cases le_rfl (fun j => ?_) j
        have := c j
        by_contra! hn
        nlinarith
    · rintro ⟨a, b, c⟩
      refine ⟨?_, fun i => ?_, fun _ => b, fun j => ?_⟩
      · refine (norm_le_sum_inner u y).trans ?_
        have : ∀ i, |⟪u i, y⟫_ℝ| = u.repr y i := fun i => by
          rw [← u.repr_apply_apply, abs_of_nonneg (a i)]
        simp only [this]
        linarith
      · have := mul_nonneg h0.le (a i)
        linarith
      · nlinarith [c j.succ]
  rw [e, vol_repr]
  · exact simplex_share
  · refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact (closed_all (f := fun _ _ => 0) (g := fun i x => x i) (fun i => continuous_const)
        (fun i => by fun_prop)).measurableSet
    · exact (closed_sum _).measurableSet
    · exact (closed_all (f := fun i x => x i) (g := fun _ x => x 0) (fun i => by fun_prop)
        (fun i => by fun_prop)).measurableSet

/-- Normals of the nearest region in a corner. -/
def nVol' (s d : Fin 4 → E4) : Fin 4 ⊕ Unit ⊕ Fin 3 → E4 :=
  Sum.elim (fun i => -d i) (Sum.elim (fun _ => ∑ i, d i) fun j => s j.succ - s 0)

def cVol' (s : Fin 4 → E4) (z : E4) (ε : ℝ) : Fin 4 ⊕ Unit ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => -ε) (Sum.elim (fun _ => 1 - ε) fun j => (‖s j.succ - z‖ ^ 2 - ‖s 0 - z‖ ^ 2) / 2)

lemma nVol'_near (h : Corner s z u ε) (hd : Dual s z u ε d) (hε : 0 < ε) (i) : ‖nVol' s d i - nVol u i‖ ≤ 12 * ε := by
  rcases i with i | i | i
  · simp only [nVol, nVol', Sum.elim_inl]
    rw [neg_sub_neg, norm_sub_rev]
    linarith [hd.near i]
  · exact hd.sum_near
  · simp only [nVol, nVol', Sum.elim_inr]
    linarith [h.diff_near i.succ 0]

lemma cVol'_near (h : Corner s z u ε) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (i) : |cVol' s z ε i - cVol i| ≤ 12 * ε := by
  have h2 := sqrt_two_bounds
  have h3 := sqrt_two_mul
  rcases i with i | i | i
  · simp only [cVol, cVol', Sum.elim_inl]
    rw [sub_zero, abs_neg, abs_of_pos hε]
    linarith
  · simp only [cVol, cVol', Sum.elim_inl, Sum.elim_inr]
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
    linarith
  · simp only [cVol, cVol', Sum.elim_inr]
    have key : ∀ i, |‖s i - z‖ ^ 2 - 2| ≤ 4 * ε := by
      intro i
      obtain ⟨a, b⟩ := abs_le.mp (h.norm_near i)
      rw [abs_le]
      constructor <;> nlinarith
    obtain ⟨a, b⟩ := abs_le.mp (key i.succ)
    obtain ⟨a', b'⟩ := abs_le.mp (key 0)
    rw [abs_le]
    constructor <;> linarith

lemma nVol'_sub (h : Corner s z u ε) (hd : Dual s z u ε d) (hε : 0 < ε) {y : E4}
    (hy : ∀ i, ⟪nVol' s d i, y⟫_ℝ ≤ cVol' s z ε i) :
    z + y ∈ simp4 s z ∩ {x | ∀ i, ‖x - s 0‖ ≤ ‖x - s i‖} := by
  simp only [Sum.forall, nVol', cVol', Sum.elim_inl, Sum.elim_inr, inner_neg_left] at hy
  obtain ⟨a, b, c⟩ := hy
  refine ⟨(hd.mem_iff _).mpr ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · rw [add_sub_cancel_left]; linarith [a i]
  · rw [add_sub_cancel_left]; linarith [b ()]
  · refine Fin.cases le_rfl (fun j => ?_) i
    have e : ∀ i, ‖z + y - s i‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪s i - z, y⟫_ℝ + ‖s i - z‖ ^ 2 := by
      intro i
      have : z + y - s i = y - (s i - z) := by abel
      rw [this, norm_sub_sq_real, real_inner_comm]
    have c' := c j
    have e2 : s j.succ - s 0 = (s j.succ - z) - (s 0 - z) := by abel
    rw [e2, inner_sub_left] at c'
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [e, e]
    linarith

theorem good_volume : ∃ C : ℝ, 0 < C ∧ ∀ (s : Fin 4 → E4) (z : E4) (u : OrthonormalBasis (Fin 4) ℝ E4) (ε : ℝ),
    0 < ε → ε ≤ 1 / 20 → Corner s z u ε →
      1 / 24 - C * ε ≤ volume.real (simp4 s z ∩ {x | ∀ i, ‖x - s 0‖ ≤ ‖x - s i‖}) := by
  obtain ⟨C, hC, h⟩ := poly_stable (Fin 4 ⊕ Unit ⊕ Fin 3) 2 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C * 12, by positivity, fun s z u ε hε hε' hs => ?_⟩
  obtain ⟨d, hd⟩ := hs.exists_dual hε'
  have key := h (nVol u) (nVol' s d) cVol (cVol' s z ε) (12 * ε) (by positivity) (nVol_norm u)
    (nVol'_near hs hd hε) (cVol'_near hs hε hε')
  rw [nVol_ideal] at key
  have k1 := (abs_le.mp key).1
  have k2 : volume.real {x : E4 | ‖x‖ ≤ 2 ∧ ∀ i, ⟪nVol' s d i, x⟫_ℝ ≤ cVol' s z ε i} ≤
      volume.real (simp4 s z ∩ {x | ∀ i, ‖x - s 0‖ ≤ ‖x - s i‖}) := by
    have e : volume.real (simp4 s z ∩ {x | ∀ i, ‖x - s 0‖ ≤ ‖x - s i‖}) =
        volume.real ((z + ·) ⁻¹' (simp4 s z ∩ {x | ∀ i, ‖x - s 0‖ ≤ ‖x - s i‖})) := by
      rw [measureReal_def, measureReal_def, measure_preimage_add]
    rw [e]
    refine measureReal_mono (fun y hy => nVol'_sub hs hd hε hy.2) ?_
    rw [measure_preimage_add]
    exact measure_ne_top_of_subset Set.inter_subset_left (hs.simp4_ne_top hε')
  linarith

/-! ## The angle at a vertex -/

lemma ball_ideal (u : OrthonormalBasis (Fin 4) ℝ E4) (y : E4) : ‖u.repr y‖ = ‖y‖ := u.repr.norm_map y

/-- Normals of the direction cone at `√2 u 0`. -/
def nVert (u : OrthonormalBasis (Fin 4) ℝ E4) : Fin 3 ⊕ Unit → E4 :=
  Sum.elim (fun i => -((√2 / 2) • u i.succ)) (fun _ => ∑ i, (√2 / 2) • u i)

def nVert' (d : Fin 4 → E4) : Fin 3 ⊕ Unit → E4 := Sum.elim (fun i => -d i.succ) (fun _ => ∑ i, d i)

lemma nVert_norm (u : OrthonormalBasis (Fin 4) ℝ E4) (i) : 1 / 2 ≤ ‖nVert u i‖ := by
  rcases i with i | i
  · exact nVol_norm u (Sum.inl i.succ)
  · exact nVol_norm u (Sum.inr (Sum.inl ()))

lemma nVert'_near (hd : Dual s z u ε d) (hε : 0 < ε) (i) : ‖nVert' d i - nVert u i‖ ≤ 12 * ε := by
  rcases i with i | i
  · simp only [nVert, nVert', Sum.elim_inl]
    rw [neg_sub_neg, norm_sub_rev]
    linarith [hd.near i.succ]
  · exact hd.sum_near

lemma nVert_ideal (u : OrthonormalBasis (Fin 4) ℝ E4) :
    volume.real {y : E4 | ‖y‖ ≤ 1 ∧ ∀ i, ⟪nVert u i, y⟫_ℝ ≤ (fun _ => 0 : Fin 3 ⊕ Unit → ℝ) i} = 1 / 192 * unitB := by
  have h2 := sqrt_two_bounds
  have h0 : 0 < √2 / 2 := by linarith
  have e : {y : E4 | ‖y‖ ≤ 1 ∧ ∀ i, ⟪nVert u i, y⟫_ℝ ≤ (fun _ => 0 : Fin 3 ⊕ Unit → ℝ) i} =
      {y | u.repr y ∈ {d : E4 | ‖d‖ ≤ 1 ∧ (∀ j, j ≠ 0 → 0 ≤ d j) ∧ ∑ i, d i ≤ 0}} := by
    ext y
    simp only [Set.mem_ofPred_eq, Sum.forall, nVert, Sum.elim_inl, Sum.elim_inr, sum_smul_inner, ball_ideal,
      inner_neg_left, real_inner_smul_left, ← u.repr_apply_apply]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨a, b⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
        · exact absurd rfl hi
        have := a j
        by_contra! hn
        nlinarith
      · have := b ()
        by_contra! hn
        nlinarith
    · rintro ⟨a, b⟩
      refine ⟨fun i => ?_, fun _ => ?_⟩
      · have := mul_nonneg h0.le (a i.succ (Fin.succ_ne_zero i))
        linarith
      · nlinarith
  rw [e, vol_repr]
  · exact simplex_vertex_angle
  · refine MeasurableSet.inter (closed_ball 1).measurableSet (MeasurableSet.inter ?_ ?_)
    · change MeasurableSet {d : E4 | ∀ j : Fin 4, j ≠ 0 → 0 ≤ d j}
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      by_cases h : i = 0
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, true_imp_iff]
        exact (closed_coord i).measurableSet
    · exact (closed_sum _).measurableSet

lemma polar_ne_top {ι : Type*} (n : ι → E4) (c : ι → ℝ) (ρ : ℝ) :
    volume {x : E4 | ‖x‖ ≤ ρ ∧ ∀ i, ⟪n i, x⟫_ℝ ≤ c i} ≠ ∞ := by
  refine measure_ne_top_of_subset (s := closedBall 0 ρ) (fun x hx => ?_)
    (measure_closedBall_lt_top (μ := volume) (x := (0 : E4)) (r := ρ)).ne
  rw [mem_closedBall, dist_zero_right]
  exact hx.1

lemma vertex_sub (hd : Dual s z u ε d) : coneAt (simp4 s z) (s 0) ∩ closedBall 0 1 ⊆
    {y : E4 | ‖y‖ ≤ 1 ∧ ∀ i, ⟪nVert' d i, y⟫_ℝ ≤ (fun _ => 0 : Fin 3 ⊕ Unit → ℝ) i} := by
  rintro v ⟨⟨r, hr, hv⟩, hb⟩
  rw [mem_closedBall, dist_zero_right] at hb
  obtain ⟨a, b⟩ := (hd.mem_iff _).mp hv
  have e : s 0 + r • v - z = (s 0 - z) + r • v := by abel
  rw [e, inner_add_right, hd.sum_inner, real_inner_smul_right] at b
  refine ⟨hb, ?_⟩
  simp only [Sum.forall, nVert', Sum.elim_inl, Sum.elim_inr, inner_neg_left]
  refine ⟨fun i => ?_, fun _ => ?_⟩
  · have := a i.succ
    rw [e, inner_add_right, hd.dual, if_neg (Fin.succ_ne_zero i), zero_add, real_inner_smul_right] at this
    linarith [pos_of_mul_pos_right this hr.le]
  · by_contra! hn
    nlinarith [mul_pos hr hn]

theorem good_vertex : ∃ C : ℝ, 0 < C ∧ ∀ (s : Fin 4 → E4) (z : E4) (u : OrthonormalBasis (Fin 4) ℝ E4) (ε : ℝ),
    0 < ε → ε ≤ 1 / 20 → Corner s z u ε → angleAt (simp4 s z) (s 0) ≤ 1 / 192 + C * ε := by
  obtain ⟨C, hC, h⟩ := poly_stable (Fin 3 ⊕ Unit) 1 (1 / 2) (by norm_num) (by norm_num)
  have hB := unitB_pos
  refine ⟨C * 12 / unitB, by positivity, fun s z u ε hε hε' hs => ?_⟩
  obtain ⟨d, hd⟩ := hs.exists_dual hε'
  have key := h (nVert u) (nVert' d) (fun _ => 0) (fun _ => 0) (12 * ε) (by positivity) (nVert_norm u)
    (nVert'_near hd hε) (fun i => by simp; positivity)
  rw [nVert_ideal] at key
  have k1 := (abs_le.mp key).2
  refine (angleAt_le_of_subset (polar_ne_top _ _ _) (vertex_sub hd)).trans ?_
  rw [div_le_iff₀ hB]
  have : (1 / 192 + C * 12 / unitB * ε) * unitB = 1 / 192 * unitB + C * (12 * ε) := by field_simp
  rw [this]
  linarith

/-! ## The angle at the midpoint of an edge -/

def nEdge (u : OrthonormalBasis (Fin 4) ℝ E4) : Fin 2 ⊕ Unit → E4 :=
  Sum.elim (fun i => -((√2 / 2) • u i.succ.succ)) (fun _ => ∑ i, (√2 / 2) • u i)

def nEdge' (d : Fin 4 → E4) : Fin 2 ⊕ Unit → E4 := Sum.elim (fun i => -d i.succ.succ) (fun _ => ∑ i, d i)

lemma nEdge_norm (u : OrthonormalBasis (Fin 4) ℝ E4) (i) : 1 / 2 ≤ ‖nEdge u i‖ := by
  rcases i with i | i
  · exact nVol_norm u (Sum.inl i.succ.succ)
  · exact nVol_norm u (Sum.inr (Sum.inl ()))

lemma nEdge'_near (hd : Dual s z u ε d) (hε : 0 < ε) (i) : ‖nEdge' d i - nEdge u i‖ ≤ 12 * ε := by
  rcases i with i | i
  · simp only [nEdge, nEdge', Sum.elim_inl]
    rw [neg_sub_neg, norm_sub_rev]
    linarith [hd.near i.succ.succ]
  · exact hd.sum_near

lemma nEdge_ideal (u : OrthonormalBasis (Fin 4) ℝ E4) :
    volume.real {y : E4 | ‖y‖ ≤ 1 ∧ ∀ i, ⟪nEdge u i, y⟫_ℝ ≤ (fun _ => 0 : Fin 2 ⊕ Unit → ℝ) i} = 1 / 24 * unitB := by
  have h2 := sqrt_two_bounds
  have h0 : 0 < √2 / 2 := by linarith
  have e : {y : E4 | ‖y‖ ≤ 1 ∧ ∀ i, ⟪nEdge u i, y⟫_ℝ ≤ (fun _ => 0 : Fin 2 ⊕ Unit → ℝ) i} =
      {y | u.repr y ∈ {d : E4 | ‖d‖ ≤ 1 ∧ 0 ≤ d 2 ∧ 0 ≤ d 3 ∧ ∑ i, d i ≤ 0}} := by
    ext y
    simp only [Set.mem_ofPred_eq, Sum.forall, nEdge, Sum.elim_inl, Sum.elim_inr, sum_smul_inner, ball_ideal,
      inner_neg_left, real_inner_smul_left, ← u.repr_apply_apply, Fin.forall_fin_two]
    have e2 : (Fin.succ (Fin.succ 0) : Fin 4) = 2 := rfl
    have e3 : (Fin.succ (Fin.succ 1) : Fin 4) = 3 := rfl
    rw [e2, e3]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨⟨a, a'⟩, b⟩
      have b := b ()
      refine ⟨?_, ?_, ?_⟩ <;> by_contra! hn <;> nlinarith
    · rintro ⟨a, a', b⟩
      have a := mul_nonneg h0.le a
      have a' := mul_nonneg h0.le a'
      exact ⟨⟨by linarith, by linarith⟩, fun _ => by nlinarith⟩
  rw [e, vol_repr]
  · exact simplex_edge_angle
  · refine IsClosed.measurableSet ?_
    exact (closed_ball 1).inter ((closed_coord 2).inter ((closed_coord 3).inter (closed_sum 0)))

lemma Dual.norm_le (hd : Dual s z u ε d) (hε' : ε ≤ 1 / 20) (i) : ‖d i‖ ≤ 1 := by
  have := norm_add_le (d i - (√2 / 2) • u i) ((√2 / 2) • u i)
  rw [sub_add_cancel, norm_smul, u.norm_eq_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  linarith [hd.near i, sqrt_two_bounds.2]

lemma edge_sub (hd : Dual s z u ε d) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) :
    {y : E4 | ‖y‖ ≤ 1 ∧ ∀ i, ⟪nEdge' d i, y⟫_ℝ ≤ (fun _ => -ε : Fin 2 ⊕ Unit → ℝ) i} ⊆
      coneAt (simp4 s z) ((1 / 2 : ℝ) • (s 0 + s 1)) ∩ closedBall 0 1 := by
  rintro v ⟨hb, hv⟩
  simp only [Sum.forall, nEdge', Sum.elim_inl, Sum.elim_inr, inner_neg_left, Fin.forall_fin_two] at hv
  obtain ⟨⟨a, a'⟩, b⟩ := hv
  have b := b ()
  have e2 : (Fin.succ (Fin.succ 0) : Fin 4) = 2 := rfl
  have e3 : (Fin.succ (Fin.succ 1) : Fin 4) = 3 := rfl
  rw [e2] at a
  rw [e3] at a'
  refine ⟨⟨1 / 8, by norm_num, (hd.mem_iff _).mpr ?_⟩, by rwa [mem_closedBall, dist_zero_right]⟩
  have e : (1 / 2 : ℝ) • (s 0 + s 1) + (1 / 8 : ℝ) • v - z =
      (1 / 2 : ℝ) • (s 0 - z) + (1 / 2 : ℝ) • (s 1 - z) + (1 / 8 : ℝ) • v := by module
  have hdv : ∀ i, |⟪d i, v⟫_ℝ| ≤ 1 := fun i => (abs_real_inner_le_norm _ _).trans
    (mul_le_one₀ (hd.norm_le hε' i) (norm_nonneg _) hb)
  rw [e]
  simp only [inner_add_right, real_inner_smul_right, hd.sum_inner, hd.dual]
  refine ⟨?_, by linarith⟩
  have h0 := (abs_le.mp (hdv 0)).1
  have h1 := (abs_le.mp (hdv 1)).1
  intro i
  fin_cases i <;> simp <;> linarith

theorem good_edge : ∃ C : ℝ, 0 < C ∧ ∀ (s : Fin 4 → E4) (z : E4) (u : OrthonormalBasis (Fin 4) ℝ E4) (ε : ℝ),
    0 < ε → ε ≤ 1 / 20 → Corner s z u ε →
      1 / 24 - C * ε ≤ angleAt (simp4 s z) ((1 / 2 : ℝ) • (s 0 + s 1)) := by
  obtain ⟨C, hC, h⟩ := poly_stable (Fin 2 ⊕ Unit) 1 (1 / 2) (by norm_num) (by norm_num)
  have hB := unitB_pos
  refine ⟨C * 12 / unitB, by positivity, fun s z u ε hε hε' hs => ?_⟩
  obtain ⟨d, hd⟩ := hs.exists_dual hε'
  have key := h (nEdge u) (nEdge' d) (fun _ => 0) (fun _ => -ε) (12 * ε) (by positivity) (nEdge_norm u)
    (nEdge'_near hd hε) (fun i => by rw [sub_zero, abs_neg, abs_of_pos hε]; linarith)
  rw [nEdge_ideal] at key
  have k1 := (abs_le.mp key).1
  refine le_trans ?_ (le_angleAt_of_subset (edge_sub hd hε hε'))
  rw [le_div_iff₀ hB]
  have : (1 / 24 - C * 12 / unitB * ε) * unitB = 1 / 24 * unitB - C * (12 * ε) := by field_simp
  rw [this]
  linarith

theorem good_edge' : ∃ C : ℝ, 0 < C ∧ ∀ (s : Fin 4 → E4) (z : E4) (u : OrthonormalBasis (Fin 4) ℝ E4) (ε : ℝ),
    0 < ε → ε ≤ 1 / 20 → Corner s z u ε → ∀ j : Fin 3,
      1 / 24 - C * ε ≤ angleAt (simp4 s z) ((1 / 2 : ℝ) • (s 0 + s j.succ)) := by
  obtain ⟨C, hC, h⟩ := good_edge
  refine ⟨C, hC, fun s z u ε hε hε' hs j => ?_⟩
  have key := h _ z _ ε hε hε' (hs.perm (Equiv.swap 1 j.succ))
  rw [simp4_perm] at key
  have e0 : Equiv.swap (1 : Fin 4) j.succ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  simpa only [Function.comp_apply, e0, Equiv.swap_apply_left] using key

/-! ## The score -/

lemma cubicWeight_ge {t ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (ht : t ≤ 2 + 2 * ε) : 1 - 9 * ε ≤ cubicWeight t := by
  have h8 : (2.8 : ℝ) < √8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp : 0 < √8 - 2 := by linarith
  have h1 : 1 - 3 * ε ≤ max 0 (√8 - t) / (√8 - 2) := by
    rw [le_div_iff₀ hp]
    refine le_trans ?_ (le_max_right _ _)
    nlinarith
  have h0 : 0 ≤ 1 - 3 * ε := by linarith
  unfold cubicWeight
  refine le_trans ?_ (pow_le_pow_left₀ h0 h1 3)
  nlinarith [mul_nonneg hε.le hε.le, mul_nonneg (mul_nonneg hε.le hε.le) h0]

lemma angleAt_le_one (K : Set E4) (p : E4) : angleAt K p ≤ 1 :=
  (div_le_one unitB_pos).mpr (measureReal_mono Set.inter_subset_right measure_closedBall_lt_top.ne)

theorem good_score : ∃ C : ℝ, 0 < C ∧ ∀ (s : Fin 4 → E4) (z : E4) (u : OrthonormalBasis (Fin 4) ℝ E4) (ε : ℝ),
    0 < ε → ε ≤ 1 / 20 → Corner s z u ε →
      -(C * ε) ≤ volume.real (simp4 s z ∩ {x | ∀ i, ‖x - s 0‖ ≤ ‖x - s i‖}) - 12 * angleAt (simp4 s z) (s 0) +
        1 / 6 * ∑ j : Fin 3, cubicWeight ‖s j.succ - s 0‖ * angleAt (simp4 s z) ((1 / 2 : ℝ) • (s 0 + s j.succ)) := by
  obtain ⟨C1, hC1, h1⟩ := good_volume
  obtain ⟨C2, hC2, h2⟩ := good_vertex
  obtain ⟨C3, hC3, h3⟩ := good_edge'
  refine ⟨C1 + 12 * C2 + C3 + 9, by positivity, fun s z u ε hε hε' hs => ?_⟩
  have k1 := h1 s z u ε hε hε' hs
  have k2 := h2 s z u ε hε hε' hs
  have k3 : ∀ j : Fin 3, 1 / 24 - C3 * ε - 9 * ε ≤
      cubicWeight ‖s j.succ - s 0‖ * angleAt (simp4 s z) ((1 / 2 : ℝ) • (s 0 + s j.succ)) := by
    intro j
    have a := h3 s z u ε hε hε' hs j
    have b : ‖s j.succ - s 0‖ ≤ 2 + 2 * ε := by
      have := norm_add_le (s j.succ - s 0 - √2 • (u j.succ - u 0)) (√2 • (u j.succ - u 0))
      rw [sub_add_cancel, u_diff_norm u (Fin.succ_ne_zero j)] at this
      linarith [hs.diff_near j.succ 0]
    have c := cubicWeight_ge hε hε' b
    have d0 := angleAt_nonneg (simp4 s z) ((1 / 2 : ℝ) • (s 0 + s j.succ))
    have d1 := angleAt_le_one (simp4 s z) ((1 / 2 : ℝ) • (s 0 + s j.succ))
    nlinarith [mul_le_mul_of_nonneg_right c d0, mul_nonneg hε.le (sub_nonneg.mpr d1)]
  have k4 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => k3 j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at k4
  nlinarith

end D4Crystallization.MixedSector
