-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Pyramids over the facets of the 24-cell
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace Pointwise

/-- The cone of the points whose largest inner product with a root is the one with `r`. -/
def rootCone (r : E4) : Set E4 := {x | ∀ s ∈ R, ⟪x, s⟫_ℝ ≤ ⟪x, r⟫_ℝ}

private lemma rootCone_zero_mem (r : E4) : (0 : E4) ∈ rootCone r := by
  intro s hs
  simp

private lemma rootCone_isClosed (r : E4) : IsClosed (rootCone r) := by
  simp only [rootCone, Set.setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)

private lemma rootCone_measurableSet (r : E4) : MeasurableSet (rootCone r) :=
  (rootCone_isClosed r).measurableSet

private lemma rootCone_convex (r : E4) : Convex ℝ (rootCone r) := by
  intro x hx y hy a b ha hb hab s hs
  simp only [inner_add_left, real_inner_smul_left]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hx s hs) ha)
    (mul_le_mul_of_nonneg_left (hy s hs) hb)

private lemma roots_finite : R.Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [eq_1_3_root_shell_proof.2]
  decide

private lemma roots_nonempty : R.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ)), ?_⟩
  rw [eq_1_3_root_shell_proof.1]
  exact Or.inr (fun _ => Or.inl rfl)

theorem rootCone_cover (x : E4) : ∃ r ∈ R, x ∈ rootCone r := by
  let S : Finset E4 := roots_finite.toFinset
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := roots_nonempty
    exact ⟨r, by simpa [S] using hr⟩
  obtain ⟨r, hr, hmax⟩ :=
    S.exists_max_image (fun s : E4 => ⟪x, s⟫_ℝ) hS
  refine ⟨r, ?_, ?_⟩
  · simpa [S] using hr
  · intro s hs
    exact hmax s (by simpa [S] using hs)

/-- A hyperplane orthogonal to a nonzero vector has zero four-dimensional volume. -/
private lemma inner_hyperplane_volume_zero (v : E4) (hv : v ≠ 0) :
    volume {x : E4 | ⟪x, v⟫_ℝ = 0} = 0 := by
  let P : Submodule ℝ E4 :=
    { carrier := {x | ⟪x, v⟫_ℝ = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change ⟪x, v⟫_ℝ = 0 at hx
        change ⟪y, v⟫_ℝ = 0 at hy
        change ⟪x + y, v⟫_ℝ = 0
        rw [inner_add_left, hx, hy, add_zero]
      smul_mem' := by
        intro a x hx
        change ⟪x, v⟫_ℝ = 0 at hx
        change ⟪a • x, v⟫_ℝ = 0
        rw [real_inner_smul_left, hx, mul_zero] }
  have hP : P ≠ ⊤ := by
    intro htop
    have hvP : v ∈ P := by
      rw [htop]
      trivial
    have hinner : ⟪v, v⟫_ℝ = 0 := hvP
    exact hv (inner_self_eq_zero.mp hinner)
  exact Measure.addHaar_submodule volume P hP

theorem rootCone_null (r : E4) (hr : r ∈ R) (s : E4) (hs : s ∈ R) (hrs : r ≠ s) :
    volume (rootCone r ∩ rootCone s) = 0 := by
  have hsub :
      rootCone r ∩ rootCone s ⊆ {x : E4 | ⟪x, r - s⟫_ℝ = 0} := by
    intro x hx
    change ⟪x, r - s⟫_ℝ = 0
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (le_antisymm (hx.2 r hr) (hx.1 s hs))
  apply le_antisymm ?_ bot_le
  calc
    volume (rootCone r ∩ rootCone s) ≤
        volume {x : E4 | ⟪x, r - s⟫_ℝ = 0} := measure_mono hsub
    _ = 0 := inner_hyperplane_volume_zero (r - s) (sub_ne_zero.mpr hrs)

/-- The ideal Voronoi polytope, expressed using its root inequalities. -/
private def idealCell : Set E4 :=
  {x | ∀ s ∈ R, ⟪x, s⟫_ℝ ≤ (2 : ℝ)}

private lemma idealCell_isClosed : IsClosed idealCell := by
  simp only [idealCell, Set.setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- On a root cone, its own root inequality implies all the others. -/
private lemma ideal_pyramid_eq (r : E4) (hr : r ∈ R) :
    {x : E4 | x ∈ rootCone r ∧
      ⟪x, (1 / 2 : ℝ) • r⟫_ℝ ≤ (1 : ℝ)} =
      rootCone r ∩ idealCell := by
  ext x
  constructor
  · rintro ⟨hx, hcut⟩
    refine ⟨hx, fun s hs => ?_⟩
    have hmax := hx s hs
    rw [real_inner_smul_right] at hcut
    linarith
  · rintro ⟨hx, hcell⟩
    refine ⟨hx, ?_⟩
    have hcut := hcell r hr
    rw [real_inner_smul_right]
    linarith

private lemma idealCell_eq_iUnion :
    idealCell = ⋃ r ∈ R, rootCone r ∩ idealCell := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, hxr⟩ := rootCone_cover x
    exact Set.mem_iUnion.mpr
      ⟨r, Set.mem_iUnion.mpr ⟨hr, ⟨hxr, hx⟩⟩⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨r, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hr, hx⟩
    exact hx.2

private lemma two_thirds_le_inv_sqrt_two :
    (2 / 3 : ℝ) ≤ 1 / √2 := by
  have hpos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (le_div_iff₀ hpos).2
  nlinarith [sq_nonneg (√(2 : ℝ) - 3 / 2)]

/-- A rational weakening of the covering-cosine estimate on a root cone. -/
private lemma rootCone_inner_lower (r : E4) {x : E4}
    (hx : x ∈ rootCone r) :
    (2 / 3 : ℝ) * ‖x‖ ≤ ⟪x, (1 / 2 : ℝ) • r⟫_ℝ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let u : E4 := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxnorm),
      inv_mul_cancel₀ (ne_of_gt hxnorm)]
  have hxrepr : ‖x‖ • u = x := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hxnorm), one_smul]
  obtain ⟨s, hs, hcover⟩ := lemma_2_2_covering_cosine_proof u hu
  have hscaled :
      (2 / 3 : ℝ) * ‖x‖ ≤ ⟪x, (1 / 2 : ℝ) • s⟫_ℝ := by
    calc
      (2 / 3 : ℝ) * ‖x‖ ≤
          ‖x‖ * ⟪u, (1 / 2 : ℝ) • s⟫_ℝ := by
        nlinarith [mul_le_mul_of_nonneg_left
          (two_thirds_le_inv_sqrt_two.trans hcover) (norm_nonneg x)]
      _ = ⟪x, (1 / 2 : ℝ) • s⟫_ℝ := by
        rw [← real_inner_smul_left, hxrepr]
  have hmax : ⟪x, s⟫_ℝ ≤ ⟪x, r⟫_ℝ := hx s hs
  simp only [real_inner_smul_right] at hscaled ⊢
  linarith

private lemma idealCell_subset_closedBall :
    idealCell ⊆ Metric.closedBall (0 : E4) (3 / 2) := by
  intro x hx
  obtain ⟨r, hr, hxr⟩ := rootCone_cover x
  have hlower := rootCone_inner_lower r hxr
  have hupper := hx r hr
  simp only [real_inner_smul_right] at hlower
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

private lemma idealCell_isCompact : IsCompact idealCell := by
  exact (isCompact_closedBall (0 : E4) (3 / 2)).of_isClosed_subset
    idealCell_isClosed idealCell_subset_closedBall

private lemma root_normal_norm (r : E4) (hr : r ∈ R) :
    ‖(1 / 2 : ℝ) • r‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, hr.2]
  norm_num

/-- Tilting between unit normals has a nonpositive component along the ideal root. -/
private lemma root_normal_tilt_nonpos (r : E4) (hr : r ∈ R)
    (n : E4) (hn : ‖n‖ = 1) :
    ⟪r, n - (1 / 2 : ℝ) • r⟫_ℝ ≤ 0 := by
  have hupper :=
    (abs_le.mp (abs_real_inner_le_norm ((1 / 2 : ℝ) • r) n)).2
  rw [root_normal_norm r hr, hn] at hupper
  simp only [real_inner_smul_left] at hupper
  have hrr : ⟪r, r⟫_ℝ = (4 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hr.2]
    norm_num
  rw [inner_sub_right, real_inner_smul_right, hrr]
  linarith

/-- Nearby normals remain uniformly positive on the cone. -/
private lemma rootCone_near_normal_lower (r n x : E4)
    (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10)
    (hx : x ∈ rootCone r) :
    ‖x‖ / 2 ≤ ⟪x, n⟫_ℝ := by
  have hbase := rootCone_inner_lower r hx
  have hCS := (abs_le.mp
    (abs_real_inner_le_norm x (n - (1 / 2 : ℝ) • r))).1
  have hnorm := mul_le_mul_of_nonneg_left hnr (norm_nonneg x)
  rw [inner_sub_right] at hCS
  linarith [norm_nonneg x]

private lemma pyramid_isClosed (r n : E4) (c : ℝ) :
    IsClosed {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c} := by
  have hinner : Continuous (fun x : E4 => ⟪x, n⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hcut : IsClosed {x : E4 | ⟪x, n⟫_ℝ ≤ c} :=
    (isClosed_Iic : IsClosed (Set.Iic c)).preimage hinner
  exact (rootCone_isClosed r).inter hcut

/-- Truncations by nearby normals are compact, including at nonpositive heights. -/
private lemma pyramid_isCompact (r n : E4)
    (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10) (c : ℝ) :
    IsCompact {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c} := by
  refine (isCompact_closedBall (0 : E4) (2 * c)).of_isClosed_subset
    (pyramid_isClosed r n c) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := rootCone_near_normal_lower r n x hnr hx.1
  linarith [hx.2]

/-- Truncating by a nearby normal gives a set of finite volume. -/
private lemma pyramid_volume_ne_top (r n : E4)
    (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10) (c : ℝ) :
    volume {x | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c} ≠ ⊤ := by
  exact ne_of_lt (pyramid_isCompact r n hnr c).measure_lt_top

/-- Root cones are stable under nonnegative scalar multiplication. -/
private lemma rootCone_smul_mem (r x : E4) (a : ℝ) (ha : 0 ≤ a)
    (hx : x ∈ rootCone r) :
    a • x ∈ rootCone r := by
  intro s hs
  simpa only [real_inner_smul_left] using
    mul_le_mul_of_nonneg_left (hx s hs) ha

/-- A positive-height truncation is a dilation of the height-one truncation. -/
private lemma pyramid_set_eq_smul (r n : E4) (c : ℝ) (hc : 0 < c) :
    {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c} =
      c • {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ (1 : ℝ)} := by
  ext x
  constructor
  · intro hx
    refine ⟨c⁻¹ • x, ⟨?_, ?_⟩, ?_⟩
    · exact rootCone_smul_mem r x c⁻¹ (inv_nonneg.mpr hc.le) hx.1
    · rw [real_inner_smul_left]
      calc
        c⁻¹ * ⟪x, n⟫_ℝ ≤ c⁻¹ * c :=
          mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hc.le)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hc)
    · change c • (c⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨rootCone_smul_mem r y c hc.le hy.1, ?_⟩
    rw [real_inner_smul_left]
    calc
      c * ⟪y, n⟫_ℝ ≤ c * 1 :=
        mul_le_mul_of_nonneg_left hy.2 hc.le
      _ = c := mul_one c

/-! ### The volume of the ideal cell is at least eight -/

/-- The interval exchange of `[-1,0)` and `[0,1)`. -/
private def halfSwap (t : ℝ) : ℝ :=
  if t ∈ Set.Ico (-1 : ℝ) 0 then t + 1 else if t ∈ Set.Ico (0 : ℝ) 1 then t - 1 else t

private lemma halfSwap_measurable : Measurable halfSwap := by
  unfold halfSwap
  exact Measurable.ite measurableSet_Ico (measurable_id.add_const 1)
    (Measurable.ite measurableSet_Ico (measurable_id.sub_const 1) measurable_id)

private lemma halfSwap_preimage (s : Set ℝ) :
    halfSwap ⁻¹' s = ((fun t => t + 1) ⁻¹' (s ∩ Set.Ico 0 1) ∪
      (fun t => t + (-1)) ⁻¹' (s ∩ Set.Ico (-1) 0)) ∪ s \ Set.Ico (-1) 1 := by
  ext t
  simp only [halfSwap, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_Ico,
    Set.mem_diff, not_and, not_lt]
  split_ifs with h1 h2
  · constructor
    · intro h
      exact Or.inl (Or.inl ⟨h, by linarith [h1.1], by linarith [h1.2]⟩)
    · rintro ((h | h) | h)
      · exact h.1
      · linarith [h.2.1, h1.2]
      · linarith [h.2 h1.1, h1.2]
  · constructor
    · intro h
      exact Or.inl (Or.inr ⟨by simpa [sub_eq_add_neg] using h, by linarith [h2.1], by linarith [h2.2]⟩)
    · rintro ((h | h) | h)
      · linarith [h.2.2, h2.1]
      · simpa [sub_eq_add_neg] using h.1
      · linarith [h.2 (by linarith [h2.1]), h2.2]
  · constructor
    · intro h
      refine Or.inr ⟨h, fun ht => ?_⟩
      by_contra! hlt
      rcases lt_or_ge t 0 with h0 | h0
      · exact h1 ⟨ht, h0⟩
      · exact h2 ⟨h0, hlt⟩
    · rintro ((h | h) | h)
      · exact absurd ⟨by linarith [h.2.1], by linarith [h.2.2]⟩ h1
      · exact absurd ⟨by linarith [h.2.1], by linarith [h.2.2]⟩ h2
      · exact h.1

private lemma line_split (s : Set ℝ) :
    s = (s ∩ Set.Ico 0 1 ∪ s ∩ Set.Ico (-1) 0) ∪ s \ Set.Ico (-1) 1 := by
  ext t
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico, Set.mem_diff, not_and, not_lt]
  constructor
  · intro h
    by_cases ht : -1 ≤ t ∧ t < 1
    · rcases lt_or_ge t 0 with h0 | h0
      · exact Or.inl (Or.inr ⟨h, ht.1, h0⟩)
      · exact Or.inl (Or.inl ⟨h, h0, ht.2⟩)
    · exact Or.inr ⟨h, fun h1 => by
        by_contra! h2
        exact ht ⟨h1, h2⟩⟩
  · rintro ((h | h) | h) <;> exact h.1

private lemma halfSwap_volume {s : Set ℝ} (hs : MeasurableSet s) :
    volume (halfSwap ⁻¹' s) = volume s := by
  have m1 : MeasurableSet (s ∩ Set.Ico (0 : ℝ) 1) := hs.inter measurableSet_Ico
  have m2 : MeasurableSet (s ∩ Set.Ico (-1 : ℝ) 0) := hs.inter measurableSet_Ico
  have m3 : MeasurableSet (s \ Set.Ico (-1 : ℝ) 1) := hs.diff measurableSet_Ico
  rw [halfSwap_preimage, measure_union _ m3, measure_union _ ((measurable_add_const _) m2),
    measure_preimage_add_right, measure_preimage_add_right]
  · conv_rhs => rw [line_split s]
    rw [measure_union _ m3, measure_union _ m2]
    · rw [Set.disjoint_left]
      rintro t ⟨_, h⟩ ⟨_, h'⟩
      linarith [h.1, h'.2]
    · rw [Set.disjoint_left]
      rintro t (⟨_, h⟩ | ⟨_, h⟩) ⟨_, h'⟩
      · exact h' ⟨by linarith [h.1], h.2⟩
      · exact h' ⟨h.1, by linarith [h.2]⟩
  · rw [Set.disjoint_left]
    rintro t ⟨_, h⟩ ⟨_, h'⟩
    simp only [Set.mem_Ico] at h h'
    linarith [h.2, h'.1]
  · rw [Set.disjoint_left]
    rintro t (⟨_, h⟩ | ⟨_, h⟩) ⟨_, h'⟩ <;> simp only [Set.mem_Ico] at h
    · exact h' ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact h' ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma halfSwap_preserving : MeasurePreserving halfSwap :=
  ⟨halfSwap_measurable, Measure.ext fun s hs => by
    rw [Measure.map_apply halfSwap_measurable hs, halfSwap_volume hs]⟩

private lemma abs_halfSwap {t : ℝ} (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    |halfSwap t| = 1 - |t| := by
  unfold halfSwap
  rcases lt_or_ge t 0 with h0 | h0
  · rw [if_pos ⟨ht.1, h0⟩, abs_of_neg h0, abs_of_nonneg (by linarith [ht.1])]
    ring
  · rw [if_neg (fun h => absurd h.2 (not_lt.mpr h0)), if_pos ⟨h0, ht.2⟩, abs_of_nonneg h0,
      abs_of_neg (by linarith [ht.2])]
    ring

/-- The ideal cell in coordinates, on the product space. -/
private def cellBox : Set (Fin 4 → ℝ) := {y | (∀ i, |y i| ≤ 1) ∧ ∑ i, |y i| ≤ 2}

private lemma cellBox_measurable : MeasurableSet cellBox := by
  have h1 : IsClosed {y : Fin 4 → ℝ | ∀ i, |y i| ≤ 1} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  have h2 : IsClosed {y : Fin 4 → ℝ | ∑ i, |y i| ≤ 2} :=
    isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const
  exact (h1.inter h2).measurableSet

private lemma cube_subset :
    (Set.univ.pi fun _ : Fin 4 => Set.Ico (-1 : ℝ) 1) ⊆
      cellBox ∪ (fun (y : Fin 4 → ℝ) i => halfSwap (y i)) ⁻¹' cellBox := by
  intro y hy
  have hy' : ∀ i, y i ∈ Set.Ico (-1 : ℝ) 1 := fun i => hy i (Set.mem_univ i)
  have habs : ∀ i, |y i| ≤ 1 := fun i => abs_le.mpr ⟨(hy' i).1, (hy' i).2.le⟩
  by_cases h : ∑ i, |y i| ≤ 2
  · exact Or.inl ⟨habs, h⟩
  · refine Or.inr ⟨fun i => ?_, ?_⟩
    · change |halfSwap (y i)| ≤ 1
      rw [abs_halfSwap (hy' i)]
      linarith [abs_nonneg (y i)]
    · change ∑ i, |halfSwap (y i)| ≤ 2
      simp only [fun i => abs_halfSwap (hy' i)]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith

private lemma cellBox_volume : 8 ≤ volume cellBox := by
  have h := (measure_mono (μ := volume) cube_subset).trans (measure_union_le _ _)
  rw [(volume_preserving_pi fun _ : Fin 4 => halfSwap_preserving).measure_preimage
    cellBox_measurable.nullMeasurableSet, Real.volume_pi_Ico] at h
  have h16 : (∏ _i : Fin 4, ENNReal.ofReal ((1 : ℝ) - -1)) = 2 * 8 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat]
    norm_num
  rw [h16, ← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h

private lemma cellBox_sub : (@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹' cellBox ⊆ idealCell := by
  rintro x ⟨h1, h2⟩ s hs
  rw [eq_1_3_root_shell_proof.1] at hs
  rw [PiLp.inner_apply]
  rcases hs with ⟨k, σ, hσ, rfl⟩ | hs
  · simp only [RCLike.inner_apply, conj_trivial, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have := abs_le.mp (h1 k)
    rcases hσ with rfl | rfl <;> linarith [this.1, this.2]
  · refine (Finset.sum_le_sum fun i _ => ?_).trans h2
    simp only [RCLike.inner_apply, conj_trivial]
    rcases hs i with h | h <;> rw [h]
    · linarith [le_abs_self (x i)]
    · linarith [neg_abs_le (x i)]

private lemma idealCell_volume : 8 ≤ volume idealCell := by
  refine cellBox_volume.trans ?_
  rw [← (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    cellBox_measurable.nullMeasurableSet]
  exact measure_mono cellBox_sub

/-! ### Reflections in roots -/

private lemma neg_mem_R {r : E4} (hr : r ∈ R) : -r ∈ R := by
  refine ⟨?_, by rw [norm_neg]; exact hr.2⟩
  have := sec1_1_H_lattice_covolume_proof.2.1 0 sec1_1_H_lattice_covolume_proof.1 r hr.1
  simpa using this

private lemma root_inner_int {r s : E4} (hr : r ∈ R) (hs : s ∈ R) :
    ∃ k : ℤ, ⟪r, s⟫_ℝ = 2 * k := by
  obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 _
    (sec1_1_H_lattice_covolume_proof.2.1 r hr.1 s hs.1)
  refine ⟨2 - k, ?_⟩
  rw [norm_sub_sq_real, hr.2, hs.2] at hk
  push_cast
  linarith

private lemma zsmul_sub_mem_H {r s : E4} (hr : r ∈ H) (hs : s ∈ H) (k : ℤ) :
    (k : ℝ) • r - s ∈ H := by
  let L : AddSubgroup E4 := AddSubgroup.ofSub H ⟨0, sec1_1_H_lattice_covolume_proof.1⟩
    fun x hx y hy => by
      simpa [sub_eq_add_neg] using sec1_1_H_lattice_covolume_proof.2.1 x hx y hy
  have h : k • r - s ∈ L := L.sub_mem (L.zsmul_mem hr k) hs
  rw [Int.cast_smul_eq_zsmul]
  exact h

/-- The half turn about the line of `t`. -/
private def halfTurn (t : E4) : E4 ≃ₗᵢ[ℝ] E4 := (Submodule.span ℝ {t}).reflection

private lemma halfTurn_apply {t : E4} (ht : ‖t‖ = 2) (x : E4) :
    halfTurn t x = (⟪t, x⟫_ℝ / 2) • t - x := by
  rw [halfTurn, Submodule.reflection_singleton_apply, ht]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [two_smul, ← add_smul]
  congr 2
  ring

private lemma halfTurn_mem {t x : E4} (ht : t ∈ R) (hx : x ∈ R) : halfTurn t x ∈ R := by
  refine ⟨?_, by rw [LinearIsometryEquiv.norm_map]; exact hx.2⟩
  obtain ⟨k, hk⟩ := root_inner_int ht hx
  rw [halfTurn_apply ht.2, hk, mul_div_cancel_left₀ _ (two_ne_zero)]
  exact zsmul_sub_mem_H ht.1 hx.1 k

private lemma halfTurn_halfTurn (t x : E4) : halfTurn t (halfTurn t x) = x :=
  Submodule.reflection_reflection _ x

/-- The pyramid of the ideal cell over the facet of `r`. -/
private def idealPyr (r : E4) : Set E4 := rootCone r ∩ idealCell

private lemma idealPyr_measurable (r : E4) : MeasurableSet (idealPyr r) :=
  (rootCone_measurableSet r).inter idealCell_isClosed.measurableSet

private lemma idealPyr_preimage (g : E4 ≃ₗᵢ[ℝ] E4) (hg : ∀ s ∈ R, g s ∈ R) (r : E4) :
    g ⁻¹' idealPyr (g r) ⊆ idealPyr r := by
  rintro x ⟨h1, h2⟩
  constructor
  · intro s hs
    simpa only [LinearIsometryEquiv.inner_map_map] using h1 (g s) (hg s hs)
  · intro s hs
    simpa only [LinearIsometryEquiv.inner_map_map] using h2 (g s) (hg s hs)

private lemma idealPyr_volume_le (g : E4 ≃ₗᵢ[ℝ] E4) (hg : ∀ s ∈ R, g s ∈ R) (r : E4) :
    volume (idealPyr (g r)) ≤ volume (idealPyr r) := by
  rw [← g.measurePreserving.measure_preimage (idealPyr_measurable _).nullMeasurableSet]
  exact measure_mono (idealPyr_preimage g hg r)

private lemma idealPyr_volume_neg (r : E4) : volume (idealPyr (-r)) ≤ volume (idealPyr r) :=
  idealPyr_volume_le (LinearIsometryEquiv.neg ℝ) (fun _ hs => neg_mem_R hs) r

private lemma idealPyr_volume_le_of_inner {r s : E4} (hr : r ∈ R) (hs : s ∈ R)
    (h : ⟪r, s⟫_ℝ = 2) : volume (idealPyr s) ≤ volume (idealPyr r) := by
  have ht : r - s ∈ R := by
    refine ⟨sec1_1_H_lattice_covolume_proof.2.1 r hr.1 s hs.1, ?_⟩
    have h2 : ‖r - s‖ ^ 2 = 2 ^ 2 := by
      rw [norm_sub_sq_real, hr.2, hs.2, h]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h2
  have hmap : halfTurn (r - s) r = -s := by
    rw [halfTurn_apply ht.2, inner_sub_left, real_inner_self_eq_norm_sq, hr.2,
      real_inner_comm, h]
    norm_num
  have h1 := idealPyr_volume_le (halfTurn (r - s)) (fun _ => halfTurn_mem ht) r
  rw [hmap] at h1
  have h2 := idealPyr_volume_neg (-s)
  rw [neg_neg] at h2
  exact h2.trans h1

private def oneRoot : E4 := WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ))

private def axisRoot (k : Fin 4) : E4 := WithLp.toLp 2 (fun i => if i = k then 2 * (1 : ℝ) else 0)

private lemma oneRoot_mem : oneRoot ∈ R := by
  rw [eq_1_3_root_shell_proof.1]
  exact Or.inr (fun _ => Or.inl rfl)

private lemma axisRoot_mem (k : Fin 4) : axisRoot k ∈ R := by
  rw [eq_1_3_root_shell_proof.1]
  exact Or.inl ⟨k, 1, Or.inl rfl, rfl⟩

private lemma inner_axisRoot (x : E4) (k : Fin 4) : ⟪x, axisRoot k⟫_ℝ = 2 * x k := by
  rw [PiLp.inner_apply]
  simp [axisRoot]

private lemma root_volume_cases {r : E4} (hr : r ∈ R) :
    (∃ k, r = axisRoot k ∨ r = -axisRoot k) ∨ ⟪r, axisRoot 0⟫_ℝ = 2 ∨ ⟪-r, axisRoot 0⟫_ℝ = 2 := by
  have h := hr
  rw [eq_1_3_root_shell_proof.1] at h
  rcases h with ⟨k, σ, rfl | rfl, h⟩ | h
  · exact Or.inl ⟨k, Or.inl h⟩
  · refine Or.inl ⟨k, Or.inr ?_⟩
    rw [h]
    ext i
    by_cases hi : i = k <;> simp [axisRoot, hi]
  · right
    rw [inner_neg_left, inner_axisRoot]
    rcases h 0 with h0 | h0 <;> rw [h0] <;> norm_num

private lemma oneRoot_volume_eq_axis (k : Fin 4) :
    volume (idealPyr oneRoot) = volume (idealPyr (axisRoot k)) := by
  have h : ⟪oneRoot, axisRoot k⟫_ℝ = 2 := by
    rw [inner_axisRoot]
    simp [oneRoot]
  exact le_antisymm
    (idealPyr_volume_le_of_inner (axisRoot_mem k) oneRoot_mem ((real_inner_comm _ _).trans h))
    (idealPyr_volume_le_of_inner oneRoot_mem (axisRoot_mem k) h)

private lemma idealPyr_volume_neg_eq (r : E4) :
    volume (idealPyr (-r)) = volume (idealPyr r) := by
  refine le_antisymm (idealPyr_volume_neg r) ?_
  simpa using idealPyr_volume_neg (-r)

private lemma idealPyr_volume_eq {r : E4} (hr : r ∈ R) :
    volume (idealPyr r) = volume (idealPyr oneRoot) := by
  have key : ∀ s ∈ R, ⟪s, axisRoot 0⟫_ℝ = 2 → volume (idealPyr s) = volume (idealPyr oneRoot) := by
    intro s hs h
    rw [oneRoot_volume_eq_axis 0]
    exact le_antisymm
      (idealPyr_volume_le_of_inner (axisRoot_mem 0) hs ((real_inner_comm _ _).trans h))
      (idealPyr_volume_le_of_inner hs (axisRoot_mem 0) h)
  rcases root_volume_cases hr with ⟨k, rfl | rfl⟩ | h | h
  · exact (oneRoot_volume_eq_axis k).symm
  · rw [idealPyr_volume_neg_eq, oneRoot_volume_eq_axis k]
  · exact key r hr h
  · rw [← idealPyr_volume_neg_eq]
    exact key (-r) (neg_mem_R hr) h

/-- Each of the 24 pyramids of the ideal cell has at least one twenty-fourth of its volume. -/
private lemma idealPyr_volume_lower {r : E4} (hr : r ∈ R) : 8 ≤ 24 * volume (idealPyr r) := by
  have hcard : roots_finite.toFinset.card = 24 := by
    rw [← Set.ncard_eq_toFinset_card R roots_finite]
    exact eq_1_3_root_shell_proof.2
  have hsub : idealCell ⊆ ⋃ s ∈ roots_finite.toFinset, idealPyr s := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := rootCone_cover x
    exact Set.mem_iUnion₂.mpr ⟨s, by simpa using hs, hxs, hx⟩
  calc (8 : ℝ≥0∞) ≤ volume idealCell := idealCell_volume
    _ ≤ volume (⋃ s ∈ roots_finite.toFinset, idealPyr s) := measure_mono hsub
    _ ≤ ∑ s ∈ roots_finite.toFinset, volume (idealPyr s) := measure_biUnion_finset_le _ _
    _ = ∑ _s ∈ roots_finite.toFinset, volume (idealPyr r) :=
        Finset.sum_congr rfl fun s hs => by
          rw [idealPyr_volume_eq (by simpa using hs), idealPyr_volume_eq hr]
    _ = 24 * volume (idealPyr r) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        norm_num

/-! ### Comparison of the normals

The integral over the cone of `(1 - ⟪x, n⟫)₊` is a fixed multiple of the volume of the truncation at
height one, and the half turn about `r` with convexity compares it with that of `r / 2`. -/

/-- The profile of the layers. -/
private def layer (t : ℝ) : ℝ≥0∞ := if t < 1 then ENNReal.ofReal ((1 - t) ^ 4) else 0

private lemma layer_ne_zero : ∫⁻ t in Set.Ioi (0 : ℝ), layer t ≠ 0 := by
  have h1 : ENNReal.ofReal (1 / 16) * volume (Set.Ioc (0 : ℝ) (1 / 2)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), layer t := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_).trans
      (lintegral_mono_set Set.Ioc_subset_Ioi_self)
    rw [layer, if_pos (by linarith [ht.2])]
    apply ENNReal.ofReal_le_ofReal
    calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
      _ ≤ (1 - t) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [ht.2]) 4
  refine (lt_of_lt_of_le ?_ h1).ne'
  rw [Real.volume_Ioc]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

private lemma layer_ne_top : ∫⁻ t in Set.Ioi (0 : ℝ), layer t ≠ ⊤ := by
  have h1 : ∫⁻ t in Set.Ioi (0 : ℝ), layer t ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator 1 t := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [layer]
    split_ifs with h
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) 1 from ⟨ht, h⟩), Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_one₀ (by linarith) (by linarith [Set.mem_Ioi.mp ht]))
    · exact bot_le
  refine ne_top_of_le_ne_top ?_ (h1.trans (setLIntegral_le_lintegral _ _))
  rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

/-- The truncation of the cone of `r` by the normal `n` at the height `c`. -/
private def trunc (r n : E4) (c : ℝ) : Set E4 := {x | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c}

private lemma trunc_volume {r n : E4} (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10) (t : ℝ) :
    volume (trunc r n (1 - t)) = layer t * volume (trunc r n 1) := by
  rw [layer]
  split_ifs with h
  · have hc : 0 < 1 - t := by linarith
    have hdim : Module.finrank ℝ E4 = 4 := by simp [E4]
    rw [trunc, pyramid_set_eq_smul r n _ hc, Measure.addHaar_smul_of_nonneg volume hc.le, hdim]
    rfl
  · rw [zero_mul]
    refine measure_mono_null (t := {0}) (fun x hx => ?_) (measure_singleton 0)
    have h1 := rootCone_near_normal_lower r n x hnr hx.1
    have h2 : ⟪x, n⟫_ℝ ≤ 1 - t := hx.2
    exact norm_le_zero_iff.mp (by linarith)

private lemma continuous_inner_left (n : E4) : Continuous fun x : E4 => ⟪x, n⟫_ℝ :=
  continuous_id.inner continuous_const

private lemma cone_integral {r n : E4} (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10) :
    ∫⁻ x in rootCone r, ENNReal.ofReal (1 - ⟪x, n⟫_ℝ) =
      (∫⁻ t in Set.Ioi (0 : ℝ), layer t) * volume (trunc r n 1) := by
  have hfin : volume (trunc r n 1) ≠ ⊤ := pyramid_volume_ne_top r n hnr 1
  have hcont : Continuous fun x : E4 => max (1 - ⟪x, n⟫_ℝ) 0 :=
    (continuous_const.sub (continuous_inner_left n)).max continuous_const
  have h1 : ∫⁻ x in rootCone r, ENNReal.ofReal (1 - ⟪x, n⟫_ℝ) =
      ∫⁻ x in rootCone r, ENNReal.ofReal (max (1 - ⟪x, n⟫_ℝ) 0) := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by exact bot_le)]
  rw [h1, lintegral_eq_lintegral_meas_le (volume.restrict (rootCone r))
    (f := fun x : E4 => max (1 - ⟪x, n⟫_ℝ) 0) (ae_of_all _ fun x => le_max_right _ _)
    hcont.measurable.aemeasurable, ← lintegral_mul_const' _ _ hfin]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change (volume.restrict (rootCone r)) {a | t ≤ max (1 - ⟪a, n⟫_ℝ) 0} =
    layer t * volume (trunc r n 1)
  rw [← trunc_volume hnr t, Measure.restrict_apply
    (isClosed_le continuous_const hcont).measurableSet]
  congr 1
  ext x
  have ht0 : ¬ t ≤ 0 := not_le.mpr ht
  simp only [trunc, Set.mem_inter_iff, Set.mem_setOf_eq, le_max_iff, ht0, or_false]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, h⟩
    exact ⟨by linarith, hx⟩

private lemma halfTurn_self {r : E4} (hr : r ∈ R) : halfTurn r r = r := by
  rw [halfTurn_apply hr.2, real_inner_self_eq_norm_sq, hr.2]
  rw [show ((2 : ℝ) ^ 2 / 2) = 2 by norm_num, two_smul, add_sub_cancel_right]

private lemma halfTurn_cone {r : E4} (hr : r ∈ R) :
    halfTurn r ⁻¹' rootCone r = rootCone r := by
  have h : ∀ x ∈ rootCone r, halfTurn r x ∈ rootCone r := by
    intro x hx s hs
    have h1 := hx _ (halfTurn_mem hr hs)
    rw [← (halfTurn r).inner_map_map x, halfTurn_halfTurn] at h1
    rwa [← (halfTurn r).inner_map_map x r, halfTurn_self hr] at h1
  ext x
  refine ⟨fun hx => ?_, h x⟩
  have := h _ hx
  rwa [halfTurn_halfTurn] at this

private lemma halfTurn_integral {r : E4} (hr : r ∈ R) (n : E4) :
    ∫⁻ x in rootCone r, ENNReal.ofReal (1 - ⟪halfTurn r x, n⟫_ℝ) =
      ∫⁻ x in rootCone r, ENNReal.ofReal (1 - ⟪x, n⟫_ℝ) := by
  have h := (halfTurn r).measurePreserving.setLIntegral_comp_preimage
    (rootCone_measurableSet r) (f := fun x => ENNReal.ofReal (1 - ⟪x, n⟫_ℝ))
    (ENNReal.measurable_ofReal.comp
      (continuous_const.sub (continuous_inner_left n)).measurable)
  rwa [halfTurn_cone hr] at h

/-- Convexity: the mean over the half turn is at least the value for the ideal normal. -/
private lemma pointwise_mean {r n x : E4} (hr : r ∈ R) (hn : ‖n‖ = 1) (hx : x ∈ rootCone r) :
    2 * ENNReal.ofReal (1 - ⟪x, (1 / 2 : ℝ) • r⟫_ℝ) ≤
      ENNReal.ofReal (1 - ⟪x, n⟫_ℝ) + ENNReal.ofReal (1 - ⟪halfTurn r x, n⟫_ℝ) := by
  have h0 := rootCone_inner_lower r hx
  have h1 := root_normal_tilt_nonpos r hr n hn
  have hrr : ⟪r, r⟫_ℝ = (4 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hr.2]
    norm_num
  rw [inner_sub_right, real_inner_smul_right, hrr] at h1
  rw [real_inner_smul_right] at h0 ⊢
  have hxr : 0 ≤ ⟪x, r⟫_ℝ := by linarith [norm_nonneg x]
  have h2 : ⟪halfTurn r x, n⟫_ℝ = ⟪x, r⟫_ℝ / 2 * ⟪r, n⟫_ℝ - ⟪x, n⟫_ℝ := by
    rw [halfTurn_apply hr.2, inner_sub_left, real_inner_smul_left, real_inner_comm]
  have h3 : ⟪x, r⟫_ℝ * ⟪r, n⟫_ℝ ≤ ⟪x, r⟫_ℝ * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hxr
  refine le_trans ?_ ENNReal.ofReal_add_le
  have h4 : 2 * ENNReal.ofReal (1 - 1 / 2 * ⟪x, r⟫_ℝ) =
      ENNReal.ofReal (2 * (1 - 1 / 2 * ⟪x, r⟫_ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [h4]
  apply ENNReal.ofReal_le_ofReal
  rw [h2]
  linarith

private lemma trunc_volume_le {r n : E4} (hr : r ∈ R) (hn : ‖n‖ = 1)
    (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10) :
    volume (trunc r ((1 / 2 : ℝ) • r) 1) ≤ volume (trunc r n 1) := by
  have hmeas (v : E4) : Measurable fun x : E4 => ENNReal.ofReal (1 - ⟪x, v⟫_ℝ) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.sub (continuous_inner_left v)).measurable
  have h : 2 * ∫⁻ x in rootCone r, ENNReal.ofReal (1 - ⟪x, (1 / 2 : ℝ) • r⟫_ℝ) ≤
      2 * ∫⁻ x in rootCone r, ENNReal.ofReal (1 - ⟪x, n⟫_ℝ) := by
    rw [← lintegral_const_mul _ (hmeas _)]
    refine (setLIntegral_mono' (rootCone_measurableSet r)
      fun x hx => pointwise_mean hr hn hx).trans ?_
    rw [lintegral_add_left (hmeas n), halfTurn_integral hr, two_mul]
  rw [ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num),
    cone_integral (by simp), cone_integral hnr,
    ENNReal.mul_le_mul_iff_right layer_ne_zero layer_ne_top] at h
  exact h

/-- The geometric estimate, normalized to height one. -/
private lemma pyramid_volume_unit_lower (r : E4) (hr : r ∈ R)
    (n : E4) (hn : ‖n‖ = 1)
    (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10) :
    (1 / 3 : ℝ) ≤
      (volume {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ (1 : ℝ)}).toReal := by
  have h1 : volume (idealPyr r) ≤ volume (trunc r n 1) := by
    rw [idealPyr, ← ideal_pyramid_eq r hr]
    exact trunc_volume_le hr hn hnr
  have h2 : (8 : ℝ≥0∞) ≤ 24 * volume (trunc r n 1) :=
    (idealPyr_volume_lower hr).trans (mul_le_mul_right h1 24)
  have h3 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (pyramid_volume_ne_top r n hnr 1)) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at h3
  linarith

private lemma pyramid_volume_lower (r : E4) (hr : r ∈ R)
    (n : E4) (hn : ‖n‖ = 1)
    (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10)
    (c : ℝ) (hc : 0 ≤ c) :
    c ^ 4 / 3 ≤
      (volume {x | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c}).toReal := by
  by_cases hcz : c = 0
  · subst c
    simp only [zero_pow (by decide : (4 : ℕ) ≠ 0), zero_div]
    exact ENNReal.toReal_nonneg
  have hcpos : 0 < c := by
    by_contra h
    exact hcz (le_antisymm (le_of_not_gt h) hc)
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [E4]
  have hscale :
      volume {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c} =
        ENNReal.ofReal (c ^ 4) *
          volume {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ (1 : ℝ)} := by
    rw [pyramid_set_eq_smul r n c hcpos,
      Measure.addHaar_smul_of_nonneg volume hc, hdim]
  rw [hscale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc 4)]
  calc
    c ^ 4 / 3 = c ^ 4 * (1 / 3) := by ring
    _ ≤ c ^ 4 *
        (volume {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ (1 : ℝ)}).toReal :=
      mul_le_mul_of_nonneg_left
        (pyramid_volume_unit_lower r hr n hn hnr) (pow_nonneg hc 4)

/-- Among all unit normals the pyramid over a facet of the 24-cell has the least volume for the ideal normal. -/
theorem pyramid_volume (r : E4) (hr : r ∈ R) (n : E4) (hn : ‖n‖ = 1) (hnr : ‖n - (1 / 2 : ℝ) • r‖ ≤ 1 / 10)
    (c : ℝ) (hc : 0 ≤ c) :
    volume {x | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c} ≠ ⊤ ∧
      c ^ 4 / 3 ≤ (volume {x | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c}).toReal := by
  exact ⟨pyramid_volume_ne_top r n hnr c,
    pyramid_volume_lower r hr n hn hnr c hc⟩

end D4Crystallization
