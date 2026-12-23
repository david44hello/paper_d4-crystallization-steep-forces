-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.LiCells.SectorAccount
public import D4Crystallization.LiCells.CellSigns
public import D4Crystallization.LiCells.CellPartition
public import Mathlib.Tactic.Linarith

/-!
# Localized sector scores
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- (3.1) The localized score of the sector with label `S` at the site `p`: volume of the part that is nearest to `p`,
minus `12` times the angle fraction at `p`, plus a sixth of the weighted angle fractions at the midpoints of the edges. -/
def siteScore (Y S : Finset E4) (p : E4) : ℝ :=
  volume.real (_root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p) - 12 * _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S) p +
    1 / 6 * ∑ q ∈ S.erase p, cubicWeight ‖q - p‖ * _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S) ((1 / 2 : ℝ) • (p + q))

private lemma voronoiCell_isClosed (Y : Set E4) (p : E4) :
    IsClosed (voronoiCell Y p) := by
  have h :
      voronoiCell Y p =
        ⋂ q ∈ Y, {x : E4 | ‖x - p‖ ≤ ‖x - q‖} := by
    ext x
    simp only [voronoiCell, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun q => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.sub continuous_const).norm
      (continuous_id.sub continuous_const).norm

private lemma sector_measurable_aux (Y S : Finset E4) :
    MeasurableSet (_root_.D4.Cell.sector Y S) := by
  change MeasurableSet
    (_root_.D4.Cell.mixed S (_root_.D4.Cell.visible Y S))
  apply _root_.D4.Cell.mixed_measurable S
  have h :
      _root_.D4.Cell.visible Y S =
        _root_.D4.Cell.normal S ∩
          ⋂ q ∈ Y, {x : E4 | √2 ≤ dist x q} := by
    ext x
    simp only [_root_.D4.Cell.visible, Set.mem_setOf_eq,
      Set.mem_inter_iff, Set.mem_iInter]
  rw [h]
  exact (_root_.D4.Cell.normal_closed S).inter
    (isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))

/-- The Voronoi pieces indexed by the label cover the entire sector. -/
private lemma sector_voronoi_cover
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (S : Finset E4) (hS : _root_.D4.Cell.legal Y S) :
    (⋃ p ∈ S, _root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p) =
      _root_.D4.Cell.sector Y S := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨p, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
    exact hx.1
  · intro hx
    obtain ⟨q, hq, _⟩ := _root_.D4.Cell.sector_sublevel hY hS hx
    obtain ⟨p, hp, hm⟩ :=
      Finset.exists_min_image Y (fun q : E4 => dist x q) ⟨q, hq⟩
    have hpS : p ∈ S :=
      _root_.D4.Cell.sector_nearest hY hS hx hp hm
    refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpS, ?_⟩⟩
    refine ⟨hx, ?_⟩
    intro q hq
    simpa only [dist_eq_norm] using hm q hq

/-- At a fixed site, the incident sectors cover precisely its local Voronoi region. -/
private lemma site_voronoi_sector_cover
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (p : E4) (hp : p ∈ Y) :
    (⋃ S ∈ (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S),
      _root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p) =
      voronoiCell (Y : Set E4) p ∩ Metric.ball p (√2) := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨S, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hS, hx⟩
    have hlegal : _root_.D4.Cell.legal Y S :=
      _root_.D4.Cell.mem_labels.mp (Finset.mem_filter.mp hS).1
    obtain ⟨q, hq, hxq⟩ :=
      _root_.D4.Cell.sector_sublevel hY hlegal hx.1
    refine ⟨hx.2, ?_⟩
    change dist x p < √2
    have hnear : dist x p ≤ dist x q := by
      simpa only [dist_eq_norm] using hx.2 q hq
    exact lt_of_le_of_lt hnear hxq
  · intro hx
    obtain ⟨S, hS, hxS⟩ :=
      _root_.D4.Cell.sector_cover hY ⟨p, hp, hx.2⟩
    have hpS : p ∈ S := by
      apply _root_.D4.Cell.sector_nearest hY hS hxS hp
      intro q hq
      simpa only [dist_eq_norm] using hx.1 q hq
    refine Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨?_, hxS, hx.1⟩⟩
    exact Finset.mem_filter.mpr ⟨_root_.D4.Cell.mem_labels.mpr hS, hpS⟩

private lemma sector_site_angle_sum
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (p : E4) (hp : p ∈ Y) :
    (∑ S ∈ (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S),
      _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S) p) = 1 := by
  simpa only [Finset.sum_filter, _root_.D4.Cell.charge] using
    (_root_.D4.Cell.charge_sum hY hp)

/-- Recover finite volume additivity from the aperture identity on an enclosing ball. -/
private lemma sector_site_volume_sum
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (p : E4) (hp : p ∈ Y) :
    (∑ S ∈ (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S),
      volume.real
        (_root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p)) =
      localVolume (Y : Set E4) p := by
  let L := (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S)
  let K : Finset E4 → Set E4 :=
    fun S => _root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p
  have hcover :
      (⋃ S ∈ L, K S) =
        voronoiCell (Y : Set E4) p ∩ Metric.ball p (√2) :=
    site_voronoi_sector_cover Y hY p hp
  have hd : (L : Set (Finset E4)).PairwiseDisjoint K := by
    intro S hS T hT hST
    exact ((_root_.D4.Cell.sectors_pairwise hY)
      (Finset.mem_filter.mp hS).1
      (Finset.mem_filter.mp hT).1 hST).mono
        Set.inter_subset_left Set.inter_subset_left
  have hm : ∀ S ∈ L, MeasurableSet (K S) := by
    intro S hS
    exact (sector_measurable_aux Y S).inter
      (voronoiCell_isClosed (Y : Set E4) p).measurableSet
  have hsub : ∀ S ∈ L, K S ⊆ Metric.closedBall p (√2) := by
    intro S hS x hx
    have hx' :
        x ∈ voronoiCell (Y : Set E4) p ∩ Metric.ball p (√2) := by
      rw [← hcover]
      exact Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hS, hx⟩⟩
    change dist x p ≤ √2
    exact (show dist x p < √2 from hx'.2).le
  have hsum :
      (∑ S ∈ L, _root_.D4.Cell.aperture (K S) p (√2)) =
        (∑ S ∈ L, volume.real (K S)) /
          volume.real (Metric.closedBall p (√2)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S hS
    rw [_root_.D4.Cell.aperture,
      Set.inter_eq_left.mpr (hsub S hS)]
  have hap := _root_.D4.Cell.aperture_sum hd hm p (√2)
  rw [hsum, hcover, _root_.D4.Cell.aperture] at hap
  have hinter :
      (voronoiCell (Y : Set E4) p ∩ Metric.ball p (√2)) ∩
          Metric.closedBall p (√2) =
        voronoiCell (Y : Set E4) p ∩ Metric.ball p (√2) := by
    apply Set.inter_eq_left.mpr
    intro x hx
    change dist x p ≤ √2
    exact (show dist x p < √2 from hx.2).le
  rw [hinter] at hap
  have hpos : 0 < volume.real (Metric.closedBall p (√2)) :=
    _root_.D4.Cell.ball_volume_pos p (Real.sqrt_pos.2 (by norm_num))
  change (∑ S ∈ L, volume.real (K S)) =
    volume.real (voronoiCell (Y : Set E4) p ∩ Metric.ball p (√2))
  exact (div_left_inj' hpos.ne').mp hap

private lemma sector_midpoint_base
    {S : Finset E4} {p q : E4} (hp : p ∈ S) (hq : q ∈ S) :
    _root_.D4.Cell.Base S ((1 / 2 : ℝ) • (p + q)) := by
  refine ⟨fun s =>
    (if s = p then (1 / 2 : ℝ) else 0) +
      (if s = q then (1 / 2 : ℝ) else 0), ?_, ?_, ?_⟩
  · intro s hs
    exact add_nonneg
      (by split <;> norm_num)
      (by split <;> norm_num)
  · norm_num [Finset.sum_add_distrib, hp, hq]
  · simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
    simp [hp, hq, smul_add]

/-- Only labels containing both endpoints occur in the midpoint sum. -/
private lemma sector_site_midpoint_sum_le
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (p q : E4) :
    (∑ S ∈ ((_root_.D4.Cell.labels Y).filter (fun S => p ∈ S)).filter
        (fun S => q ∈ S),
      _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
        ((1 / 2 : ℝ) • (p + q))) ≤ 1 := by
  apply _root_.D4.Cell.angle_sum_le
  · intro S hS T hT hST
    exact (_root_.D4.Cell.sectors_pairwise hY)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1 hST
  · intro S hS
    exact sector_measurable_aux Y S
  · intro S hS
    have hpS : p ∈ S :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    have hqS : q ∈ S := (Finset.mem_filter.mp hS).2
    exact (sector_midpoint_base hpS hqS).contracts
      (_root_.D4.Cell.visible Y S)

private lemma cubicWeight_nonneg_aux (d : ℝ) :
    0 ≤ cubicWeight d := by
  have hs : (Real.sqrt 8) ^ 2 = (8 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt (8 : ℝ) := Real.sqrt_nonneg _
  have hden : 0 ≤ Real.sqrt 8 - 2 := by
    nlinarith
  unfold cubicWeight
  exact pow_nonneg (div_nonneg (le_max_left _ _) hden) _

private lemma sector_site_edges_le
    (Y : Finset E4) (hY : IsPacking (Y : Set E4)) (p : E4) :
    (∑ S ∈ (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S),
      ∑ q ∈ S.erase p,
        cubicWeight ‖q - p‖ *
          _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
            ((1 / 2 : ℝ) • (p + q))) ≤
      ∑ q ∈ Y.erase p, cubicWeight ‖q - p‖ := by
  let L := (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S)
  let f : E4 → Finset E4 → ℝ := fun q S =>
    cubicWeight ‖q - p‖ *
      _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
        ((1 / 2 : ℝ) • (p + q))
  have hext (S : Finset E4) (hS : S ∈ L) :
      (∑ q ∈ S.erase p, f q S) =
        ∑ q ∈ Y.erase p, if q ∈ S then f q S else 0 := by
    have hsub : S ⊆ Y :=
      (_root_.D4.Cell.mem_labels.mp (Finset.mem_filter.mp hS).1).1
    calc
      (∑ q ∈ S.erase p, f q S) =
          ∑ q ∈ S.erase p, if q ∈ S then f q S else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [if_pos (Finset.mem_erase.mp hq).2]
      _ = ∑ q ∈ Y.erase p, if q ∈ S then f q S else 0 := by
        apply Finset.sum_subset
        · intro q hq
          exact Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hq).1, hsub (Finset.mem_erase.mp hq).2⟩
        · intro q hq hqS
          have hnot : q ∉ S := by
            intro h
            exact hqS (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hq).1, h⟩)
          simp only [if_neg hnot]
  change (∑ S ∈ L, ∑ q ∈ S.erase p, f q S) ≤
    ∑ q ∈ Y.erase p, cubicWeight ‖q - p‖
  calc
    (∑ S ∈ L, ∑ q ∈ S.erase p, f q S) =
        ∑ S ∈ L, ∑ q ∈ Y.erase p, if q ∈ S then f q S else 0 :=
      Finset.sum_congr rfl hext
    _ = ∑ q ∈ Y.erase p, ∑ S ∈ L, if q ∈ S then f q S else 0 :=
      Finset.sum_comm
    _ ≤ ∑ q ∈ Y.erase p, cubicWeight ‖q - p‖ := by
      apply Finset.sum_le_sum
      intro q hq
      have heq :
          (∑ S ∈ L, if q ∈ S then f q S else 0) =
            cubicWeight ‖q - p‖ *
              (∑ S ∈ L.filter (fun S => q ∈ S),
                _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
                  ((1 / 2 : ℝ) • (p + q))) := by
        simp only [f, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      rw [heq]
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left
          (sector_site_midpoint_sum_le Y hY p q)
          (cubicWeight_nonneg_aux ‖q - p‖))

private lemma siteScore_sum_formula
    (Y : Finset E4) (L : Finset (Finset E4)) (p : E4) :
    (∑ S ∈ L, siteScore Y S p) =
      (∑ S ∈ L,
        volume.real
          (_root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p)) -
      12 * (∑ S ∈ L,
        _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S) p) +
      1 / 6 * (∑ S ∈ L, ∑ q ∈ S.erase p,
        cubicWeight ‖q - p‖ *
          _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
            ((1 / 2 : ℝ) • (p + q))) := by
  simp only [siteScore, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]

/-- The geometric part of the fixed-site estimate:
volume additivity and the weighted midpoint-angle bound. -/
private lemma sector_site_volume_edges_le
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (p : E4) (hp : p ∈ Y) :
    (∑ S ∈ (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S),
      volume.real
        (_root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p)) +
      1 / 6 *
        (∑ S ∈ (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S),
          ∑ q ∈ S.erase p,
            cubicWeight ‖q - p‖ *
              _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
                ((1 / 2 : ℝ) • (p + q))) ≤
      localVolume (Y : Set E4) p +
        1 / 6 * ∑ q ∈ Y.erase p, cubicWeight ‖q - p‖ := by
  rw [sector_site_volume_sum Y hY p hp]
  have he := sector_site_edges_le Y hY p
  linarith only [he]

/-- Voronoi ties between distinct sites have zero volume. Together with
`sector_voronoi_cover`, this gives additivity over the label. -/
private lemma sector_voronoi_volume_sum
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (S : Finset E4) (hS : _root_.D4.Cell.legal Y S) :
    (∑ p ∈ S,
      volume.real
        (_root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p)) =
      volume.real (_root_.D4.Cell.sector Y S) := by
  let K : E4 → Set E4 := fun p => _root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p
  have hdis : Set.Pairwise (S : Set E4) (Function.onFun (AEDisjoint (volume : Measure E4)) K) := by
    intro p hp q hq hpq
    have h0 : volume (AffineSubspace.perpBisector p q : Set E4) = 0 :=
      Measure.addHaar_affineSubspace _ _ (by simpa using hpq)
    refine measure_mono_null ?_ h0
    rintro x ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq, dist_eq_norm, dist_eq_norm]
    exact le_antisymm (hx q (hS.1 hq)) (hy p (hS.1 hp))
  have hmeas : ∀ p ∈ S, NullMeasurableSet (K p) volume := fun p _ =>
    ((sector_measurable_aux Y S).inter
      (voronoiCell_isClosed (Y : Set E4) p).measurableSet).nullMeasurableSet
  have hsub : _root_.D4.Cell.sector Y S ⊆ ⋃ p ∈ Y, Metric.ball p (√2) := by
    intro x hx
    obtain ⟨p, hp, hd⟩ := _root_.D4.Cell.sector_sublevel hY hS hx
    exact Set.mem_iUnion₂.mpr ⟨p, hp, hd⟩
  have hlt : volume (⋃ p ∈ Y, Metric.ball p (√2)) < ⊤ :=
    (measure_biUnion_finset_le Y _).trans_lt
      (ENNReal.sum_lt_top.mpr fun p _ => measure_ball_lt_top)
  have hfin : ∀ p ∈ S, volume (K p) ≠ ⊤ := fun p _ =>
    ((measure_mono (Set.inter_subset_left.trans hsub)).trans_lt hlt).ne
  have h := measureReal_biUnion_finset₀ hdis hmeas hfin
  rw [← h]
  exact congrArg volume.real (sector_voronoi_cover Y hY S hS)

/-- The star identity remains valid with an arbitrary multiplier on each edge. -/
private lemma physical_weighted_stars_aux
    (S : Finset E4) (p : E4) (hp : p ∈ S)
    (A : Finset E4 → ℝ) :
    (∑ q ∈ S.erase p,
      _root_.D4.Physical.weight (dist q p) * A {p,q}) =
      ∑ e ∈ _root_.D4.Physical.edges S,
        (_root_.D4.Physical.endpoint p e : ℝ) *
          (_root_.D4.Physical.edgeWeight e * A e) := by
  have hcut :
      (∑ q ∈ S.erase p,
        _root_.D4.Physical.weight (dist q p) * A {p,q}) =
        ∑ q ∈ _root_.D4.Physical.support S p,
          _root_.D4.Physical.weight (dist q p) * A {p,q} := by
    symm
    apply Finset.sum_subset
    · intro q hq
      exact (Finset.mem_filter.mp hq).1
    · intro q hq hnot
      have hd : _root_.D4.R ≤ dist q p := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hq, lt_of_not_ge h⟩)
      rw [_root_.D4.Physical.weight_zero hd, zero_mul]
  rw [hcut]
  simp only [_root_.D4.Physical.endpoint, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [_root_.D4.Physical.edges_at hp, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro q hq
    have hne : p ≠ q :=
      (_root_.D4.Physical.mem_support.mp hq).1.1.symm
    rw [_root_.D4.Physical.edgeWeight_pair hne, dist_comm p q]
  · intro q hq r hr hqr
    change ({p,q} : Finset E4) = {p,r} at hqr
    have hmem : q ∈ ({p,r} : Finset E4) := by
      rw [← hqr]
      simp
    exact Finset.mem_singleton.mp
      ((Finset.mem_insert.mp hmem).resolve_left
        (_root_.D4.Physical.mem_support.mp hq).1.1)

/-- Every unordered edge occurs at exactly its two endpoints. -/
private lemma physical_weighted_pair_sum_aux
    (S : Finset E4) (A : Finset E4 → ℝ) :
    (∑ p ∈ S, ∑ q ∈ S.erase p,
      _root_.D4.Physical.weight (dist q p) * A {p,q}) =
      2 * ∑ e ∈ _root_.D4.Physical.edges S,
        _root_.D4.Physical.edgeWeight e * A e := by
  calc
    _ = ∑ p ∈ S, ∑ e ∈ _root_.D4.Physical.edges S,
        (_root_.D4.Physical.endpoint p e : ℝ) *
          (_root_.D4.Physical.edgeWeight e * A e) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact physical_weighted_stars_aux S p hp A
    _ = ∑ e ∈ _root_.D4.Physical.edges S, ∑ p ∈ S,
        (_root_.D4.Physical.endpoint p e : ℝ) *
          (_root_.D4.Physical.edgeWeight e * A e) :=
      Finset.sum_comm
    _ = ∑ e ∈ _root_.D4.Physical.edges S,
        2 * (_root_.D4.Physical.edgeWeight e * A e) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_mul, _root_.D4.Physical.multiplicity S e he]
    _ = _ := by
      rw [Finset.mul_sum]

private lemma sector_ordered_edge_sum
    (Y S : Finset E4) :
    (∑ p ∈ S, ∑ q ∈ S.erase p,
      cubicWeight ‖q - p‖ *
        _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
          ((1 / 2 : ℝ) • (p + q))) =
      2 * ∑ e ∈ _root_.D4.Physical.edges S,
        _root_.D4.Physical.edgeWeight e *
          _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
            (_root_.D4.Cell.mid e) := by
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S.erase p,
        _root_.D4.Physical.weight (dist q p) *
          _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
            (_root_.D4.Cell.mid {p,q}) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      have hne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      have hmid :
          _root_.D4.Cell.mid ({p,q} : Finset E4) =
            (1 / 2 : ℝ) • (p + q) := by
        simp [_root_.D4.Cell.mid, hne]
      simp only [hmid, dist_eq_norm, cubicWeight,
        _root_.D4.Physical.weight, _root_.D4.R]
    _ = _ :=
      physical_weighted_pair_sum_aux S
        (fun e => _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
          (_root_.D4.Cell.mid e))

/-- Transfer the volume, vertex terms, and edge terms with the same share. -/
private lemma sector_fullScore_factor_aux
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (S : Finset E4) (hS : _root_.D4.Cell.legal Y S) :
    _root_.D4.Cell.share S (_root_.D4.Cell.visible Y S) *
        _root_.D4.Cell.fullScore S =
      volume.real (_root_.D4.Cell.sector Y S) -
        12 * (∑ p ∈ S,
          _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S) p) +
        (1 / 3) * (∑ e ∈ _root_.D4.Physical.edges S,
          _root_.D4.Physical.edgeWeight e *
            _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
              (_root_.D4.Cell.mid e)) := by
  have hv :
      (∑ p ∈ S,
        _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S) p) =
        _root_.D4.Cell.share S (_root_.D4.Cell.visible Y S) *
          ∑ p ∈ S, _root_.D4.Cell.angle S p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact _root_.D4.Cell.sector_angle hS hY
      (_root_.D4.Cell.base_site hp)
  have he :
      (∑ e ∈ _root_.D4.Physical.edges S,
        _root_.D4.Physical.edgeWeight e *
          _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
            (_root_.D4.Cell.mid e)) =
        _root_.D4.Cell.share S (_root_.D4.Cell.visible Y S) *
          ∑ e ∈ _root_.D4.Physical.edges S,
            _root_.D4.Physical.edgeWeight e *
              _root_.D4.Cell.angle S (_root_.D4.Cell.mid e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [_root_.D4.Cell.sector_angle hS hY
      (_root_.D4.Cell.base_mid he)]
    ring
  rw [_root_.D4.Cell.sector_volume hS hY, hv, he,
    _root_.D4.Cell.fullScore]
  ring

/-- The fixed-sector identity follows from volume additivity and
the conversion of ordered endpoint sums into unordered edge credits. -/
private lemma sector_siteScore_sum_eq
    (Y : Finset E4) (hY : IsPacking (Y : Set E4))
    (S : Finset E4) (hS : _root_.D4.Cell.legal Y S) :
    (∑ p ∈ S, siteScore Y S p) =
      _root_.D4.Cell.share S (_root_.D4.Cell.visible Y S) *
        _root_.D4.Cell.fullScore S := by
  have hsum :
      (∑ p ∈ S, siteScore Y S p) =
        (∑ p ∈ S,
          volume.real
            (_root_.D4.Cell.sector Y S ∩ voronoiCell (Y : Set E4) p)) -
        12 * (∑ p ∈ S,
          _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S) p) +
        1 / 6 * (∑ p ∈ S, ∑ q ∈ S.erase p,
          cubicWeight ‖q - p‖ *
            _root_.D4.Cell.angleAt (_root_.D4.Cell.sector Y S)
              ((1 / 2 : ℝ) • (p + q))) := by
    simp only [siteScore, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum, sector_voronoi_volume_sum Y hY S hS,
    sector_ordered_edge_sum Y S, sector_fullScore_factor_aux Y hY S hS]
  ring

/-- (3.2) The site scores of a sector have a nonnegative sum. -/
theorem siteScore_sum_nonneg (Y : Finset E4) (hY : IsPacking (Y : Set E4)) (S : Finset E4) (hS : _root_.D4.Cell.legal Y S) :
    0 ≤ ∑ p ∈ S, siteScore Y S p := by
  rw [sector_siteScore_sum_eq Y hY S hS]
  have hpack : (S : Set E4).Pairwise fun p q => 2 ≤ dist p q := by
    intro p hp q hq hpq
    exact hY (hS.1 hp) (hS.1 hq) hpq
  have hlegal : _root_.D4.Cell.legal S S :=
    ⟨fun _ h => h, hS.2⟩
  exact mul_nonneg (_root_.D4.Cell.share_nonneg _ _)
    (_root_.D4.Cell.cell_signs S hpack hlegal)

/-- (3.3) The scores at one site add up to at most the excess volume minus a sixth of the deficit. -/
theorem siteScore_site_sum (Y : Finset E4) (hY : IsPacking (Y : Set E4)) (p : E4) (hp : p ∈ Y) :
    ∑ S ∈ (_root_.D4.Cell.labels Y).filter (fun S => p ∈ S), siteScore Y S p ≤
      localVolume (Y : Set E4) p - 8 - 1 / 6 * (24 - ∑ q ∈ Y.erase p, cubicWeight ‖q - p‖) := by
  have hgeom := sector_site_volume_edges_le Y hY p hp
  rw [siteScore_sum_formula, sector_site_angle_sum Y hY p hp]
  linarith only [hgeom]

end D4Crystallization
