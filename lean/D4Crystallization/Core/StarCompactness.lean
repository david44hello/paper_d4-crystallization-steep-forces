-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import D4Crystallization.Proofs.Interface
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

/-!
# Stars with small deficit are close to the 24-cell
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter Metric Topology
open scoped ENNReal Classical InnerProductSpace

private lemma continuous_cubicWeight : Continuous cubicWeight := by
  unfold cubicWeight
  exact
    ((continuous_const.max (continuous_const.sub continuous_id)).div_const _).pow 3

private lemma cubicWeight_eq_zero_of_sqrt8_le {d : ℝ} (hd : √8 ≤ d) :
    cubicWeight d = 0 := by
  unfold cubicWeight
  rw [max_eq_left (sub_nonpos.mpr hd)]
  simp

private def boundedStar (Y : Finset E4) (p : E4) : Finset E4 :=
  Y.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ √8

private lemma mem_boundedStar {Y : Finset E4} {p q : E4} :
    q ∈ boundedStar Y p ↔ q ∈ Y ∧ q ≠ p ∧ ‖q - p‖ ≤ √8 := by
  simp only [boundedStar, Finset.mem_filter]

private lemma cubicCount_eq_sum_boundedStar (Y : Finset E4) (p : E4) :
    cubicCount (Y : Set E4) p =
      ∑ q ∈ boundedStar Y p, cubicWeight ‖q - p‖ := by
  classical
  let f : E4 → ℝ := fun q =>
    if q ∈ (Y : Set E4) ∧ q ≠ p then cubicWeight (dist q p) else 0
  have hvanish : ∀ q ∉ boundedStar Y p, f q = 0 := by
    intro q hq
    change
      (if q ∈ (Y : Set E4) ∧ q ≠ p then
        cubicWeight (dist q p) else 0) = 0
    by_cases h : q ∈ (Y : Set E4) ∧ q ≠ p
    · rw [if_pos h]
      have hn : ¬ ‖q - p‖ ≤ √8 := by
        intro hn
        exact hq (mem_boundedStar.mpr ⟨h.1, h.2, hn⟩)
      apply cubicWeight_eq_zero_of_sqrt8_le
      simpa only [dist_eq_norm] using (lt_of_not_ge hn).le
    · exact if_neg h
  have hsum :
      (∑' q : E4, f q) = ∑ q ∈ boundedStar Y p, f q :=
    tsum_eq_sum (f := f) (s := boundedStar Y p) hvanish
  calc
    cubicCount (Y : Set E4) p = ∑ q ∈ boundedStar Y p, f q := by
      unfold cubicCount
      calc
        _ = ∑' q : E4, f q := by
          apply tsum_congr
          intro q
          dsimp only [f]
          split_ifs <;> rfl
        _ = _ := hsum
    _ = ∑ q ∈ boundedStar Y p, cubicWeight ‖q - p‖ := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq' := mem_boundedStar.mp hq
      change
        (if q ∈ (Y : Set E4) ∧ q ≠ p then
          cubicWeight (dist q p) else 0) = cubicWeight ‖q - p‖
      rw [if_pos ⟨hq'.1, hq'.2.1⟩, dist_eq_norm]

private lemma boundedStar_card_le (Y : Finset E4)
    (hY : IsPacking (Y : Set E4)) (p : E4) :
    (boundedStar Y p).card ≤ 256 := by
  have hY' : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 ≤ ‖y - y'‖ := by
    intro y hy y' hy' hne
    simpa only [dist_eq_norm] using hY hy hy' hne
  have hc :=
    prop_3_3_packing_count_proof Y hY' p (√8) (Real.sqrt_nonneg _)
  have hsub :
      boundedStar Y p ⊆ Y.filter (fun q => ‖q - p‖ ≤ √8) := by
    intro q hq
    have hq' := mem_boundedStar.mp hq
    exact Finset.mem_filter.mpr ⟨hq'.1, hq'.2.2⟩
  have hs :
      ((boundedStar Y p).card : ℝ) ≤
        ((Y.filter fun q => ‖q - p‖ ≤ √8).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub)
  have hr : √(8 : ℝ) ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num),
      Real.sqrt_nonneg (8 : ℝ)]
  have hb : (√(8 : ℝ) + 1) ^ 4 ≤ (256 : ℝ) := by
    calc
      _ ≤ (3 + 1 : ℝ) ^ 4 := by gcongr <;> linarith
      _ = 256 := by norm_num
  have hcard : ((boundedStar Y p).card : ℝ) ≤ 256 :=
    hs.trans (hc.trans hb)
  exact_mod_cast hcard

private def indexedStar {k : ℕ} (x : Fin k → E4) : Set E4 :=
  insert 0 (Set.range x)

private lemma mem_indexedStar {k : ℕ} {x : Fin k → E4} {q : E4} :
    q ∈ indexedStar x ↔ q = 0 ∨ ∃ i, x i = q := by
  rfl

private def indexedCubicCount {k : ℕ} (x : Fin k → E4) : ℝ :=
  ∑ i, cubicWeight ‖x i‖

private lemma continuous_indexedCubicCount (k : ℕ) :
    Continuous (fun x : Fin k → E4 => indexedCubicCount x) := by
  unfold indexedCubicCount
  apply continuous_finset_sum
  intro i hi
  exact continuous_cubicWeight.comp (continuous_apply i).norm

private lemma indexedStar_ne_zero {k : ℕ} {x : Fin k → E4}
    (hx : ∀ i, 2 ≤ ‖x i‖) (i : Fin k) :
    x i ≠ 0 := by
  intro hi
  have h := hx i
  rw [hi, norm_zero] at h
  norm_num at h

private lemma indexedStar_injective {k : ℕ} {x : Fin k → E4}
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have h := hsep i j hne
  rw [hij, dist_self] at h
  norm_num at h

private lemma indexedStar_isPacking {k : ℕ} (x : Fin k → E4)
    (hx : ∀ i, 2 ≤ ‖x i‖)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)) :
    IsPacking (indexedStar x) := by
  intro a ha b hb hab
  rcases mem_indexedStar.mp ha with rfl | ⟨i, rfl⟩
  · rcases mem_indexedStar.mp hb with rfl | ⟨j, rfl⟩
    · exact (hab rfl).elim
    · simpa only [dist_zero_left] using hx j
  · rcases mem_indexedStar.mp hb with rfl | ⟨j, rfl⟩
    · simpa only [dist_zero_right] using hx i
    · apply hsep i j
      intro hij
      exact hab (congrArg x hij)

private lemma cubicCount_indexedStar {k : ℕ} (x : Fin k → E4)
    (hx : ∀ i, 2 ≤ ‖x i‖)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)) :
    cubicCount (indexedStar x) 0 = indexedCubicCount x := by
  classical
  let s : Finset E4 := Finset.univ.image x
  have hinj := indexedStar_injective hsep
  unfold cubicCount
  calc
    _ = ∑ q ∈ s,
        (if q ∈ indexedStar x ∧ q ≠ 0 then
          cubicWeight (dist q 0) else 0) := by
      apply tsum_eq_sum
      intro q hq
      by_cases h : q ∈ indexedStar x ∧ q ≠ 0
      · exfalso
        apply hq
        rcases mem_indexedStar.mp h.1 with hzero | ⟨i, hi⟩
        · exact (h.2 hzero).elim
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      · exact if_neg h
    _ = ∑ q ∈ s, cubicWeight ‖q‖ := by
      apply Finset.sum_congr rfl
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      have hmem : x i ∈ indexedStar x :=
        mem_indexedStar.mpr (Or.inr ⟨i, rfl⟩)
      rw [if_pos ⟨hmem, indexedStar_ne_zero hx i⟩, dist_zero_right]
    _ = indexedCubicCount x := by
      dsimp only [s, indexedCubicCount]
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact hinj hij

private def admissibleStars (k : ℕ) : Set (Fin k → E4) :=
  {x | (∀ i, 2 ≤ ‖x i‖ ∧ ‖x i‖ ≤ √8) ∧
    ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)}

private lemma isCompact_admissibleStars (k : ℕ) :
    IsCompact (admissibleStars k) := by
  have hupper :
      IsCompact {x : Fin k → E4 | ∀ i, ‖x i‖ ≤ √8} := by
    convert
      (isCompact_univ_pi
        (fun _ : Fin k => isCompact_closedBall (0 : E4) (√8 : ℝ))) using 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Metric.mem_closedBall, dist_zero_right]
  have hlower :
      IsClosed {x : Fin k → E4 | ∀ i, 2 ≤ ‖x i‖} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i).norm
  have hsep :
      IsClosed {x : Fin k → E4 |
        ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ =>
        isClosed_le continuous_const
          ((continuous_apply i).dist (continuous_apply j))
  have heq : admissibleStars k =
      ({x : Fin k → E4 | ∀ i, ‖x i‖ ≤ √8} ∩
        {x : Fin k → E4 | ∀ i, 2 ≤ ‖x i‖}) ∩
        {x : Fin k → E4 | ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)} := by
    ext x
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨⟨fun i => (hx i).2, fun i => (hx i).1⟩, hs⟩
    · rintro ⟨⟨hu, hl⟩, hs⟩
      exact ⟨fun i => ⟨hl i, hu i⟩, hs⟩
  rw [heq]
  exact (hupper.inter_right hlower).inter_right hsep

private lemma indexedCubicCount_le (hLi : LiLocalCount) {k : ℕ}
    (x : Fin k → E4) (hx : x ∈ admissibleStars k) :
    indexedCubicCount x ≤ 24 := by
  have hp := indexedStar_isPacking x (fun i => (hx.1 i).1) hx.2
  have hz : (0 : E4) ∈ indexedStar x :=
    mem_indexedStar.mpr (Or.inl rfl)
  have h := (hLi (indexedStar x) hp 0 hz).1
  rw [cubicCount_indexedStar x (fun i => (hx.1 i).1) hx.2] at h
  exact h

/-- Norm preservation for the explicit matrix `Q0`. -/
private lemma Q0_norm_map (v : E4) :
    ‖Matrix.toEuclideanLin Q0 v‖ = ‖v‖ := by
  have hcoord (i : Fin 4) :
      (Matrix.toEuclideanLin Q0 v) i =
        (1 / √(2 : ℝ)) *
          (![v 0 + v 1, v 0 - v 1, v 2 + v 3, v 2 - v 3] i) := by
    change (∑ j : Fin 4, Q0 i j * v j) = _
    fin_cases i <;> norm_num [Q0, Fin.sum_univ_four] <;> ring
  have hsq (w : E4) :
      ‖w‖ ^ 2 = ∑ i : Fin 4, w i ^ 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (w i))
  have hc : (1 / √(2 : ℝ)) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hsq, hsq]
  simp [Fin.sum_univ_four, hcoord, mul_pow, hc] <;> ring

/-- Li's convention for a regular 24-cell agrees with the root shell `R`. -/
private lemma regular24Cell_zero_eq_image_R (S : Set E4)
    (hS : IsRegular24Cell S 0) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, S = O '' R := by
  let Q : E4 →ₗᵢ[ℝ] E4 :=
    { toLinearMap := Matrix.toEuclideanLin Q0
      norm_map' := Q0_norm_map }
  let V : E4 ≃ₗᵢ[ℝ] E4 :=
    Q.toLinearIsometryEquiv (by rfl)
  have hV (v : E4) : V v = Matrix.toEuclideanLin Q0 v := by
    simpa only [V, LinearIsometry.toLinearIsometryEquiv_apply] using
      (show Q v = Matrix.toEuclideanLin Q0 v from rfl)
  have hroot (v : E4) (hv : ‖v‖ = 2) :
      V v ∈ R ↔ ∃ z ∈ D4, v = (√2 : ℝ) • z := by
    constructor
    · intro hr
      have hH : V v ∈
          (fun z : E4 => Matrix.toEuclideanLin Q0 ((√2 : ℝ) • z)) '' D4 := by
        rw [eq_1_2_Q0_orthogonal_image_proof.2]
        exact hr.1
      rcases hH with ⟨z, hz, heq⟩
      refine ⟨z, hz, ?_⟩
      apply V.injective
      simpa only [hV] using heq.symm
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hV, ← eq_1_2_Q0_orthogonal_image_proof.2]
        exact ⟨z, hz, rfl⟩
      · simpa only [LinearIsometryEquiv.norm_map] using hv
  rcases hS with ⟨hcard, hnorm, U, hU⟩
  refine ⟨V.symm.trans U, ?_⟩
  ext q
  constructor
  · intro hq
    have hv : ‖U.symm q‖ = 2 := by
      simpa only [LinearIsometryEquiv.norm_map, dist_zero_right] using hnorm q hq
    have hz : ∃ z ∈ D4, U.symm q = (√2 : ℝ) • z :=
      (hU (U.symm q) hv).mp ⟨q, hq, by simp⟩
    refine ⟨V (U.symm q), (hroot (U.symm q) hv).mpr hz, ?_⟩
    change U (V.symm (V (U.symm q))) = q
    simp
  · rintro ⟨r, hr, rfl⟩
    have hv : ‖V.symm r‖ = 2 := by
      simpa only [LinearIsometryEquiv.norm_map] using hr.2
    have hVr : V (V.symm r) ∈ R := by
      simpa using hr
    have hz : ∃ z ∈ D4, V.symm r = (√2 : ℝ) • z :=
      (hroot (V.symm r) hv).mp hVr
    obtain ⟨q, hq, heq⟩ := (hU (V.symm r) hv).mpr hz
    have heq' : q = U (V.symm r) := by
      simpa only [sub_zero] using heq
    change U (V.symm r) ∈ S
    exact heq' ▸ hq

private lemma saturated_indexedStar (hLi : LiLocalCount) {k : ℕ}
    (x : Fin k → E4) (hx : x ∈ admissibleStars k)
    (hcount : indexedCubicCount x = 24) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4,
      (∀ r ∈ R, ∃ i, x i = O r) ∧
      ∀ i, (∃ r ∈ R, x i = O r) ∨ ‖x i‖ = √8 := by
  have hp := indexedStar_isPacking x (fun i => (hx.1 i).1) hx.2
  have hz : (0 : E4) ∈ indexedStar x :=
    mem_indexedStar.mpr (Or.inl rfl)
  have hcc : cubicCount (indexedStar x) 0 = 24 :=
    (cubicCount_indexedStar x (fun i => (hx.1 i).1) hx.2).trans hcount
  have hreg : IsRegular24Cell (closeNeighbors (indexedStar x) 0) 0 :=
    (hLi (indexedStar x) hp 0 hz).2.mp hcc
  obtain ⟨O, hO⟩ := regular24Cell_zero_eq_image_R _ hreg
  refine ⟨O, ?_, ?_⟩
  · intro r hr
    have hmem : O r ∈ closeNeighbors (indexedStar x) 0 := by
      rw [hO]
      exact ⟨r, hr, rfl⟩
    rcases mem_indexedStar.mp hmem.1 with hzero | ⟨i, hi⟩
    · exact (hmem.2.1 hzero).elim
    · exact ⟨i, hi⟩
  · intro i
    by_cases hi : ‖x i‖ < √8
    · left
      have hmem : x i ∈ closeNeighbors (indexedStar x) 0 := by
        refine ⟨mem_indexedStar.mpr (Or.inr ⟨i, rfl⟩),
          indexedStar_ne_zero (fun j => (hx.1 j).1) i, ?_⟩
        simpa only [dist_zero_right] using hi
      rw [hO] at hmem
      rcases hmem with ⟨r, hr, heq⟩
      exact ⟨r, hr, heq.symm⟩
    · right
      exact le_antisymm (hx.1 i).2 (le_of_not_gt hi)

private lemma near_saturated_indexedStar
    (hLi : LiLocalCount) (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ x : Fin k → E4, x ∈ admissibleStars k →
        24 - indexedCubicCount x < τ →
        ∃ y : Fin k → E4, y ∈ admissibleStars k ∧
          indexedCubicCount y = 24 ∧
          ∀ i, dist (x i) (y i) < ε := by
  let K := admissibleStars k
  let G : Set (Fin k → E4) :=
    ⋃ y : {y : Fin k → E4 // y ∈ K ∧ indexedCubicCount y = 24},
      {x : Fin k → E4 | ∀ i, dist (x i) (y.1 i) < ε}
  have hGopen : IsOpen G := by
    dsimp only [G]
    apply isOpen_iUnion
    intro y
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const
  have hsat_mem :
      ∀ y : Fin k → E4, y ∈ K → indexedCubicCount y = 24 → y ∈ G := by
    intro y hy hscore
    refine Set.mem_iUnion.mpr ⟨⟨y, hy, hscore⟩, ?_⟩
    intro i
    simpa only [dist_self] using hε
  have hGextract :
      ∀ x : Fin k → E4, x ∈ G →
        ∃ y : Fin k → E4, y ∈ K ∧ indexedCubicCount y = 24 ∧
          ∀ i, dist (x i) (y i) < ε := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨y, hy⟩
    exact ⟨y.1, y.2.1, y.2.2, hy⟩
  have hBcompact : IsCompact (K \ G) :=
    (isCompact_admissibleStars k).diff hGopen
  by_cases hBne : (K \ G).Nonempty
  · obtain ⟨z, hz, hmax⟩ :=
      hBcompact.exists_isMaxOn hBne
        (continuous_indexedCubicCount k).continuousOn
    have hzlt : indexedCubicCount z < 24 := by
      have hle := indexedCubicCount_le hLi z hz.1
      by_contra hn
      have heq : indexedCubicCount z = 24 :=
        le_antisymm hle (le_of_not_gt hn)
      exact hz.2 (hsat_mem z hz.1 heq)
    refine ⟨24 - indexedCubicCount z, sub_pos.mpr hzlt, ?_⟩
    intro x hx hcount
    apply hGextract x
    by_contra hxG
    have hle : indexedCubicCount x ≤ indexedCubicCount z :=
      @hmax x ⟨hx, hxG⟩
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx hcount
    apply hGextract x
    by_contra hxG
    exact hBne ⟨x, hx, hxG⟩

private lemma near_saturated_boundedStars
    (hLi : LiLocalCount) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ k : ℕ, k ≤ N → ∀ x : Fin k → E4,
        x ∈ admissibleStars k →
        24 - indexedCubicCount x < τ →
        ∃ y : Fin k → E4, y ∈ admissibleStars k ∧
          indexedCubicCount y = 24 ∧
          ∀ i, dist (x i) (y i) < ε := by
  induction N with
  | zero =>
      obtain ⟨τ, hτ, hstab⟩ := near_saturated_indexedStar hLi ε hε 0
      refine ⟨τ, hτ, ?_⟩
      intro k hk x hx hcount
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact hstab x hx hcount
  | succ N ih =>
      obtain ⟨τ, hτ, hstab⟩ := ih
      obtain ⟨σ, hσ, hnext⟩ :=
        near_saturated_indexedStar hLi ε hε (N + 1)
      refine ⟨min τ σ, lt_min hτ hσ, ?_⟩
      intro k hk x hx hcount
      rcases eq_or_lt_of_le hk with heq | hlt
      · subst k
        exact hnext x hx (lt_of_lt_of_le hcount (min_le_right _ _))
      · exact hstab k (Nat.le_of_lt_succ hlt) x hx
          (lt_of_lt_of_le hcount (min_le_left _ _))

private lemma indexed_star_of_small_deficit
    (hLi : LiLocalCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ k : ℕ, k ≤ 256 → ∀ x : Fin k → E4,
        x ∈ admissibleStars k →
        24 - indexedCubicCount x < τ →
        ∃ O : E4 ≃ₗᵢ[ℝ] E4,
          (∀ r ∈ R, ∃ i, ‖x i - O r‖ ≤ ε) ∧
          ∀ i, (∃ r ∈ R, ‖x i - O r‖ ≤ ε) ∨ √8 - ε ≤ ‖x i‖ := by
  obtain ⟨τ, hτ, hstab⟩ := near_saturated_boundedStars hLi ε hε 256
  refine ⟨τ, hτ, ?_⟩
  intro k hk x hx hcount
  obtain ⟨y, hy, hycount, hxy⟩ := hstab k hk x hx hcount
  obtain ⟨O, hroots, hsites⟩ := saturated_indexedStar hLi y hy hycount
  refine ⟨O, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi⟩ := hroots r hr
    refine ⟨i, ?_⟩
    simpa only [hi, dist_eq_norm] using (hxy i).le
  · intro i
    rcases hsites i with ⟨r, hr, hi⟩ | hi
    · left
      refine ⟨r, hr, ?_⟩
      simpa only [hi, dist_eq_norm] using (hxy i).le
    · right
      have hn := norm_sub_norm_le (y i) (x i)
      rw [norm_sub_rev, hi] at hn
      have hd := hxy i
      rw [dist_eq_norm] at hd
      linarith

/-- By compactness and Li's local count: a site of a finite packing whose cubic count is close to `24` has its close
neighbors near a rotated copy of the root shell, and all other sites are at distance almost `√8` or more. -/
theorem star_of_small_deficit (hLi : LiLocalCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Y : Finset E4, IsPacking (Y : Set E4) → ∀ p ∈ Y, 24 - cubicCount (Y : Set E4) p < τ →
      ∃ O : E4 ≃ₗᵢ[ℝ] E4, (∀ r ∈ R, ∃ q ∈ Y, ‖q - p - O r‖ ≤ ε) ∧
        ∀ q ∈ Y, q ≠ p → (∃ r ∈ R, ‖q - p - O r‖ ≤ ε) ∨ √8 - ε ≤ ‖q - p‖ := by
  classical
  obtain ⟨τ, hτ, hstab⟩ := indexed_star_of_small_deficit hLi ε hε
  refine ⟨τ, hτ, ?_⟩
  intro Y hY p hp hcount
  let s := boundedStar Y p
  let e := (Fintype.equivFin {q : E4 // q ∈ s}).symm
  let x : Fin (Fintype.card {q : E4 // q ∈ s}) → E4 :=
    fun i => (e i : E4) - p
  have he (i : Fin (Fintype.card {q : E4 // q ∈ s})) :
      (e i : E4) ∈ Y ∧ (e i : E4) ≠ p ∧ ‖(e i : E4) - p‖ ≤ √8 :=
    mem_boundedStar.mp (e i).property
  have hk : Fintype.card {q : E4 // q ∈ s} ≤ 256 := by
    simpa [s] using boundedStar_card_le Y hY p
  have hxnorm :
      ∀ i, 2 ≤ ‖x i‖ ∧ ‖x i‖ ≤ √8 := by
    intro i
    constructor
    · simpa only [x, dist_eq_norm] using hY (he i).1 hp (he i).2.1
    · exact (he i).2.2
  have hxsep : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j) := by
    intro i j hij
    have hne : (e i : E4) ≠ (e j : E4) := by
      intro heq
      apply hij
      exact e.injective (Subtype.ext heq)
    have hsub : x i - x j = (e i : E4) - (e j : E4) := by
      dsimp only [x]
      abel
    simpa only [dist_eq_norm, hsub] using hY (he i).1 (he j).1 hne
  have hx : x ∈ admissibleStars (Fintype.card {q : E4 // q ∈ s}) :=
    ⟨hxnorm, hxsep⟩
  have hsum : indexedCubicCount x = cubicCount (Y : Set E4) p := by
    rw [cubicCount_eq_sum_boundedStar]
    change
      (∑ i, cubicWeight ‖(e i : E4) - p‖) =
        ∑ q ∈ s, cubicWeight ‖q - p‖
    apply Finset.sum_bij (fun i _ => (e i : E4))
    · intro i hi
      exact (e i).property
    · intro i hi j hj hij
      exact e.injective (Subtype.ext hij)
    · intro q hq
      refine ⟨e.symm ⟨q, hq⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    · intro i hi
      rfl
  obtain ⟨O, hroots, hsites⟩ :=
    hstab _ hk x hx (by simpa only [hsum] using hcount)
  refine ⟨O, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi⟩ := hroots r hr
    exact ⟨(e i : E4), (he i).1, hi⟩
  · intro q hq hqp
    by_cases hcut : ‖q - p‖ ≤ √8
    · have hqs : q ∈ s :=
        mem_boundedStar.mpr ⟨hq, hqp, hcut⟩
      let i := e.symm ⟨q, hqs⟩
      have hei : (e i : E4) = q :=
        congrArg Subtype.val (e.apply_symm_apply ⟨q, hqs⟩)
      have hxi : x i = q - p := by
        change (e i : E4) - p = q - p
        rw [hei]
      simpa only [hxi] using hsites i
    · right
      have hfar : √8 < ‖q - p‖ := lt_of_not_ge hcut
      linarith

end D4Crystallization
