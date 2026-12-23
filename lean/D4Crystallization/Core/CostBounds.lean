-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.DefectCost
public import D4Crystallization.Core.CoerciveLJ
public import D4Crystallization.Proofs.Interface
public import Mathlib.Tactic

/-!
# Both coercive inequalities in window form
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma costBounds_nonneg (X : Set E4) (p : E4) :
    0 ≤ defectCost X p := by
  unfold defectCost
  exact le_min (by norm_num)
    (add_nonneg (abs_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))

private lemma costBounds_le_one (X : Set E4) (p : E4) :
    defectCost X p ≤ 1 := by
  unfold defectCost
  exact min_le_left _ _

private lemma costBounds_nearPoints_eq
    (X Z : Finset E4) (p : E4) (A : Finset E4)
    (hZX : Z ⊆ X)
    (hmem : ∀ q ∈ A, q ∈ Z ∧ q ≠ p ∧ ‖q - p‖ < 5 / 2)
    (hgap : ∀ q ∈ Z, q ≠ p → q ∉ A → 5 / 2 ≤ ‖q - p‖)
    (hclean : ∀ q ∈ X \ Z, 5 / 2 ≤ ‖q - p‖) :
    nearPoints (X : Set E4) p = (A : Set E4) := by
  ext q
  change (q ∈ X ∧ q ≠ p ∧ ‖q - p‖ < 5 / 2) ↔ q ∈ A
  constructor
  · rintro ⟨hqX, hqp, hqd⟩
    have hqZ : q ∈ Z := by
      by_contra hqZ
      exact (not_le_of_gt hqd)
        (hclean q (Finset.mem_sdiff.mpr ⟨hqX, hqZ⟩))
    by_contra hqA
    exact (not_le_of_gt hqd) (hgap q hqZ hqp hqA)
  · intro hq
    obtain ⟨hqZ, hqp, hqd⟩ := hmem q hq
    exact ⟨hZX hqZ, hqp, hqd⟩

private lemma costBounds_exists_maximalSeparated (d : ℝ) (X : Finset E4) :
    ∃ Z : Finset E4, MaximalSeparated d X Z := by
  classical
  induction X using Finset.induction_on with
  | empty =>
      refine ⟨∅, ?_⟩
      simp [MaximalSeparated]
  | @insert a X ha ih =>
      rcases ih with ⟨Z, hZX, hsep, hcover⟩
      by_cases hnear : ∃ z ∈ Z, ‖a - z‖ < d
      · refine ⟨Z, ?_, hsep, ?_⟩
        · intro z hz
          exact Finset.mem_insert.mpr (Or.inr (hZX hz))
        · intro x hx hxZ
          rcases Finset.mem_insert.mp hx with rfl | hxX
          · exact hnear
          · exact hcover x hxX hxZ
      · have hfar (z : E4) (hz : z ∈ Z) : d ≤ ‖a - z‖ := by
          exact le_of_not_gt (fun hlt => hnear ⟨z, hz, hlt⟩)
        refine ⟨insert a Z, ?_, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert.mpr (Or.inr (hZX hz))
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with hpa | hpZ
          · have hqa : q ≠ a := by
              intro h
              exact hpq (hpa.trans h.symm)
            rw [hpa]
            exact hfar q ((Finset.mem_insert.mp hq).resolve_left hqa)
          · rcases Finset.mem_insert.mp hq with hqa | hqZ
            · rw [hqa, norm_sub_rev]
              exact hfar p hpZ
            · exact hsep p hpZ q hqZ hpq
        · intro x hx hxnot
          have hxa : x ≠ a := by
            intro h
            subst x
            exact hxnot (Finset.mem_insert_self _ _)
          have hxX : x ∈ X :=
            (Finset.mem_insert.mp hx).resolve_left hxa
          have hxZ : x ∉ Z := by
            intro hz
            exact hxnot (Finset.mem_insert.mpr (Or.inr hz))
          obtain ⟨z, hz, hzd⟩ := hcover x hxX hxZ
          exact ⟨z, Finset.mem_insert.mpr (Or.inr hz), hzd⟩

private lemma costBounds_clean_cost_le
    (X : Set E4) (p : E4) (A : Finset E4)
    (hnear : nearPoints X p = (A : Set E4))
    (hcard : A.card = 24) :
    defectCost X p ≤ ∑ q ∈ A, (‖q - p‖ - 2) ^ 2 := by
  have hncard : (A : Set E4).ncard = 24 := by
    simpa using hcard
  have habs : |((A : Set E4).ncard : ℝ) - 24| = 0 := by
    simp [hncard]
  have hsum :
      (∑' y : (A : Set E4), (‖(y : E4) - p‖ - 2) ^ 2) =
        ∑ q ∈ A, (‖q - p‖ - 2) ^ 2 := by
    change (∑' y : A, (‖(y : E4) - p‖ - 2) ^ 2) =
      ∑ q ∈ A, (‖q - p‖ - 2) ^ 2
    rw [tsum_fintype]
    exact Finset.sum_coe_sort A (fun q : E4 => (‖q - p‖ - 2) ^ 2)
  unfold defectCost
  rw [hnear, habs, zero_add, hsum]
  exact min_le_right _ _

private lemma costBounds_norm_double (p q : E4) :
    ‖(2 : ℝ) • p - (2 : ℝ) • q‖ = 2 * ‖p - q‖ := by
  rw [← smul_sub, norm_smul]
  norm_num

private lemma costBounds_packing_count
    (Z : Finset E4)
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖)
    (d : E4) :
    ((Z.filter fun p => ‖d - p‖ < 5 / 2).card : ℝ) ≤ 1296 := by
  classical
  let Y : Finset E4 := Z.image fun p => (2 : ℝ) • p
  have hinj : Function.Injective (fun p : E4 => (2 : ℝ) • p) := by
    intro p q hpq
    have h := congrArg (fun v : E4 => (1 / 2 : ℝ) • v) hpq
    have hc : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    simpa only [smul_smul, hc, one_smul] using h
  have hY :
      ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → 2 ≤ ‖u - v‖ := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := by
      intro h
      exact huv (congrArg (fun z : E4 => (2 : ℝ) • z) h)
    have hs := hsep q hq p hp hpq.symm
    rw [costBounds_norm_double]
    linarith only [hs]
  have hpack :=
    prop_3_3_packing_count_proof Y hY ((2 : ℝ) • d) 5 (by norm_num)
  have hsub :
      (Z.filter fun p => ‖d - p‖ < 5 / 2).image (fun p => (2 : ℝ) • p) ⊆
        Y.filter (fun u => ‖u - (2 : ℝ) • d‖ ≤ 5) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    obtain ⟨hpZ, hpd⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨p, hpZ, rfl⟩
    · rw [costBounds_norm_double, norm_sub_rev p d]
      linarith only [hpd]
  have hcard :
      (Z.filter fun p => ‖d - p‖ < 5 / 2).card ≤
        (Y.filter fun u => ‖u - (2 : ℝ) • d‖ ≤ 5).card := by
    calc
      _ = ((Z.filter fun p => ‖d - p‖ < 5 / 2).image
          (fun p => (2 : ℝ) • p)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  calc
    _ ≤ ((Y.filter fun u => ‖u - (2 : ℝ) • d‖ ≤ 5).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ 1296 := by
      norm_num at hpack
      exact_mod_cast hpack

private lemma costBounds_sum_split
    (f : E4 → ℝ) (S T : Finset E4) (hTS : T ⊆ S) :
    ∑ p ∈ S, f p = (∑ p ∈ S \ T, f p) + ∑ p ∈ T, f p := by
  have hdisj : Disjoint (S \ T) T := by
    apply Finset.disjoint_left.mpr
    intro p hp hpT
    exact (Finset.mem_sdiff.mp hp).2 hpT
  have hunion : (S \ T) ∪ T = S := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_sdiff.mp hp).1
      · exact hTS hp
    · intro hp
      by_cases hpT : p ∈ T
      · exact Finset.mem_union.mpr (Or.inr hpT)
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_sdiff.mpr ⟨hp, hpT⟩))
  calc
    _ = ∑ p ∈ (S \ T) ∪ T, f p := by rw [hunion]
    _ = _ := Finset.sum_union hdisj

/-- The common geometric estimate. Doubling a `9/5`-separated set and
applying the packing count with radius `5` bounds the number of sites
affected by each deleted point by `6^4 = 1296`. The extra `1` pays for
the deleted point itself. -/
private lemma costBounds_sum_le
    (X Z G : Finset E4) (A : E4 → Finset E4)
    (hZX : Z ⊆ X) (hGZ : G ⊆ Z)
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖)
    (hcard : ∀ p ∈ G, (A p).card = 24)
    (hmem : ∀ p ∈ G, ∀ q ∈ A p,
      q ∈ Z ∧ q ≠ p ∧ ‖q - p‖ < 5 / 2)
    (hgap : ∀ p ∈ G, ∀ q ∈ Z,
      q ≠ p → q ∉ A p → 5 / 2 ≤ ‖q - p‖) :
    ∑ p ∈ X, defectCost (X : Set E4) p ≤
      1297 * ((X \ Z).card : ℝ) + ((Z \ G).card : ℝ) +
        ∑ p ∈ G, ∑ q ∈ A p, (‖q - p‖ - 2) ^ 2 := by
  classical
  let strain : E4 → ℝ := fun p =>
    ∑ q ∈ A p, (‖q - p‖ - 2) ^ 2
  let hits : E4 → ℝ := fun p =>
    ∑ d ∈ X \ Z, if ‖d - p‖ < 5 / 2 then (1 : ℝ) else 0
  have hstrain (p : E4) : 0 ≤ strain p := by
    dsimp [strain]
    exact Finset.sum_nonneg fun q hq => sq_nonneg _
  have hhits (p : E4) : 0 ≤ hits p := by
    dsimp [hits]
    apply Finset.sum_nonneg
    intro d hd
    split_ifs <;> norm_num
  have hpoint :
      ∀ p ∈ G, defectCost (X : Set E4) p ≤ hits p + strain p := by
    intro p hp
    by_cases hnear : ∃ d ∈ X \ Z, ‖d - p‖ < 5 / 2
    · obtain ⟨d, hd, hdp⟩ := hnear
      have hone : 1 ≤ hits p := by
        dsimp [hits]
        calc
          (1 : ℝ) =
              (if ‖d - p‖ < 5 / 2 then (1 : ℝ) else 0) := by
            rw [if_pos hdp]
          _ ≤ ∑ q ∈ X \ Z,
              if ‖q - p‖ < 5 / 2 then (1 : ℝ) else 0 := by
            apply Finset.single_le_sum
              (f := fun q : E4 =>
                if ‖q - p‖ < 5 / 2 then (1 : ℝ) else 0)
            · intro q hq
              split_ifs <;> norm_num
            · exact hd
      have hcost := costBounds_le_one (X : Set E4) p
      linarith only [hcost, hone, hstrain p]
    · have hclean : ∀ q ∈ X \ Z, 5 / 2 ≤ ‖q - p‖ := by
        intro q hq
        exact le_of_not_gt (fun h => hnear ⟨q, hq, h⟩)
      have heq :=
        costBounds_nearPoints_eq X Z p (A p) hZX
          (hmem p hp) (hgap p hp) hclean
      have hcost : defectCost (X : Set E4) p ≤ strain p :=
        costBounds_clean_cost_le (X : Set E4) p (A p) heq (hcard p hp)
      linarith only [hcost, hhits p]
  have hsumHits :
      (∑ p ∈ G, hits p) ≤ 1296 * ((X \ Z).card : ℝ) := by
    dsimp [hits]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ d ∈ X \ Z, (1296 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        calc
          _ ≤ ∑ p ∈ Z,
              if ‖d - p‖ < 5 / 2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hGZ (by
              intro p hp hpG
              split_ifs <;> norm_num)
          _ = ((Z.filter fun p => ‖d - p‖ < 5 / 2).card : ℝ) := by
            rw [← Finset.sum_filter]
            simp
          _ ≤ 1296 := costBounds_packing_count Z hsep d
      _ = _ := by simp [mul_comm]
  have hsumGood :
      (∑ p ∈ G, defectCost (X : Set E4) p) ≤
        (∑ p ∈ G, hits p) + ∑ p ∈ G, strain p := by
    calc
      _ ≤ ∑ p ∈ G, (hits p + strain p) :=
        Finset.sum_le_sum hpoint
      _ = _ := Finset.sum_add_distrib
  have hdeleted :
      (∑ p ∈ X \ Z, defectCost (X : Set E4) p) ≤
        ((X \ Z).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ X \ Z, (1 : ℝ) :=
        Finset.sum_le_sum fun p hp => costBounds_le_one _ _
      _ = _ := by simp
  have hbad :
      (∑ p ∈ Z \ G, defectCost (X : Set E4) p) ≤
        ((Z \ G).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ Z \ G, (1 : ℝ) :=
        Finset.sum_le_sum fun p hp => costBounds_le_one _ _
      _ = _ := by simp
  have hsplitX :=
    costBounds_sum_split (fun p => defectCost (X : Set E4) p) X Z hZX
  have hsplitZ :=
    costBounds_sum_split (fun p => defectCost (X : Set E4) p) Z G hGZ
  change
    ∑ p ∈ X, defectCost (X : Set E4) p ≤
      1297 * ((X \ Z).card : ℝ) + ((Z \ G).card : ℝ) +
        ∑ p ∈ G, strain p
  linarith only [hsplitX, hsplitZ, hdeleted, hbad, hsumGood, hsumHits]

theorem windowCoercive_steep (L K τ : ℝ) (J : ℕ) (η δ0 c : ℝ) (hL : 0 < L) (hτ : 0 < τ) (hη : 0 < η ∧ η < 1 / 10)
    (hc : 0 < c) (hP : CoercivePressure L K τ J η δ0 c) (V : ℝ → ℝ) (hV : SteepClass η (1 / (4 * K)) K δ0 V) :
    ∃ κ : ℝ, 0 < κ ∧ WindowCoercive V (Ppress V) (Estar V) κ := by
  classical
  let A : ℝ := ((J : ℝ) * L + 1) ^ 4
  let C : ℝ := 1298 + A
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    linarith only [hA]
  have hD : 0 < Dforce V := by
    unfold Dforce
    exact neg_pos.mpr (hV.deriv_neg 2 (by norm_num))
  refine ⟨c * Dforce V / C, div_pos (mul_pos hc hD) hC, ?_⟩
  intro X
  obtain ⟨Z, hZ⟩ :=
    costBounds_exists_maximalSeparated (2 / (1 + η)) X
  obtain ⟨j, hj, hjJ, hI, hcore, hpressure⟩ := hP X Z hZ
  let I : Finset E4 := interfaceSites η τ L j Z
  let G : Finset E4 := Z \ I
  have hGZ : G ⊆ Z := by
    intro p hp
    exact (Finset.mem_sdiff.mp hp).1
  have hsep :
      ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖ := by
    intro p hp q hq hpq
    have hden : 0 < 1 + η := by linarith [hη.1]
    have hd : 9 / 5 ≤ 2 / (1 + η) := by
      apply (le_div_iff₀ hden).2
      nlinarith only [hη.2]
    exact hd.trans (hZ.2.1 q hq p hp (Ne.symm hpq))
  have hcard :
      ∀ p ∈ G, (contactNeighbors η Z p).card = 24 := by
    intro p hp
    exact (hcore p hp).1
  have hmem :
      ∀ p ∈ G, ∀ q ∈ contactNeighbors η Z p,
        q ∈ Z ∧ q ≠ p ∧ ‖q - p‖ < 5 / 2 := by
    intro p hp q hq
    simp only [contactNeighbors, Finset.mem_filter, Finset.mem_erase] at hq
    refine ⟨hq.1.2, hq.1.1, ?_⟩
    have hn : 0 ≤ η * ‖q - p‖ :=
      mul_nonneg hη.1.le (norm_nonneg _)
    nlinarith only [hq.2, hn]
  have hgap :
      ∀ p ∈ G, ∀ q ∈ Z,
        q ≠ p → q ∉ contactNeighbors η Z p → 5 / 2 ≤ ‖q - p‖ := by
    intro p hp
    exact (hcore p hp).2
  have hbound :=
    costBounds_sum_le X Z G (contactNeighbors η Z)
      hZ.1 hGZ hsep hcard hmem hgap
  let m : ℝ := (X \ Z).card
  let b : ℝ := (defectSites η τ Z).card
  let Q : ℝ := contactStrain η Z G
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  have hQ : 0 ≤ Q := by
    dsimp [Q, contactStrain]
    exact Finset.sum_nonneg fun p hp =>
      Finset.sum_nonneg fun q hq => sq_nonneg _
  change
    ∑ p ∈ X, defectCost (X : Set E4) p ≤
      1297 * m + ((Z \ G).card : ℝ) + Q at hbound
  have hbad : ((Z \ G).card : ℝ) ≤ A * b := by
    have hsub : Z \ G ⊆ I := by
      intro p hp
      obtain ⟨hpZ, hpG⟩ := Finset.mem_sdiff.mp hp
      by_contra hpI
      exact hpG (Finset.mem_sdiff.mpr ⟨hpZ, hpI⟩)
    have hn : ((Z \ G).card : ℝ) ≤ (I.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    change (I.card : ℝ) ≤ A * b at hI
    exact hn.trans hI
  have hcost :
      ∑ p ∈ X, defectCost (X : Set E4) p ≤ C * (m + b + Q) := by
    dsimp [C]
    nlinarith only
      [hbound, hbad, hm, hb, hQ, mul_nonneg hA hm, mul_nonneg hA hQ]
  have hpaid :
      (c * Dforce V / C) * (∑ p ∈ X, defectCost (X : Set E4) p) ≤
        c * Dforce V * (m + b + Q) := by
    calc
      _ ≤ (c * Dforce V / C) * (C * (m + b + Q)) :=
        mul_le_mul_of_nonneg_left hcost
          (div_nonneg (mul_nonneg hc.le hD.le) hC.le)
      _ = c * Dforce V * (m + b + Q) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hC)]
  have henergy := hpressure V hV
  change
    (X.card : ℝ) * Estar V + c * Dforce V * (m + b + Q) ≤
      pressureLHS V X at henergy
  change
    Estar V * (X.card : ℝ) +
        (c * Dforce V / C) * (∑ p ∈ X, defectCost (X : Set E4) p) ≤
      pressureLHS V X
  nlinarith only [henergy, hpaid]

theorem windowCoercive_lj (hLi : LiLocalCount) : ∃ s₁ : ℝ, 4 < s₁ ∧ ∀ s : ℝ, s₁ ≤ s →
    ∃ κ : ℝ, 0 < κ ∧ WindowCoercive (ljW s) 0 (ljEnergy s) κ := by
  classical
  obtain ⟨δ, c, h₀, C₀, s₁, hδ, hc, hh, hC, hs₁, hmain⟩ :=
    coercive_lj hLi
  refine ⟨s₁, hs₁, ?_⟩
  intro s hs
  refine ⟨c / 1298, by positivity, ?_⟩
  intro X
  simp only [zero_mul, add_zero]
  obtain ⟨Z, G, hZX, hGZ, hsep, hlocal, hstructure, henergy⟩ :=
    hmain s hs X
  have hnbrs (p : E4) :
      (↑(fnbrs Z p) : Set E4) = nbrs (Z : Set E4) p := by
    ext q
    simp [fnbrs, nbrs]
  have hcard : ∀ p ∈ G, (fnbrs Z p).card = 24 := by
    intro p hp
    have ht := hlocal.card p hp
    rw [← hnbrs p] at ht
    simpa using ht
  have hmem :
      ∀ p ∈ G, ∀ q ∈ fnbrs Z p,
        q ∈ Z ∧ q ≠ p ∧ ‖q - p‖ < 5 / 2 := by
    intro p hp q hq
    simp only [fnbrs, Finset.mem_filter] at hq
    exact ⟨hq.1, hq.2.1, lt_trans hq.2.2 (by norm_num)⟩
  have hsep' :
      ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖ := by
    intro p hp q hq hpq
    exact hlocal.sep p hp q hq hpq
  have hgap :
      ∀ p ∈ G, ∀ q ∈ Z,
        q ≠ p → q ∉ fnbrs Z p → 5 / 2 ≤ ‖q - p‖ := by
    intro p hp
    exact (hstructure p hp).1
  have hbound :=
    costBounds_sum_le X Z G (fnbrs Z)
      hZX hGZ hsep' hcard hmem hgap
  change
    ∑ p ∈ X, defectCost (X : Set E4) p ≤
      1297 * ((X \ Z).card : ℝ) + ((Z \ G).card : ℝ) +
        strainSq Z G at hbound
  have hm : 0 ≤ ((X \ Z).card : ℝ) := by positivity
  have hb : 0 ≤ ((Z \ G).card : ℝ) := by positivity
  have hQ : 0 ≤ strainSq Z G := by
    unfold strainSq
    exact Finset.sum_nonneg fun p hp =>
      Finset.sum_nonneg fun q hq => sq_nonneg _
  have hcost :
      ∑ p ∈ X, defectCost (X : Set E4) p ≤
        1298 * (((X \ Z).card : ℝ) + ((Z \ G).card : ℝ) +
          strainSq Z G) := by
    nlinarith only [hbound, hm, hb, hQ]
  have hpaid :
      (c / 1298) * (∑ p ∈ X, defectCost (X : Set E4) p) ≤
        c * (((X \ Z).card : ℝ) + ((Z \ G).card : ℝ) +
          strainSq Z G) := by
    calc
      _ ≤ (c / 1298) *
          (1298 * (((X \ Z).card : ℝ) + ((Z \ G).card : ℝ) +
            strainSq Z G)) :=
        mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = c * (((X \ Z).card : ℝ) + ((Z \ G).card : ℝ) +
          strainSq Z G) := by ring
  change
    ljEnergy s * (X.card : ℝ) +
        (c / 1298) * (∑ p ∈ X, defectCost (X : Set E4) p) ≤
      pairEnergy (ljW s) X
  nlinarith only [henergy, hpaid]

end D4Crystallization
