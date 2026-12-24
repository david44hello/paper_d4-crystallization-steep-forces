-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.LocalCrystal
public import D4Crystallization.Core.StarCompactness
public import D4Crystallization.Core.StarRigidity
public import Mathlib.Tactic

/-!
# The local crystal from Li's local count
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma cubic_gap_pos : 0 < √(8 : ℝ) - 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  have hn := Real.sqrt_nonneg (8 : ℝ)
  nlinarith

private lemma cubicWeight_nonneg (d : ℝ) : 0 ≤ cubicWeight d := by
  unfold cubicWeight
  exact pow_nonneg
    (div_nonneg (le_max_left _ _) (le_of_lt cubic_gap_pos)) _

private lemma cubicWeight_lower_near_two {d : ℝ}
    (hd : d ≤ 2 + 1 / 1000) :
    (97 / 100 : ℝ) ≤ cubicWeight d := by
  have hroot : (14 / 5 : ℝ) ≤ √(8 : ℝ) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    have hn := Real.sqrt_nonneg (8 : ℝ)
    nlinarith
  have hnum :
      (99 / 100 : ℝ) * (√8 - 2) ≤ max 0 (√8 - d) := by
    have hm := le_max_right (0 : ℝ) (√8 - d)
    nlinarith
  have hratio :
      (99 / 100 : ℝ) ≤ max 0 (√8 - d) / (√8 - 2) :=
    (le_div_iff₀ cubic_gap_pos).mpr hnum
  unfold cubicWeight
  calc
    (97 / 100 : ℝ) ≤ (99 / 100 : ℝ) ^ 3 := by norm_num
    _ ≤ (max 0 (√8 - d) / (√8 - 2)) ^ 3 := by
      gcongr <;> linarith

private lemma cubicWeight_lower_linear {δ d : ℝ}
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 10000)
    (hd : d ≤ 2 + 4 * δ) :
    1 - 15 * δ ≤ cubicWeight d := by
  have hroot : (14 / 5 : ℝ) ≤ √(8 : ℝ) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    have hn := Real.sqrt_nonneg (8 : ℝ)
    nlinarith
  have hprod : 0 ≤ δ * (5 * (√8 - 2) - 4) :=
    mul_nonneg hδ (by nlinarith)
  have hnum :
      (1 - 5 * δ) * (√8 - 2) ≤ max 0 (√8 - d) := by
    have hm := le_max_right (0 : ℝ) (√8 - d)
    nlinarith
  have hratio :
      1 - 5 * δ ≤ max 0 (√8 - d) / (√8 - 2) :=
    (le_div_iff₀ cubic_gap_pos).mpr hnum
  have hcube : 1 - 15 * δ ≤ (1 - 5 * δ) ^ 3 := by
    have hm := mul_nonneg (sq_nonneg (5 * δ))
      (show 0 ≤ 3 - 5 * δ by linarith)
    nlinarith
  unfold cubicWeight
  refine hcube.trans ?_
  gcongr <;> linarith

private lemma cubicCount_finset_eq (Y : Finset E4) (p : E4) :
    cubicCount (Y : Set E4) p =
      ∑ q ∈ Y.erase p, cubicWeight ‖q - p‖ := by
  classical
  unfold cubicCount
  rw [tsum_eq_sum (s := Y.erase p)]
  · apply Finset.sum_congr rfl
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqY⟩
    simp [hqY, hqp, dist_eq_norm]
  · intro q hq
    have hnot : ¬ (q ∈ (Y : Set E4) ∧ q ≠ p) := by
      intro h
      exact hq (Finset.mem_erase.mpr ⟨h.2, h.1⟩)
    simp only [if_neg hnot]

private lemma positive_smul_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (fun x : E4 => a • x) := by
  intro x y hxy
  have h := congrArg (fun v : E4 => a⁻¹ • v) hxy
  simpa [smul_smul, ne_of_gt ha] using h

private lemma cubicCount_scaled_finset
    (a : ℝ) (ha : 0 < a) (Z : Finset E4) (p : E4) :
    cubicCount (Z.image (fun x : E4 => a • x) : Set E4) (a • p) =
      ∑ q ∈ Z.erase p, cubicWeight (a * ‖q - p‖) := by
  classical
  have hinj : Function.Injective (fun x : E4 => a • x) :=
    positive_smul_injective ha
  have himage :
      (Z.image (fun x : E4 => a • x)).erase (a • p) =
        (Z.erase p).image (fun x : E4 => a • x) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_erase.mp hy with ⟨hne, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hqy⟩
      refine Finset.mem_image.mpr
        ⟨q, Finset.mem_erase.mpr ⟨?_, hq⟩, hqy⟩
      intro hqp
      apply hne
      exact hqy.symm.trans (congrArg (fun x : E4 => a • x) hqp)
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      rcases Finset.mem_erase.mp hq with ⟨hqp, hqZ⟩
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h
        exact hqp (hinj h)
      · exact Finset.mem_image.mpr ⟨q, hqZ, rfl⟩
  rw [cubicCount_finset_eq, himage]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  · intro x hx y hy hxy
    exact hinj hxy

private lemma scaled_isPacking
    (a : ℝ) (ha : 0 < a) (Z : Finset E4)
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 ≤ a * ‖q - p‖) :
    IsPacking (Z.image (fun x : E4 => a • x) : Set E4) := by
  classical
  intro x hx y hy hxy
  rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
  have hpq : p ≠ q := by
    intro h
    apply hxy
    exact congrArg (fun z : E4 => a • z) h
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact hsep q hq p hp hpq.symm

private lemma scaled_cubicCount_le
    (hLi : LiLocalCount) (a : ℝ) (ha : 0 < a) (Z : Finset E4)
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 ≤ a * ‖q - p‖) :
    ∀ p ∈ Z, (∑ q ∈ Z.erase p, cubicWeight (a * ‖q - p‖)) ≤ 24 := by
  classical
  intro p hp
  have hp' : a • p ∈ Z.image (fun x : E4 => a • x) :=
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hc :=
    (hLi _ (scaled_isPacking a ha Z hsep) _ hp').1
  rw [cubicCount_scaled_finset a ha Z p] at hc
  exact hc

private lemma deficit_eq_scaled_cubicCount
    (η : ℝ) (hη : 0 < 1 + η) (Z : Finset E4) (p : E4) :
    deficit η Z p =
      24 - cubicCount
        (Z.image (fun x : E4 => (1 + η) • x) : Set E4)
        ((1 + η) • p) := by
  rw [cubicCount_scaled_finset (1 + η) hη Z p]
  rfl

private lemma deficit_nonneg_of_separated
    (hLi : LiLocalCount) (η : ℝ) (hη : 0 < η) (Z : Finset E4)
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) :
    ∀ p ∈ Z, 0 ≤ deficit η Z p := by
  have ha : 0 < 1 + η := by linarith
  have hmul :
      ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 ≤ (1 + η) * ‖q - p‖ := by
    intro p hp q hq hpq
    have h := (div_le_iff₀ ha).mp (hsep p hp q hq hpq)
    nlinarith
  intro p hp
  have hc := scaled_cubicCount_le hLi (1 + η) ha Z hmul p hp
  unfold deficit
  linarith

private lemma lj_local_count
    (hLi : LiLocalCount) (δ : ℝ) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1 / 10000) (Z : Finset E4)
    (hZ : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 - δ ≤ ‖q - p‖) :
    ∀ p ∈ Z,
      (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card ≤ 24 := by
  classical
  have hden : 0 < 2 - δ := by linarith
  let a : ℝ := 2 / (2 - δ)
  have ha : 0 < a := div_pos (by norm_num) hden
  have ha2 : a ≤ 2 := by
    dsimp [a]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hscale : a * (2 - δ) = 2 := by
    dsimp [a]
    field_simp [ne_of_gt hden]
  have hscaled :
      ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 ≤ a * ‖q - p‖ := by
    intro p hp q hq hpq
    have h :=
      mul_le_mul_of_nonneg_left (hZ p hp q hq hpq) (le_of_lt ha)
    nlinarith [hscale]
  intro p hp
  let S : Finset E4 := Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ
  have hsub : S ⊆ Z.erase p := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
    exact Finset.mem_erase.mpr ⟨hqp, hqZ⟩
  have hlow :
      (S.card : ℝ) * (97 / 100) ≤
        ∑ q ∈ S, cubicWeight (a * ‖q - p‖) := by
    calc
      _ = ∑ q ∈ S, (97 / 100 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        apply cubicWeight_lower_near_two
        have hd : ‖q - p‖ ≤ 2 + δ :=
          (Finset.mem_filter.mp hq).2.2
        have hdist :=
          mul_le_mul_of_nonneg_left hd (le_of_lt ha)
        have had :=
          mul_le_mul_of_nonneg_right ha2 (le_of_lt hδ)
        nlinarith [hscale]
  have hsum :
      (∑ q ∈ S, cubicWeight (a * ‖q - p‖)) ≤
        ∑ q ∈ Z.erase p, cubicWeight (a * ‖q - p‖) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq hnot
    exact cubicWeight_nonneg _
  have htotal := scaled_cubicCount_le hLi a ha Z hscaled p hp
  change S.card ≤ 24
  by_contra h
  have hnat : 25 ≤ S.card := by omega
  have hreal : (25 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hnat
  nlinarith [le_trans hlow (le_trans hsum htotal)]

private lemma nbrs_coe_fnbrs (Z : Finset E4) (p : E4) :
    nbrs (Z : Set E4) p = (fnbrs Z p : Set E4) := by
  ext q
  simp [nbrs, fnbrs]

private lemma rough_pair_distance
    {p x y a b : E4} {ε : ℝ}
    (hx : ‖x - p - a‖ ≤ ε) (hy : ‖y - p - b‖ ≤ ε) :
    |‖x - y‖ - ‖a - b‖| ≤ 2 * ε := by
  calc
    _ ≤ ‖(x - y) - (a - b)‖ := abs_norm_sub_norm_le _ _
    _ = ‖(x - p - a) - (y - p - b)‖ := by
      congr 1
      abel
    _ ≤ ‖x - p - a‖ + ‖y - p - b‖ := norm_sub_le _ _
    _ ≤ 2 * ε := by linarith

/-- Uniform conversion of a sufficiently accurate rough frame into a frame
whose error is linear in the calmness parameter. -/
private lemma uniform_frame_constants :
    ∃ ε h₀ C₀ : ℝ,
      (0 < ε ∧ ε ≤ 1 / 100) ∧ 0 < h₀ ∧ 0 < C₀ ∧
        ∀ Z G : Set E4, ∀ p ∈ Z, ∀ h : ℝ,
          0 ≤ h → h ≤ h₀ → CalmBall Z G p 3 h →
            (∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z p O ε) →
              ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z p O (C₀ * h) := by
  classical
  rcases star_rigidity with ⟨ε₀, C, hε₀, hC, hrigid⟩
  refine ⟨min ε₀ (1 / 100), ε₀, C,
    ⟨lt_min hε₀ (by norm_num), min_le_right _ _⟩, hε₀, hC, ?_⟩
  intro Z G p hp h hh hh₀ hcalm hrough
  let ε : ℝ := min ε₀ (1 / 100)
  have hεsmall : ε ≤ 1 / 100 := min_le_right _ _
  have hεle : ε ≤ ε₀ := min_le_left _ _
  rcases hrough with ⟨O, hO⟩
  have hex :
      ∀ r : E4, ∃ q : E4, q ∈ Z ∧
        (r ∈ R → ‖q - p - O r‖ ≤ ε) := by
    intro r
    by_cases hr : r ∈ R
    · rcases hO r hr with ⟨q, hqZ, hq⟩
      exact ⟨q, hqZ, fun _ => hq⟩
    · exact ⟨p, hp, fun hr' => (hr hr').elim⟩
  choose q hqZ hq using hex
  have hrad :
      ∀ r ∈ R, |‖q r - p‖ - 2| ≤ ε := by
    intro r hr
    have hn : ‖O r‖ = 2 := (O.norm_map r).trans hr.2
    calc
      _ = |‖q r - p‖ - ‖O r‖| := by rw [hn]
      _ ≤ ‖q r - p - O r‖ := abs_norm_sub_norm_le _ _
      _ ≤ ε := hq r hr
  have hspokes :
      ∀ r ∈ R, |‖q r - p‖ - 2| ≤ h := by
    intro r hr
    have hb := abs_le.mp (hrad r hr)
    have hne : q r ≠ p := by
      intro heq
      have hl := hb.1
      rw [heq, sub_self, norm_zero] at hl
      linarith
    have hnear : ‖q r - p‖ < 12 / 5 := by
      linarith [hb.2]
    exact (hcalm p hp (by simp)).2 (q r) ⟨hqZ r, hne, hnear⟩
  have hlinks :
      ∀ r ∈ R, ∀ s ∈ R, ‖r - s‖ = 2 →
        |‖q r - q s‖ - 2| ≤ h := by
    intro r hr s hs hrs
    have hn : ‖O r - O s‖ = 2 := by
      rw [← O.map_sub, O.norm_map, hrs]
    have he : |‖q r - q s‖ - 2| ≤ 2 * ε := by
      simpa only [hn] using rough_pair_distance (hq r hr) (hq s hs)
    have hb := abs_le.mp he
    have hne : q s ≠ q r := by
      intro heq
      have hl := hb.1
      rw [heq, sub_self, norm_zero] at hl
      linarith
    have hnear : ‖q s - q r‖ < 12 / 5 := by
      rw [norm_sub_rev (q s) (q r)]
      linarith [hb.2]
    have hrball : ‖q r - p‖ ≤ 3 := by
      have hu := (abs_le.mp (hrad r hr)).2
      linarith
    have hc :=
      (hcalm (q r) (hqZ r) hrball).2 (q s) ⟨hqZ s, hne, hnear⟩
    rw [norm_sub_rev (q r) (q s)]
    exact hc
  let x : E4 → E4 := fun r => O.symm (q r - p)
  have hxclose : ∀ r ∈ R, ‖x r - r‖ ≤ ε₀ := by
    intro r hr
    have heq : x r - r = O.symm (q r - p - O r) := by
      simp [x, map_sub]
    rw [heq, O.symm.norm_map]
    exact (hq r hr).trans hεle
  have hxnorm : ∀ r : E4, ‖x r‖ = ‖q r - p‖ := by
    intro r
    exact O.symm.norm_map _
  have hxlink :
      ∀ r s : E4, ‖x r - x s‖ = ‖q r - q s‖ := by
    intro r s
    calc
      _ = ‖O.symm ((q r - p) - (q s - p))‖ := by
        simp only [map_sub, x]
      _ = ‖(q r - p) - (q s - p)‖ := O.symm.norm_map _
      _ = ‖q r - q s‖ := by
        congr 1
        abel
  rcases hrigid h hh hh₀ x hxclose
      (by
        intro r hr
        rw [hxnorm]
        exact hspokes r hr)
      (by
        intro r hr s hs hrs
        rw [hxlink]
        exact hlinks r hr s hs hrs) with ⟨O₁, hO₁⟩
  refine ⟨O₁.trans O, ?_⟩
  intro r hr
  refine ⟨q r, hqZ r, ?_⟩
  have heq :
      q r - p - (O₁.trans O) r = O (x r - O₁ r) := by
    simp [x, map_sub]
  rw [heq, O.norm_map]
  exact hO₁ r hr

private lemma fnbrs_scaled_eq
    (a : ℝ) (ha : 1 ≤ a) (Z : Finset E4) (p : E4)
    (hshort : ∀ q ∈ fnbrs Z p, a * ‖q - p‖ < 12 / 5) :
    fnbrs (Z.image (fun x : E4 => a • x)) (a • p) =
      (fnbrs Z p).image (fun x : E4 => a • x) := by
  classical
  have ha0 : 0 < a := by linarith
  have hinj : Function.Injective (fun x : E4 => a • x) :=
    positive_smul_injective ha0
  have hnorm :
      ∀ q : E4, ‖a • q - a • p‖ = a * ‖q - p‖ := by
    intro q
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
  ext y
  constructor
  · intro hy
    rcases Finset.mem_filter.mp hy with ⟨hyZ, hyne, hyd⟩
    rcases Finset.mem_image.mp hyZ with ⟨q, hqZ, rfl⟩
    have hqp : q ≠ p := by
      intro h
      exact hyne (congrArg (fun x : E4 => a • x) h)
    have hqd : ‖q - p‖ < 12 / 5 := by
      rw [hnorm] at hyd
      nlinarith [norm_nonneg (q - p)]
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hqZ, hqp, hqd⟩, rfl⟩
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hlen := hshort q hq
    rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨q, hqZ, rfl⟩, ?_, ?_⟩
    · intro h
      exact hqp (hinj h)
    · rw [hnorm]
      exact hlen

/-- A sufficiently close star, with a gap to all other sites, has exactly
24 contact neighbors. -/
private lemma rough_frame_card
    (Z : Finset E4) (p : E4) (hp : p ∈ Z)
    (e : ℝ) (hesmall : e ≤ 1 / 100)
    (hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖)
    (O : E4 ≃ₗᵢ[ℝ] E4) (hO : IsFrame (Z : Set E4) p O e)
    (hcover : ∀ q ∈ Z, q ≠ p →
      (∃ r ∈ R, ‖q - p - O r‖ ≤ e) ∨ 5 / 2 ≤ ‖q - p‖) :
    (fnbrs Z p).card = 24 := by
  classical
  have hRfin : R.Finite :=
    Set.finite_of_ncard_ne_zero (by
      rw [eq_1_3_root_shell_proof.2]
      norm_num)
  let T : Finset E4 := hRfin.toFinset
  have hTset : (T : Set E4) = R := by
    ext r
    simp [T]
  have hTcard : T.card = 24 := by
    calc
      T.card = (T : Set E4).ncard := (Set.ncard_coe_finset T).symm
      _ = 24 := by rw [hTset, eq_1_3_root_shell_proof.2]
  have hex : ∀ r : E4, ∃ q : E4, q ∈ Z ∧
      (r ∈ R → ‖q - p - O r‖ ≤ e) := by
    intro r
    by_cases hr : r ∈ R
    · rcases hO r hr with ⟨q, hqZ, hq⟩
      exact ⟨q, hqZ, fun _ => hq⟩
    · exact ⟨p, hp, fun hr' => (hr hr').elim⟩
  choose f hfZ hf using hex
  have hrad : ∀ r ∈ R, |‖f r - p‖ - 2| ≤ e := by
    intro r hr
    calc
      _ = |‖f r - p‖ - ‖O r‖| := by rw [O.norm_map, hr.2]
      _ ≤ ‖f r - p - O r‖ := abs_norm_sub_norm_le _ _
      _ ≤ e := hf r hr
  have hfmem : ∀ r ∈ R, f r ∈ fnbrs Z p := by
    intro r hr
    have hb := abs_le.mp (hrad r hr)
    refine Finset.mem_filter.mpr ⟨hfZ r, ?_, ?_⟩
    · intro heq
      have hl := hb.1
      rw [heq, sub_self, norm_zero] at hl
      linarith
    · linarith [hb.2]
  have hfinj : Set.InjOn f (T : Set E4) := by
    intro r hr s hs heq
    have hrR : r ∈ R := by simpa [T] using hr
    have hsR : s ∈ R := by simpa [T] using hs
    by_contra hne
    have hrootsep : 2 ≤ ‖O r - O s‖ := by
      rw [← O.map_sub, O.norm_map]
      exact sec1_1_H_norms_proof.1 (r - s)
        (sec1_1_H_lattice_covolume_proof.2.1 r hrR.1 s hsR.1)
        (sub_ne_zero.mpr hne)
    have hpair := rough_pair_distance (hf r hrR) (hf s hsR)
    rw [heq, sub_self, norm_zero] at hpair
    have hl := (abs_le.mp hpair).1
    linarith
  have himage : T.image f = fnbrs Z p := by
    ext q
    constructor
    · intro hq
      rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
      exact hfmem r (by simpa [T] using hr)
    · intro hq
      rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
      rcases hcover q hqZ hqp with hnear | hfar
      · rcases hnear with ⟨r, hr, hqr⟩
        have heq : q = f r := by
          by_contra hne
          have hd := hsep (f r) (hfZ r) q hqZ
            (fun heq => hne heq.symm)
          have he := rough_pair_distance hqr (hf r hr)
          have hu := (abs_le.mp he).2
          simp only [sub_self, norm_zero, sub_zero] at hu
          linarith
        exact Finset.mem_image.mpr
          ⟨r, by simpa [T] using hr, heq.symm⟩
      · linarith
  rw [← himage, Finset.card_image_iff.mpr hfinj, hTcard]

/-- The Lennard–Jones compactness step: a saturated site has no additional
contact neighbors and admits an arbitrarily accurate rough frame. -/
private lemma lj_rough_stars
    (hLi : LiLocalCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, (0 < δ₀ ∧ δ₀ < 1 / 10) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Z : Finset E4,
        (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 - δ ≤ ‖q - p‖) →
          ∀ p ∈ Z,
            (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card = 24 →
              (∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) ∧
                ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O ε := by
  classical
  let e : ℝ := min (ε / 4) (1 / 1000)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have heε : e ≤ ε / 4 := min_le_left _ _
  have hecap : e ≤ 1 / 1000 := min_le_right _ _
  rcases star_of_small_deficit hLi e he with ⟨τ, hτ, hstar⟩
  let δ₀ : ℝ := min (1 / 10000) (min (e / 4) (τ / 1000))
  have hδ₀ : 0 < δ₀ := by
    exact lt_min (by norm_num)
      (lt_min (by positivity) (by positivity))
  have hδ₀small : δ₀ < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ₀, ⟨hδ₀, hδ₀small⟩, ?_⟩
  intro δ hδ hδle Z hZ p hp hcard
  have hδtiny : δ ≤ 1 / 10000 :=
    hδle.trans (min_le_left _ _)
  have hδe : δ ≤ e / 4 :=
    hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδτ : δ ≤ τ / 1000 :=
    hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hden : 0 < 2 - δ := by linarith
  let a : ℝ := 2 / (2 - δ)
  have ha : 0 < a := div_pos (by norm_num) hden
  have hscale : a * (2 - δ) = 2 := by
    dsimp [a]
    field_simp [ne_of_gt hden]
  have ha1 : 1 ≤ a := by
    nlinarith
  have haupper : a ≤ 11 / 10 := by
    dsimp [a]
    apply (div_le_iff₀ hden).mpr
    linarith
  have ha2 : a ≤ 2 := by linarith
  have haδ : a - 1 ≤ δ := by
    have hm := mul_le_mul_of_nonneg_right ha2 hδ.le
    nlinarith [hscale]
  have hscaled :
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 2 ≤ a * ‖y - x‖ := by
    intro x hx y hy hxy
    have hm :=
      mul_le_mul_of_nonneg_left (hZ x hx y hy hxy) ha.le
    nlinarith [hscale]
  let S : Finset E4 := Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ
  have hScard : S.card = 24 := hcard
  have hSsub : S ⊆ Z.erase p := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
    exact Finset.mem_erase.mpr ⟨hqp, hqZ⟩
  have hlow :
      24 * (1 - 15 * δ) ≤
        ∑ q ∈ Z.erase p, cubicWeight (a * ‖q - p‖) := by
    calc
      _ = ∑ q ∈ S, (1 - 15 * δ) := by
        simp [hScard]
        ring
      _ ≤ ∑ q ∈ S, cubicWeight (a * ‖q - p‖) := by
        apply Finset.sum_le_sum
        intro q hq
        apply cubicWeight_lower_linear hδ.le hδtiny
        have hd : ‖q - p‖ ≤ 2 + δ :=
          (Finset.mem_filter.mp hq).2.2
        have hm := mul_le_mul_of_nonneg_left hd ha.le
        have hm' := mul_le_mul_of_nonneg_right ha2 hδ.le
        nlinarith [hscale]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSsub
        intro q hq hnot
        exact cubicWeight_nonneg _
  let Y : Finset E4 := Z.image (fun x : E4 => a • x)
  have hpY : a • p ∈ Y := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hdef : 24 - cubicCount (Y : Set E4) (a • p) < τ := by
    change 24 -
      cubicCount (Z.image (fun x : E4 => a • x) : Set E4) (a • p) < τ
    rw [cubicCount_scaled_finset a ha Z p]
    nlinarith
  rcases hstar Y (scaled_isPacking a ha Z hscaled) (a • p) hpY hdef with
    ⟨O, hO, hcover⟩
  let θ : ℝ := e + 2 * δ
  have hθsmall : θ ≤ 1 / 100 := by
    dsimp [θ]
    linarith
  have hθε : θ ≤ ε := by
    dsimp [θ]
    linarith
  have hconvert :
      ∀ q r : E4, r ∈ R →
        ‖a • q - a • p - O r‖ ≤ e →
          ‖q - p - O r‖ ≤ θ := by
    intro q r hr hnear
    have hid :
        a • (q - p - O r) =
          (a • q - a • p - O r) - (a - 1) • O r := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hbound : a * ‖q - p - O r‖ ≤ e + 2 * δ := by
      calc
        _ = ‖a • (q - p - O r)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        _ = ‖(a • q - a • p - O r) - (a - 1) • O r‖ :=
          congrArg norm hid
        _ ≤ ‖a • q - a • p - O r‖ + ‖(a - 1) • O r‖ :=
          norm_sub_le _ _
        _ ≤ e + 2 * δ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ha1), O.norm_map, hr.2]
          linarith
    have hm :=
      mul_le_mul_of_nonneg_right ha1 (norm_nonneg (q - p - O r))
    dsimp [θ]
    nlinarith
  have hrough : IsFrame (Z : Set E4) p O θ := by
    intro r hr
    rcases hO r hr with ⟨y, hy, hnear⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    exact ⟨q, hq, hconvert q r hr hnear⟩
  have hroot : (14 / 5 : ℝ) ≤ √(8 : ℝ) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    have hn := Real.sqrt_nonneg (8 : ℝ)
    nlinarith
  have hcoverZ : ∀ q ∈ Z, q ≠ p →
      (∃ r ∈ R, ‖q - p - O r‖ ≤ θ) ∨ 5 / 2 ≤ ‖q - p‖ := by
    intro q hq hqp
    have hqY : a • q ∈ Y := Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hne : a • q ≠ a • p := by
      intro heq
      exact hqp (positive_smul_injective ha heq)
    rcases hcover (a • q) hqY hne with hnear | hfar
    · rcases hnear with ⟨r, hr, hnear⟩
      exact Or.inl ⟨r, hr, hconvert q r hr hnear⟩
    · right
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hfar
      have hm :=
        mul_le_mul_of_nonneg_right haupper (norm_nonneg (q - p))
      nlinarith
  have hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖ := by
    intro x hx y hy hxy
    have hd := hZ x hx y hy hxy
    linarith
  have hfncard : (fnbrs Z p).card = 24 :=
    rough_frame_card Z p hp θ hθsmall hsep O hrough hcoverZ
  have hSfn : S ⊆ fnbrs Z p := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
    refine Finset.mem_filter.mpr ⟨hqZ, hqp, ?_⟩
    linarith
  have hS_eq : S = fnbrs Z p :=
    Finset.eq_of_subset_of_card_le hSfn (by rw [hfncard, hScard])
  refine ⟨?_, O, ?_⟩
  · intro q hq
    have hqS : q ∈ S := by rw [hS_eq]; exact hq
    exact (Finset.mem_filter.mp hqS).2.2
  · intro r hr
    rcases hrough r hr with ⟨q, hqZ, hq⟩
    exact ⟨q, hqZ, hq.trans hθε⟩

/-- The geometric part of the Lennard–Jones construction, separated from the local count. -/
private lemma local_crystal_lj_geometry (hLi : LiLocalCount) :
    ∃ δ₀ h₀ C₀ : ℝ, (0 < δ₀ ∧ δ₀ < 1 / 10) ∧ 0 < h₀ ∧ 0 < C₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Z : Finset E4,
        (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 - δ ≤ ‖q - p‖) →
          ∀ G : Finset E4,
            G = Z.filter (fun p =>
              (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card = 24) →
            LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4) ∧
              ∀ p ∈ G,
                (∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) ∧
                  ∃ O : E4 ≃ₗᵢ[ℝ] E4,
                    IsFrame (Z : Set E4) p O (1 / 10) := by
  classical
  rcases uniform_frame_constants with
    ⟨ε, h₀, C₀, hε, hh₀, hC₀, hframe⟩
  rcases lj_rough_stars hLi ε hε.1 with ⟨δ₀, hδ₀, hstars⟩
  refine ⟨δ₀, h₀, C₀, hδ₀, hh₀, hC₀, ?_⟩
  intro δ hδ hδle Z hZ G hG
  have hδsmall : δ < 1 / 10 := lt_of_le_of_lt hδle hδ₀.2
  have hpG :
      ∀ p ∈ G, p ∈ Z ∧
        (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card = 24 := by
    intro p hp
    rw [hG] at hp
    exact Finset.mem_filter.mp hp
  have hdata :
      ∀ p ∈ G,
        (∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) ∧
          ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O ε := by
    intro p hp
    exact hstars δ hδ hδle Z hZ p (hpG p hp).1 (hpG p hp).2
  have hfn :
      ∀ p ∈ G, fnbrs Z p =
        Z.filter (fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ) := by
    intro p hp
    ext q
    constructor
    · intro hq
      rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
      exact Finset.mem_filter.mpr
        ⟨hqZ, hqp, (hdata p hp).1 q hq⟩
    · intro hq
      rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
      refine Finset.mem_filter.mpr ⟨hqZ, hqp, ?_⟩
      linarith
  have hLC : LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4) := by
    refine
      { subset := ?_
        sep := ?_
        card := ?_
        frame := ?_ }
    · intro p hp
      exact (hpG p hp).1
    · intro p hp q hq hpq
      have hd := hZ p hp q hq hpq
      linarith
    · intro p hp
      rw [nbrs_coe_fnbrs, Set.ncard_coe_finset, hfn p hp]
      exact (hpG p hp).2
    · intro p hp h hh hhle hcalm
      exact hframe (Z : Set E4) (G : Set E4) p (hpG p hp).1
        h hh hhle hcalm (hdata p hp).2
  refine ⟨hLC, ?_⟩
  intro p hp
  refine ⟨(hdata p hp).1, ?_⟩
  rcases (hdata p hp).2 with ⟨O, hO⟩
  refine ⟨O, ?_⟩
  intro r hr
  rcases hO r hr with ⟨q, hqZ, hq⟩
  refine ⟨q, hqZ, hq.trans ?_⟩
  linarith [hε.2]

/-- Lennard–Jones track: in a `(2 - δ)`-separated finite set every site has at most 24 points within `2 + δ`, and the sites with
exactly 24 form a local crystal. -/
theorem local_crystal_lj (hLi : LiLocalCount) : ∃ δ₀ h₀ C₀ : ℝ, (0 < δ₀ ∧ δ₀ < 1 / 10) ∧ 0 < h₀ ∧ 0 < C₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Z : Finset E4, (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 - δ ≤ ‖q - p‖) →
      (∀ p ∈ Z, (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card ≤ 24) ∧
        ∀ G : Finset E4, G = Z.filter (fun p => (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card = 24) →
          LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4) ∧
            ∀ p ∈ G, (∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) ∧ ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O (1 / 10) := by
  rcases local_crystal_lj_geometry hLi with
    ⟨δ₁, h₀, C₀, hδ₁, hh₀, hC₀, hgeom⟩
  refine ⟨min δ₁ (1 / 10000), h₀, C₀, ?_, hh₀, hC₀, ?_⟩
  · exact ⟨lt_min hδ₁.1 (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) hδ₁.2⟩
  · intro δ hδ hδle Z hZ
    refine ⟨lj_local_count hLi δ hδ
      (le_trans hδle (min_le_right _ _)) Z hZ, ?_⟩
    exact hgeom δ hδ (le_trans hδle (min_le_left _ _)) Z hZ

/-- Compactness supplies the coarse pressure stars, contact identification,
and the gap to all noncontacts, without using the linear deficit estimate. -/
private lemma steep_coarse_stars
    (hLi : LiLocalCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ₀ η₀ : ℝ,
      0 < τ₀ ∧ (0 < η₀ ∧ η₀ < 1 / 10) ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ Z : Finset E4,
          (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) →
            ∀ p ∈ Z, deficit η Z p < τ₀ →
              (fnbrs Z p).card = 24 ∧
                (∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O ε) ∧
                (∃ O : E4 ≃ₗᵢ[ℝ] E4,
                  IsFrame
                    (Z.image (fun x : E4 => (1 + η) • x) : Set E4)
                    ((1 + η) • p) O ε) ∧
                contactNeighbors η Z p = fnbrs Z p ∧
                  ∀ q ∈ Z, q ≠ p → q ∉ fnbrs Z p →
                    5 / 2 ≤ ‖q - p‖ := by
  classical
  let e : ℝ := min (ε / 4) (1 / 1000)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have heε : e ≤ ε / 4 := min_le_left _ _
  have hecap : e ≤ 1 / 1000 := min_le_right _ _
  rcases star_of_small_deficit hLi e he with ⟨τ, hτ, hstar⟩
  let η₀ : ℝ := min (1 / 10000) (e / 4)
  have hη₀ : 0 < η₀ :=
    lt_min (by norm_num) (by positivity)
  have hη₀small : η₀ < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨τ, η₀, hτ, ⟨hη₀, hη₀small⟩, ?_⟩
  intro η hη hηle Z hZ p hp hw
  have hηtiny : η ≤ 1 / 10000 :=
    hηle.trans (min_le_left _ _)
  have hηe : η ≤ e / 4 :=
    hηle.trans (min_le_right _ _)
  let a : ℝ := 1 + η
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have ha1 : 1 ≤ a := by
    dsimp [a]
    linarith
  have haupper : a ≤ 11 / 10 := by
    dsimp [a]
    linarith
  have hscaled :
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 2 ≤ a * ‖y - x‖ := by
    intro x hx y hy hxy
    have hd := (div_le_iff₀ ha).mp (hZ x hx y hy hxy)
    change 2 ≤ (1 + η) * ‖y - x‖
    nlinarith
  let Y : Finset E4 := Z.image (fun x : E4 => a • x)
  have hpY : a • p ∈ Y :=
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hdef : 24 - cubicCount (Y : Set E4) (a • p) < τ := by
    change 24 -
      cubicCount
        (Z.image (fun x : E4 => (1 + η) • x) : Set E4)
        ((1 + η) • p) < τ
    rw [← deficit_eq_scaled_cubicCount η ha Z p]
    exact hw
  rcases hstar Y (scaled_isPacking a ha Z hscaled) (a • p) hpY hdef with
    ⟨O, hO, hcover⟩
  let θ : ℝ := e + 2 * η
  have hθsmall : θ ≤ 1 / 100 := by
    dsimp [θ]
    linarith
  have hθε : θ ≤ ε := by
    dsimp [θ]
    linarith
  have hnorm :
      ∀ q : E4, ‖a • q - a • p‖ = a * ‖q - p‖ := by
    intro q
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hconvert :
      ∀ q r : E4, r ∈ R →
        ‖a • q - a • p - O r‖ ≤ e →
          ‖q - p - O r‖ ≤ θ := by
    intro q r hr hnear
    have hid :
        a • (q - p - O r) =
          (a • q - a • p - O r) - (a - 1) • O r := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hbound : a * ‖q - p - O r‖ ≤ e + 2 * η := by
      calc
        _ = ‖a • (q - p - O r)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        _ = ‖(a • q - a • p - O r) - (a - 1) • O r‖ :=
          congrArg norm hid
        _ ≤ ‖a • q - a • p - O r‖ + ‖(a - 1) • O r‖ :=
          norm_sub_le _ _
        _ ≤ e + 2 * η := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ha1), O.norm_map, hr.2]
          dsimp [a]
          linarith
    have hm :=
      mul_le_mul_of_nonneg_right ha1 (norm_nonneg (q - p - O r))
    dsimp [θ]
    nlinarith
  have hrough : IsFrame (Z : Set E4) p O θ := by
    intro r hr
    rcases hO r hr with ⟨y, hy, hnear⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    exact ⟨q, hq, hconvert q r hr hnear⟩
  have hroot : (14 / 5 : ℝ) ≤ √(8 : ℝ) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    have hn := Real.sqrt_nonneg (8 : ℝ)
    nlinarith
  have hcoverZ : ∀ q ∈ Z, q ≠ p →
      (∃ r ∈ R, ‖q - p - O r‖ ≤ θ) ∨ 5 / 2 ≤ ‖q - p‖ := by
    intro q hq hqp
    have hqY : a • q ∈ Y :=
      Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hne : a • q ≠ a • p := by
      intro heq
      exact hqp (positive_smul_injective ha heq)
    rcases hcover (a • q) hqY hne with hnear | hfar
    · rcases hnear with ⟨r, hr, hnear⟩
      exact Or.inl ⟨r, hr, hconvert q r hr hnear⟩
    · right
      rw [hnorm] at hfar
      have hm :=
        mul_le_mul_of_nonneg_right haupper (norm_nonneg (q - p))
      nlinarith
  have hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖ := by
    intro x hx y hy hxy
    have hbase : (9 / 5 : ℝ) ≤ 2 / (1 + η) := by
      apply (le_div_iff₀ ha).mpr
      nlinarith
    exact hbase.trans (hZ x hx y hy hxy)
  have hcard : (fnbrs Z p).card = 24 :=
    rough_frame_card Z p hp θ hθsmall hsep O hrough hcoverZ
  have hshort :
      ∀ q ∈ fnbrs Z p, a * ‖q - p‖ < 11 / 5 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
    have hqY : a • q ∈ Y :=
      Finset.mem_image.mpr ⟨q, hqZ, rfl⟩
    have hne : a • q ≠ a • p := by
      intro heq
      exact hqp (positive_smul_injective ha heq)
    rcases hcover (a • q) hqY hne with hnear | hfar
    · rcases hnear with ⟨r, hr, hnear⟩
      have hb : |a * ‖q - p‖ - 2| ≤ e := by
        calc
          _ = |‖a • q - a • p‖ - ‖O r‖| := by
            rw [hnorm, O.norm_map, hr.2]
          _ ≤ ‖a • q - a • p - O r‖ := abs_norm_sub_norm_le _ _
          _ ≤ e := hnear
      linarith [(abs_le.mp hb).2]
    · rw [hnorm] at hfar
      have hm :=
        mul_le_mul_of_nonneg_right haupper (norm_nonneg (q - p))
      nlinarith
  have hcontact : contactNeighbors η Z p = fnbrs Z p := by
    ext q
    constructor
    · intro hq
      rcases Finset.mem_filter.mp hq with ⟨hqe, hqd⟩
      rcases Finset.mem_erase.mp hqe with ⟨hqp, hqZ⟩
      change a * ‖q - p‖ < 11 / 5 at hqd
      have hm :=
        mul_le_mul_of_nonneg_right ha1 (norm_nonneg (q - p))
      refine Finset.mem_filter.mpr ⟨hqZ, hqp, ?_⟩
      linarith
    · intro hq
      have hd := hshort q hq
      rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hqp, hqZ⟩, hd⟩
  refine ⟨hcard, ?_, ?_, hcontact, ?_⟩
  · refine ⟨O, ?_⟩
    intro r hr
    rcases hrough r hr with ⟨q, hqZ, hq⟩
    exact ⟨q, hqZ, hq.trans hθε⟩
  · refine ⟨O, ?_⟩
    intro r hr
    rcases hO r hr with ⟨q, hqY, hq⟩
    exact ⟨q, hqY, hq.trans (by linarith)⟩
  · intro q hq hqp hnot
    rcases hcoverZ q hq hqp with hnear | hfar
    · rcases hnear with ⟨r, hr, hqr⟩
      have hb : |‖q - p‖ - 2| ≤ θ := by
        calc
          _ = |‖q - p‖ - ‖O r‖| := by rw [O.norm_map, hr.2]
          _ ≤ ‖q - p - O r‖ := abs_norm_sub_norm_le _ _
          _ ≤ θ := hqr
      have hmem : q ∈ fnbrs Z p := by
        refine Finset.mem_filter.mpr ⟨hq, hqp, ?_⟩
        linarith [(abs_le.mp hb).2]
      exact (hnot hmem).elim
    · exact hfar

/-- On a short contact, the loss of cubic weight is at least twice
the spoke excess. -/
private lemma cubicWeight_upper_contact {d : ℝ}
    (hd : 2 ≤ d) (hdsmall : d ≤ 2 + 1 / 1000) :
    cubicWeight d ≤ 1 - 2 * (d - 2) := by
  have hrootlow : (14 / 5 : ℝ) ≤ √(8 : ℝ) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    have hn := Real.sqrt_nonneg (8 : ℝ)
    nlinarith
  have hrootup : √(8 : ℝ) ≤ 3 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    have hn := Real.sqrt_nonneg (8 : ℝ)
    nlinarith
  have hnum : 0 ≤ √8 - d := by linarith
  have hδ : 0 ≤ d - 2 := by linarith
  have hδsmall : d - 2 ≤ 1 / 1000 := by linarith
  have hprod : 0 ≤ (d - 2) * (3 - √8) :=
    mul_nonneg hδ (by linarith)
  have hratio :
      (√8 - d) / (√8 - 2) ≤ 1 - (d - 2) := by
    apply (div_le_iff₀ cubic_gap_pos).mpr
    nlinarith
  have hratio0 : 0 ≤ (√8 - d) / (√8 - 2) :=
    div_nonneg hnum cubic_gap_pos.le
  have hpower : cubicWeight d ≤ (1 - (d - 2)) ^ 3 := by
    unfold cubicWeight
    rw [max_eq_right hnum]
    gcongr <;> linarith
  have hsq : (d - 2) ^ 2 ≤ (d - 2) / 1000 := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδsmall)]
  have hcube : 0 ≤ (d - 2) ^ 3 := pow_nonneg hδ _
  nlinarith

/-- The geometric tail estimate needed for the linear deficit bound.
The constants are uniform as the rough-frame error decreases. This statement
does not involve Li's count or a deficit. -/
private lemma packing_rough_star_cubic_tail :
    ∃ ε₀ A : ℝ, 0 < ε₀ ∧ 0 < A ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ Y : Finset E4, IsPacking (Y : Set E4) →
          ∀ p ∈ Y, ∀ O : E4 ≃ₗᵢ[ℝ] E4,
            IsFrame (Y : Set E4) p O ε →
            (∀ q ∈ Y, q ≠ p →
              (∃ r ∈ R, ‖q - p - O r‖ ≤ ε) ∨ √8 - ε ≤ ‖q - p‖) →
              (∑ q ∈ (Y.erase p).filter (fun q => 11 / 5 ≤ ‖q - p‖),
                cubicWeight ‖q - p‖) ≤
                A * (∑ q ∈ (Y.erase p).filter (fun q => ‖q - p‖ < 11 / 5),
                  (‖q - p‖ - 2)) ^ 3 := by
  classical
  obtain ⟨ε₁, C, hε₁, hC, hrig⟩ := star_rigidity_packing
  refine ⟨min ε₁ (1 / 1000), 256 * (3 * C) ^ 3, lt_min hε₁ (by norm_num), by positivity, ?_⟩
  intro ε hε hε₀ Y hY p hp O hframe hcover
  have he1 : ε ≤ ε₁ := hε₀.trans (min_le_left _ _)
  have he2 : ε ≤ 1 / 1000 := hε₀.trans (min_le_right _ _)
  have hs8 : √(8 : ℝ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hs8n : 0 ≤ √(8 : ℝ) := Real.sqrt_nonneg _
  have hs8lo : (2.82 : ℝ) ≤ √8 := by nlinarith
  have hs8hi : √(8 : ℝ) ≤ 2.83 := by nlinarith
  have hs2 : 2 * √(2 : ℝ) = √8 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ ‖x - y‖ := by
    intro x hx y hy hxy
    rw [← dist_eq_norm]
    exact hY hx hy hxy
  choose! q hq hqd using hframe
  have hlen : ∀ r ∈ R, |‖q r - p‖ - 2| ≤ ε := by
    intro r hr
    have h := abs_norm_sub_norm_le (q r - p) (O r)
    rw [O.norm_map, hr.2] at h
    exact h.trans (hqd r hr)
  have hqp : ∀ r ∈ R, q r ≠ p := by
    intro r hr heq
    have h := (abs_le.mp (hlen r hr)).1
    rw [heq, sub_self, norm_zero] at h
    linarith
  set S : Finset E4 := (Y.erase p).filter fun x => ‖x - p‖ < 11 / 5 with hS
  set t : ℝ := ∑ x ∈ S, (‖x - p‖ - 2) with ht
  have hterm : ∀ x ∈ S, 0 ≤ ‖x - p‖ - 2 := by
    intro x hx
    obtain ⟨hx1, hxY⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
    linarith [hsep x hxY p hp hx1]
  have ht0 : 0 ≤ t := Finset.sum_nonneg hterm
  have hqt : ∀ r ∈ R, ‖q r - p‖ ≤ 2 + t := by
    intro r hr
    have hmem : q r ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqp r hr, hq r hr⟩, ?_⟩
      linarith [(abs_le.mp (hlen r hr)).2]
    linarith [Finset.single_le_sum hterm hmem]
  let y : E4 → E4 := fun r => O.symm (q r - p)
  have hyn : ∀ r, ‖y r‖ = ‖q r - p‖ := fun r => O.symm.norm_map _
  obtain ⟨-, O', hO'⟩ := hrig y t
    (by
      intro r hr
      have h : y r - r = O.symm (q r - p - O r) := by
        rw [map_sub O.symm (q r - p) (O r), O.symm_apply_apply]
      rw [h, O.symm.norm_map]
      exact (hqd r hr).trans he1)
    (by
      intro r hr
      rw [hyn]
      exact ⟨hsep _ (hq r hr) _ hp (hqp r hr), hqt r hr⟩)
    (by
      intro r hr r' hr' hrr
      have h : y r - y r' = O.symm (q r - q r') := by
        rw [← map_sub O.symm, sub_sub_sub_cancel_right]
      rw [h, O.symm.norm_map]
      refine hsep _ (hq r hr) _ (hq r' hr') fun heq => ?_
      have h1 : ‖O r - O r'‖ ≤ ε + ε := by
        have h2 : O r - O r' = (q r' - p - O r') - (q r - p - O r) := by rw [heq]; abel
        rw [h2]
        exact (norm_sub_le _ _).trans (add_le_add (hqd r' hr') (hqd r hr))
      rw [← map_sub O, O.norm_map, hrr] at h1
      linarith)
  have hfar : ∀ x ∈ (Y.erase p).filter (fun x => 11 / 5 ≤ ‖x - p‖),
      cubicWeight ‖x - p‖ ≤ if ‖x - p‖ ≤ 3 then (3 * C * t) ^ 3 else 0 := by
    intro x hx
    obtain ⟨hx1, hxd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxp, hxY⟩ := Finset.mem_erase.mp hx1
    have hzero : √8 ≤ ‖x - p‖ → cubicWeight ‖x - p‖ = 0 := by
      intro h
      rw [cubicWeight, max_eq_left (by linarith)]
      norm_num
    have hpos : 0 ≤ (3 * C * t) ^ 3 := by positivity
    by_cases h8 : √8 ≤ ‖x - p‖
    · rw [hzero h8]
      split_ifs
      · exact hpos
      · exact le_rfl
    push Not at h8
    have hd8 : √8 - ε ≤ ‖x - p‖ := by
      rcases hcover x hxY hxp with ⟨r, hr, hxr⟩ | h
      · exfalso
        have h := abs_norm_sub_norm_le (x - p) (O r)
        rw [O.norm_map, hr.2] at h
        linarith [(abs_le.mp (h.trans hxr)).2]
      · exact h
    rw [if_pos (by linarith)]
    set d : ℝ := ‖x - p‖ with hd
    have hd0 : 0 < d := by linarith
    let v : E4 := O'.symm (O.symm (x - p))
    have hvn : ‖v‖ = d := by rw [O'.symm.norm_map, O.symm.norm_map]
    have hu : ‖(d⁻¹ : ℝ) • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd0), hvn, inv_mul_cancel₀ hd0.ne']
    obtain ⟨r, hr, hinner⟩ := lemma_2_2_covering_cosine_proof _ hu
    have hvr : √8 * d ≤ 2 * ⟪v, r⟫_ℝ := by
      have hinv : (1 : ℝ) / √2 = √8 / 4 := by
        rw [← hs2, div_eq_div_iff (by positivity) (by norm_num)]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [hinv, real_inner_smul_left, real_inner_smul_right] at hinner
      have h := mul_le_mul_of_nonneg_left hinner hd0.le
      have h2 : d * (d⁻¹ * (1 / 2 * ⟪v, r⟫_ℝ)) = 1 / 2 * ⟪v, r⟫_ℝ := by
        rw [← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
      rw [h2] at h
      linarith
    have hsq : ‖v - r‖ ^ 2 ≤ 4 - d * (√8 - d) := by
      rw [norm_sub_sq_real, hr.2, hvn]
      linarith
    have hxq : 2 ≤ ‖x - q r‖ := by
      refine hsep x hxY _ (hq r hr) fun heq => ?_
      have h := (abs_le.mp (hlen r hr)).2
      rw [← heq] at h
      linarith
    have htri : ‖x - q r‖ ≤ ‖v - r‖ + C * t := by
      have h1 : O.symm (x - q r) = O' (v - r) - (y r - O' r) := by
        have hv : O' v = O.symm (x - p) := O'.apply_symm_apply _
        have h0 : O.symm (x - q r) = O.symm (x - p) - O.symm (q r - p) := by
          rw [← map_sub O.symm, sub_sub_sub_cancel_right]
        rw [h0, map_sub O', hv]
        change _ = O.symm (x - p) - O' r - (O.symm (q r - p) - O' r)
        abel
      rw [← O.symm.norm_map, h1, ← O'.norm_map (v - r)]
      exact (norm_sub_le _ _).trans (by gcongr; exact hO' r hr)
    have hgap : √8 - d ≤ 2 * (C * t) := by
      have ha : 0 ≤ √8 - d := by linarith
      have hvr2 : ‖v - r‖ ≤ 2 - (√8 - d) / 2 := by
        refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
        nlinarith
      linarith
    have hCt : 0 ≤ C * t := mul_nonneg hC.le ht0
    rw [cubicWeight, max_eq_right (by linarith)]
    refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ 3
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc
    _ ≤ ∑ x ∈ (Y.erase p).filter (fun x => 11 / 5 ≤ ‖x - p‖),
        if ‖x - p‖ ≤ 3 then (3 * C * t) ^ 3 else 0 := Finset.sum_le_sum hfar
    _ = (((Y.erase p).filter (fun x => 11 / 5 ≤ ‖x - p‖)).filter fun x => ‖x - p‖ ≤ 3).card *
        (3 * C * t) ^ 3 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 256 * (3 * C * t) ^ 3 := by
      have h1 : (((Y.erase p).filter (fun x => 11 / 5 ≤ ‖x - p‖)).filter fun x => ‖x - p‖ ≤ 3) ⊆
          Y.filter fun x => ‖x - p‖ ≤ 3 := by
        intro x hx
        obtain ⟨hx1, hx3⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hx1).1, hx3⟩
      have h2 : ((Y.filter fun x => ‖x - p‖ ≤ 3).card : ℝ) ≤ (3 + 1) ^ 4 :=
        prop_3_3_packing_count_proof Y hsep p 3 (by norm_num)
      have h3 : ((((Y.erase p).filter (fun x => 11 / 5 ≤ ‖x - p‖)).filter
          fun x => ‖x - p‖ ≤ 3).card : ℝ) ≤ (Y.filter fun x => ‖x - p‖ ≤ 3).card := by
        exact_mod_cast Finset.card_le_card h1
      have hpos : 0 ≤ (3 * C * t) ^ 3 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hpos
    _ = 256 * (3 * C) ^ 3 * t ^ 3 := by ring

/-- The quantitative estimate, stated entirely in packing
coordinates. No rescaling or contact-identification conclusions remain here. -/
private lemma packing_contact_linear_deficit (hLi : LiLocalCount) :
    ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧
      ∀ Y : Finset E4, IsPacking (Y : Set E4) →
        ∀ p ∈ Y, 24 - cubicCount (Y : Set E4) p < τ →
          ∀ q ∈ Y, q ≠ p → ‖q - p‖ < 11 / 5 →
            ‖q - p‖ ≤ 2 + C * (24 - cubicCount (Y : Set E4) p) := by
  classical
  rcases packing_rough_star_cubic_tail with
    ⟨ε₀, A, hε₀, hA, htail⟩
  let e : ℝ := min ε₀ (min (1 / 1000) (1 / (24 * (A + 1))))
  have hden : 0 < 24 * (A + 1) := by positivity
  have he : 0 < e :=
    lt_min hε₀ (lt_min (by norm_num) (div_pos (by norm_num) hden))
  have he₀ : e ≤ ε₀ := min_le_left _ _
  have hecap : e ≤ 1 / 1000 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have heA : e ≤ 1 / (24 * (A + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  rcases star_of_small_deficit hLi e he with ⟨τ, hτ, hstar⟩
  refine ⟨τ, 1, hτ, by norm_num, ?_⟩
  intro Y hY p hp hw q hq hqp hqd
  rcases hstar Y hY p hp hw with ⟨O, hframe, hcover⟩
  have hroot : (14 / 5 : ℝ) ≤ √(8 : ℝ) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    have hn := Real.sqrt_nonneg (8 : ℝ)
    nlinarith
  have hpackdist :
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ ‖y - x‖ := by
    intro x hx y hy hxy
    calc
      2 ≤ dist x y := hY hx hy hxy
      _ = ‖y - x‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hnear :
      ∀ x ∈ fnbrs Y p, |‖x - p‖ - 2| ≤ e := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxY, hxp, hxd⟩
    rcases hcover x hxY hxp with hclose | hfar
    · rcases hclose with ⟨r, hr, hxr⟩
      calc
        _ = |‖x - p‖ - ‖O r‖| := by rw [O.norm_map, hr.2]
        _ ≤ ‖x - p - O r‖ := abs_norm_sub_norm_le _ _
        _ ≤ e := hxr
    · linarith
  have hcover' :
      ∀ x ∈ Y, x ≠ p →
        (∃ r ∈ R, ‖x - p - O r‖ ≤ e) ∨ 5 / 2 ≤ ‖x - p‖ := by
    intro x hx hxp
    rcases hcover x hx hxp with hclose | hfar
    · exact Or.inl hclose
    · exact Or.inr (by linarith)
  have hfncard : (fnbrs Y p).card = 24 := by
    apply rough_frame_card Y p hp e (by linarith) _ O hframe hcover'
    intro x hx y hy hxy
    have hd := hpackdist x hx y hy hxy
    linarith
  let S : Finset E4 :=
    (Y.erase p).filter (fun x => ‖x - p‖ < 11 / 5)
  let T : Finset E4 :=
    (Y.erase p).filter (fun x => 11 / 5 ≤ ‖x - p‖)
  have hS : S = fnbrs Y p := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxe, hxd⟩
      rcases Finset.mem_erase.mp hxe with ⟨hxp, hxY⟩
      refine Finset.mem_filter.mpr ⟨hxY, hxp, ?_⟩
      linarith
    · intro hx
      have hu := (abs_le.mp (hnear x hx)).2
      rcases Finset.mem_filter.mp hx with ⟨hxY, hxp, hxd⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hxp, hxY⟩, ?_⟩
      linarith
  have hScard : S.card = 24 := by rw [hS, hfncard]
  have hstrains :
      ∀ x ∈ S, 0 ≤ ‖x - p‖ - 2 ∧ ‖x - p‖ - 2 ≤ e := by
    intro x hx
    have hxfn : x ∈ fnbrs Y p := by rw [← hS]; exact hx
    have hu := (abs_le.mp (hnear x hxfn)).2
    rcases Finset.mem_filter.mp hx with ⟨hxe, hxd⟩
    rcases Finset.mem_erase.mp hxe with ⟨hxp, hxY⟩
    have hl := hpackdist p hp x hxY hxp.symm
    constructor <;> linarith
  let t : ℝ := ∑ x ∈ S, (‖x - p‖ - 2)
  have ht0 : 0 ≤ t := by
    apply Finset.sum_nonneg
    intro x hx
    exact (hstrains x hx).1
  have htbound : t ≤ 24 * e := by
    calc
      t ≤ ∑ x ∈ S, e := by
        apply Finset.sum_le_sum
        intro x hx
        exact (hstrains x hx).2
      _ = 24 * e := by simp [hScard]
  have heprod : e * (24 * (A + 1)) ≤ 1 :=
    (le_div_iff₀ hden).mp heA
  have hAt : A * t + t ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left htbound
      (show 0 ≤ A + 1 by linarith)
    nlinarith
  have ht1 : t ≤ 1 := by
    nlinarith [mul_nonneg hA.le ht0]
  have hAt1 : A * t ≤ 1 := by linarith
  have htail_absorb : A * t ^ 3 ≤ t := by
    have hs : t ^ 2 ≤ t := by
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    have hm := mul_le_mul_of_nonneg_right hAt1 (sq_nonneg t)
    nlinarith only [hs, hm]
  have htailbound :
      (∑ x ∈ T, cubicWeight ‖x - p‖) ≤ A * t ^ 3 :=
    htail e he he₀ Y hY p hp O hframe hcover
  have htailbound' :
      (∑ x ∈ T, cubicWeight ‖x - p‖) ≤ t :=
    htailbound.trans htail_absorb
  have hfirst :
      (∑ x ∈ S, cubicWeight ‖x - p‖) ≤ 24 - 2 * t := by
    calc
      _ ≤ ∑ x ∈ S, (1 - 2 * (‖x - p‖ - 2)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hs := hstrains x hx
        apply cubicWeight_upper_contact
        · linarith [hs.1]
        · linarith [hs.2]
      _ = 24 - 2 * t := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hScard]
        change (24 • (1 : ℝ)) - 2 * t = 24 - 2 * t
        norm_num
  have hsplit :
      (∑ x ∈ Y.erase p, cubicWeight ‖x - p‖) =
        (∑ x ∈ S, cubicWeight ‖x - p‖) +
          ∑ x ∈ T, cubicWeight ‖x - p‖ := by
    dsimp only [S, T]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hd : ‖x - p‖ < 11 / 5
    · have hn : ¬ 11 / 5 ≤ ‖x - p‖ := not_le.mpr hd
      simp [hd, hn]
    · have hn : 11 / 5 ≤ ‖x - p‖ := le_of_not_gt hd
      simp [hd, hn]
  have htdef : t ≤ 24 - cubicCount (Y : Set E4) p := by
    rw [cubicCount_finset_eq, hsplit]
    linarith
  have hqS : q ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqp, hq⟩, hqd⟩
  have hsingle : ‖q - p‖ - 2 ≤ t :=
    Finset.single_le_sum (f := fun x => ‖x - p‖ - 2) (fun x hx => (hstrains x hx).1) hqS
  linarith

/-- The pressure estimates: coarse stars in both scales, contact
identification, and the linear bound by the deficit. -/
private lemma steep_rough_stars
    (hLi : LiLocalCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ₀ η₀ C : ℝ,
      0 < τ₀ ∧ (0 < η₀ ∧ η₀ < 1 / 10) ∧ 0 < C ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ Z : Finset E4,
          (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) →
            ∀ p ∈ Z, deficit η Z p < τ₀ →
              (fnbrs Z p).card = 24 ∧
                (∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O ε) ∧
                (∃ O : E4 ≃ₗᵢ[ℝ] E4,
                  IsFrame
                    (Z.image (fun x : E4 => (1 + η) • x) : Set E4)
                    ((1 + η) • p) O ε) ∧
                contactNeighbors η Z p = fnbrs Z p ∧
                  (∀ q ∈ fnbrs Z p,
                    2 ≤ (1 + η) * ‖q - p‖ ∧
                      (1 + η) * ‖q - p‖ ≤ 2 + C * deficit η Z p) ∧
                    ∀ q ∈ Z, q ≠ p → q ∉ fnbrs Z p →
                      5 / 2 ≤ ‖q - p‖ := by
  classical
  rcases steep_coarse_stars hLi ε hε with
    ⟨τ₁, η₀, hτ₁, hη₀, hcoarse⟩
  rcases packing_contact_linear_deficit hLi with
    ⟨τ₂, C, hτ₂, hC, hlinear⟩
  refine ⟨min τ₁ τ₂, η₀, C, lt_min hτ₁ hτ₂, hη₀, hC, ?_⟩
  intro η hη hηle Z hZ p hp hw
  rcases hcoarse η hη hηle Z hZ p hp
      (lt_of_lt_of_le hw (min_le_left _ _)) with
    ⟨hcard, hframeZ, hframeY, hcontact, hgap⟩
  have ha : 0 < 1 + η := by linarith
  have hinj : Function.Injective (fun x : E4 => (1 + η) • x) :=
    positive_smul_injective ha
  have hscaled :
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y →
        2 ≤ (1 + η) * ‖y - x‖ := by
    intro x hx y hy hxy
    have hd := (div_le_iff₀ ha).mp (hZ x hx y hy hxy)
    nlinarith
  let Y : Finset E4 := Z.image (fun x : E4 => (1 + η) • x)
  have hYpack : IsPacking (Y : Set E4) :=
    scaled_isPacking (1 + η) ha Z hscaled
  have hpY : (1 + η) • p ∈ Y :=
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hdefeq :
      24 - cubicCount (Y : Set E4) ((1 + η) • p) =
        deficit η Z p :=
    (deficit_eq_scaled_cubicCount η ha Z p).symm
  have hdef₂ :
      24 - cubicCount (Y : Set E4) ((1 + η) • p) < τ₂ := by
    rw [hdefeq]
    exact lt_of_lt_of_le hw (min_le_right _ _)
  refine ⟨hcard, hframeZ, hframeY, hcontact, ?_, hgap⟩
  intro q hq
  have hqcontact : q ∈ contactNeighbors η Z p := by
    rw [hcontact]
    exact hq
  have hqshort := (Finset.mem_filter.mp hqcontact).2
  change (1 + η) * ‖q - p‖ < 11 / 5 at hqshort
  rcases Finset.mem_filter.mp hq with ⟨hqZ, hqp, hqd⟩
  have hqY : (1 + η) • q ∈ Y :=
    Finset.mem_image.mpr ⟨q, hqZ, rfl⟩
  have hne : (1 + η) • q ≠ (1 + η) • p := by
    intro heq
    exact hqp (hinj heq)
  have hnorm :
      ‖(1 + η) • q - (1 + η) • p‖ =
        (1 + η) * ‖q - p‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hu := hlinear Y hYpack ((1 + η) • p) hpY hdef₂
    ((1 + η) • q) hqY hne (by rw [hnorm]; exact hqshort)
  rw [hnorm, hdefeq] at hu
  exact ⟨hscaled p hp q hqZ hqp.symm, hu⟩

/-- The geometric and linear-strain parts of the pressure construction. -/
private lemma local_crystal_steep_geometry (hLi : LiLocalCount) :
    ∃ τ₀ η₀ h₀ C₀ C : ℝ,
      0 < τ₀ ∧ (0 < η₀ ∧ η₀ < 1 / 10) ∧ 0 < h₀ ∧ 0 < C₀ ∧ 0 < C ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ Z : Finset E4,
          (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) →
            LocalCrystal h₀ C₀ (Z : Set E4)
              {p | p ∈ Z ∧ deficit η Z p < τ₀} ∧
              LocalCrystal h₀ C₀
                ((fun x : E4 => (1 + η) • x) '' (Z : Set E4))
                ((fun x : E4 => (1 + η) • x) ''
                  {p | p ∈ Z ∧ deficit η Z p < τ₀}) ∧
                ∀ p ∈ Z, deficit η Z p < τ₀ →
                  contactNeighbors η Z p = fnbrs Z p ∧
                    (∀ q ∈ fnbrs Z p,
                      2 ≤ (1 + η) * ‖q - p‖ ∧
                        (1 + η) * ‖q - p‖ ≤ 2 + C * deficit η Z p) ∧
                      ∀ q ∈ Z, q ≠ p → q ∉ fnbrs Z p →
                        5 / 2 ≤ ‖q - p‖ := by
  classical
  rcases uniform_frame_constants with
    ⟨ε, h₀, C₀, hε, hh₀, hC₀, hframe⟩
  rcases steep_rough_stars hLi ε hε.1 with
    ⟨τ₀, η₀, C, hτ₀, hη₀, hC, hstars⟩
  refine ⟨τ₀, η₀, h₀, C₀, C, hτ₀, hη₀, hh₀, hC₀, hC, ?_⟩
  intro η hη hηle Z hZ
  have ha : 0 < 1 + η := by linarith
  have ha1 : 1 ≤ 1 + η := by linarith
  have hinj : Function.Injective (fun x : E4 => (1 + η) • x) :=
    positive_smul_injective ha
  have hηsmall : η < 1 / 10 := lt_of_le_of_lt hηle hη₀.2
  have hsep : (9 / 5 : ℝ) ≤ 2 / (1 + η) := by
    apply (le_div_iff₀ ha).mpr
    nlinarith
  have hmul :
      ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
        2 ≤ (1 + η) * ‖q - p‖ := by
    intro p hp q hq hpq
    have hd := (div_le_iff₀ ha).mp (hZ p hp q hq hpq)
    nlinarith
  have hdata := hstars η hη hηle Z hZ
  have hshort :
      ∀ p ∈ Z, deficit η Z p < τ₀ →
        ∀ q ∈ fnbrs Z p, (1 + η) * ‖q - p‖ < 12 / 5 := by
    intro p hp hw q hq
    have heq := (hdata p hp hw).2.2.2.1
    have hmem : q ∈ contactNeighbors η Z p := by
      rw [heq]
      exact hq
    have hlen := (Finset.mem_filter.mp hmem).2
    change (1 + η) * ‖q - p‖ < 11 / 5 at hlen
    linarith
  let G : Set E4 := {p | p ∈ Z ∧ deficit η Z p < τ₀}
  let Y : Finset E4 := Z.image (fun x : E4 => (1 + η) • x)
  have hY :
      (Y : Set E4) =
        (fun x : E4 => (1 + η) • x) '' (Z : Set E4) := by
    ext y
    simp [Y]
  have hLC : LocalCrystal h₀ C₀ (Z : Set E4) G := by
    refine
      { subset := ?_
        sep := ?_
        card := ?_
        frame := ?_ }
    · intro p hp
      exact hp.1
    · intro p hp q hq hpq
      exact hsep.trans (hZ p hp q hq hpq)
    · intro p hp
      rw [nbrs_coe_fnbrs, Set.ncard_coe_finset]
      exact (hdata p hp.1 hp.2).1
    · intro p hp h hh hhle hcalm
      exact hframe (Z : Set E4) G p hp.1 h hh hhle hcalm
        (hdata p hp.1 hp.2).2.1
  have hLCY :
      LocalCrystal h₀ C₀ (Y : Set E4)
        ((fun x : E4 => (1 + η) • x) '' G) := by
    refine
      { subset := ?_
        sep := ?_
        card := ?_
        frame := ?_ }
    · rintro y ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p, hp.1, rfl⟩
    · intro y hy z hz hyz
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := by
        intro heq
        exact hyz (congrArg (fun x : E4 => (1 + η) • x) heq)
      have hd := hmul p hp q hq hpq
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      linarith
    · rintro y ⟨p, hp, rfl⟩
      have hneigh :=
        fnbrs_scaled_eq (1 + η) ha1 Z p (hshort p hp.1 hp.2)
      rw [nbrs_coe_fnbrs, Set.ncard_coe_finset, hneigh]
      have hc :
          ((fnbrs Z p).image (fun x : E4 => (1 + η) • x)).card = 24 := by
        rw [Finset.card_image_of_injective _ hinj]
        exact (hdata p hp.1 hp.2).1
      exact hc
    · rintro y ⟨p, hp, rfl⟩ h hh hhle hcalm
      exact hframe (Y : Set E4)
        ((fun x : E4 => (1 + η) • x) '' G) ((1 + η) • p)
        (Finset.mem_image.mpr ⟨p, hp.1, rfl⟩) h hh hhle hcalm
        (hdata p hp.1 hp.2).2.2.1
  refine ⟨hLC, ?_, ?_⟩
  · rw [← hY]
    exact hLCY
  · intro p hp hw
    exact (hdata p hp hw).2.2.2

/-- Pressure track: in a `2/(1+η)`-separated finite set `Z` the sites with deficit less than `τ₀` form a local crystal, and so do
their images in the packing `Y = (1+η) Z`. The contacts of such a site `p` have length between `2` and `2 + C w_p` in `Y`. -/
theorem local_crystal_steep (hLi : LiLocalCount) : ∃ τ₀ η₀ h₀ C₀ C : ℝ, 0 < τ₀ ∧ (0 < η₀ ∧ η₀ < 1 / 10) ∧ 0 < h₀ ∧ 0 < C₀ ∧
    0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ Z : Finset E4, (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 / (1 + η) ≤ ‖q - p‖) →
      (∀ p ∈ Z, 0 ≤ deficit η Z p) ∧
        LocalCrystal h₀ C₀ (Z : Set E4) {p | p ∈ Z ∧ deficit η Z p < τ₀} ∧
          LocalCrystal h₀ C₀ ((fun x : E4 => (1 + η) • x) '' (Z : Set E4))
            ((fun x : E4 => (1 + η) • x) '' {p | p ∈ Z ∧ deficit η Z p < τ₀}) ∧
            ∀ p ∈ Z, deficit η Z p < τ₀ → contactNeighbors η Z p = fnbrs Z p ∧
              (∀ q ∈ fnbrs Z p, 2 ≤ (1 + η) * ‖q - p‖ ∧ (1 + η) * ‖q - p‖ ≤ 2 + C * deficit η Z p) ∧
                ∀ q ∈ Z, q ≠ p → q ∉ fnbrs Z p → 5 / 2 ≤ ‖q - p‖ := by
  rcases local_crystal_steep_geometry hLi with
    ⟨τ₀, η₀, h₀, C₀, C, hτ₀, hη₀, hh₀, hC₀, hC, hgeom⟩
  refine ⟨τ₀, η₀, h₀, C₀, C, hτ₀, hη₀, hh₀, hC₀, hC, ?_⟩
  intro η hη hηle Z hZ
  exact ⟨deficit_nonneg_of_separated hLi η hη Z hZ,
    hgeom η hη hηle Z hZ⟩

end D4Crystallization
