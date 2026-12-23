-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.LocalCrystal
public import D4Crystallization.Proofs.Interface

/-!
# Counting tools for the shell sums

A change of the starting point in a finite sum, the number of separated points in a ball, and the sites that are
regular at a given scale.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- If `Φ` maps `A` injectively into `U ⊇ A` and `K a = F (Φ a)` whenever `Φ a` is in `A`, the sums of `K` and `F` over `A`
differ by at most twice the number of points of `U ∖ A`. -/
theorem sum_shift {S : Type*} [DecidableEq S] (A U : Finset S) (Φ : S → S) (hinj : Set.InjOn Φ (A : Set S))
    (hmap : ∀ a ∈ A, Φ a ∈ U) (F K : S → ℝ) (hF : ∀ a ∈ A, |F a| ≤ 1) (hK : ∀ a ∈ A, |K a| ≤ 1)
    (heq : ∀ a ∈ A, Φ a ∈ A → K a = F (Φ a)) :
    |∑ a ∈ A, K a - ∑ a ∈ A, F a| ≤ 2 * ((U \ A).card : ℝ) := by
  set A1 := A.filter fun a => Φ a ∈ A with hA1
  set A2 := A.filter fun a => ¬ Φ a ∈ A with hA2
  have hA1s : A1 ⊆ A := Finset.filter_subset _ _
  set B := A1.image Φ with hB
  have hBA : B ⊆ A := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact (Finset.mem_filter.1 ha).2
  have hinj1 : Set.InjOn Φ (A1 : Set S) := hinj.mono (by exact_mod_cast hA1s)
  have hcardB : B.card = A1.card := Finset.card_image_of_injOn hinj1
  have hsplit : A1.card + A2.card = A.card := Finset.card_filter_add_card_filter_not _
  have h2 : A2.card ≤ (U \ A).card := by
    refine Finset.card_le_card_of_injOn Φ ?_ (hinj.mono (by exact_mod_cast Finset.filter_subset _ _))
    intro a ha
    have ha' := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hmap a ha'.1, ha'.2⟩)
  have h3 : (A \ B).card = A2.card := by
    have := Finset.card_sdiff_add_card_eq_card hBA
    omega
  have hKs : ∑ a ∈ A, K a = ∑ a ∈ A1, K a + ∑ a ∈ A2, K a := (Finset.sum_filter_add_sum_filter_not A _ K).symm
  have hFs : ∑ a ∈ A, F a = ∑ a ∈ A \ B, F a + ∑ a ∈ B, F a := (Finset.sum_sdiff hBA).symm
  have hBs : ∑ a ∈ B, F a = ∑ a ∈ A1, K a := by
    rw [hB, Finset.sum_image hinj1]
    exact Finset.sum_congr rfl fun a ha => (heq a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).symm
  have hb1 : |∑ a ∈ A2, K a| ≤ (U \ A).card := by
    calc |∑ a ∈ A2, K a| ≤ ∑ a ∈ A2, |K a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ A2, (1 : ℝ) := Finset.sum_le_sum fun a ha => hK a (Finset.mem_filter.1 ha).1
      _ = A2.card := by simp
      _ ≤ (U \ A).card := by exact_mod_cast h2
  have hb2 : |∑ a ∈ A \ B, F a| ≤ (U \ A).card := by
    calc |∑ a ∈ A \ B, F a| ≤ ∑ a ∈ A \ B, |F a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ A \ B, (1 : ℝ) := Finset.sum_le_sum fun a ha => hF a (Finset.mem_sdiff.1 ha).1
      _ = (A \ B).card := by simp
      _ ≤ (U \ A).card := by rw [h3]; exact_mod_cast h2
  rw [hKs, hFs, hBs]
  rw [abs_le] at hb1 hb2 ⊢
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]

/-- A ball of radius `r` holds at most `(10 r / 9 + 1)⁴` points of a set with distances at least `9/5`. -/
theorem card_ball_le (Z : Finset E4) (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) (y : E4) (r : ℝ) (hr : 0 ≤ r) :
    ((Z.filter fun q => ‖q - y‖ ≤ r).card : ℝ) ≤ (10 / 9 * r + 1) ^ 4 := by
  have hinj : Function.Injective fun x : E4 => (10 / 9 : ℝ) • x := smul_right_injective E4 (by norm_num)
  have hdiff : ∀ a b : E4, ‖(10 / 9 : ℝ) • a - (10 / 9 : ℝ) • b‖ = 10 / 9 * ‖a - b‖ := by
    intro a b
    rw [← smul_sub, norm_smul]
    norm_num
  have h := prop_3_3_packing_count_proof (Z.image fun x : E4 => (10 / 9 : ℝ) • x) (by
    intro a ha b hb hne
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    have hne' : b' ≠ a' := fun h => hne (by rw [h])
    have := hsep b' hb' a' ha' hne'
    rw [hdiff]
    linarith) ((10 / 9 : ℝ) • y) (10 / 9 * r) (by positivity)
  refine le_trans ?_ h
  have hsub : (Z.filter fun q => ‖q - y‖ ≤ r).image (fun x : E4 => (10 / 9 : ℝ) • x) ⊆
      (Z.image fun x : E4 => (10 / 9 : ℝ) • x).filter fun q => ‖q - (10 / 9 : ℝ) • y‖ ≤ 10 / 9 * r := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    have ha'' := Finset.mem_filter.1 ha'
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ha''.1, ?_⟩
    rw [hdiff]
    linarith [ha''.2]
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at this
  exact_mod_cast this

/-- The sum of the squared strains of the contacts that start at `x`. -/
def strainAt (Z : Finset E4) (x : E4) : ℝ := ∑ q ∈ fnbrs Z x, (‖q - x‖ - 2) ^ 2

/-- The sum of the squared strains of the contacts that start at a site of `G` within `r` of `p`. -/
def localSq (Z G : Finset E4) (r : ℝ) (p : E4) : ℝ := ∑ x ∈ G.filter (fun x => ‖x - p‖ ≤ r), strainAt Z x

theorem strainAt_nonneg (Z : Finset E4) (x : E4) : 0 ≤ strainAt Z x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem localSq_nonneg (Z G : Finset E4) (r : ℝ) (p : E4) : 0 ≤ localSq Z G r p :=
  Finset.sum_nonneg fun x _ => strainAt_nonneg Z x

theorem strainSq_eq (Z G : Finset E4) : strainSq Z G = ∑ x ∈ G, strainAt Z x := rfl

theorem strainSq_nonneg (Z G : Finset E4) : 0 ≤ strainSq Z G := by
  rw [strainSq_eq]
  exact Finset.sum_nonneg fun x _ => strainAt_nonneg Z x

theorem errorF_nonneg (Z G : Finset E4) : 0 ≤ errorF Z G := add_nonneg (Nat.cast_nonneg _) (strainSq_nonneg Z G)

theorem localSq_mono (Z G : Finset E4) (r r' : ℝ) (p p' : E4) (h : r + ‖p - p'‖ ≤ r') :
    localSq Z G r p ≤ localSq Z G r' p' := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => strainAt_nonneg Z x
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  calc ‖x - p'‖ = ‖(x - p) + (p - p')‖ := by congr 1; abel
    _ ≤ ‖x - p‖ + ‖p - p'‖ := norm_add_le _ _
    _ ≤ r' := by linarith [hx.2]

theorem sum_localSq_le (Z G : Finset E4) (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) (r : ℝ) (hr : 0 ≤ r) :
    ∑ p ∈ Z, localSq Z G r p ≤ (10 / 9 * r + 1) ^ 4 * strainSq Z G := by
  have h1 : ∑ p ∈ Z, localSq Z G r p = ∑ x ∈ G, ∑ p ∈ Z.filter (fun p => ‖p - x‖ ≤ r), strainAt Z x := by
    simp only [localSq, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    rw [norm_sub_rev]
  rw [h1, strainSq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_ball_le Z hsep x r hr) (strainAt_nonneg Z x)

/-- The sites that are regular at the scale `l`: all sites within `10 l + 10` are in `G`, and the squared strains there
add up to at most `ρ² / l⁶`. -/
def regSet (Z G : Finset E4) (ρ l : ℝ) : Finset E4 :=
  Z.filter fun p => (∀ x ∈ Z, ‖x - p‖ ≤ 10 * l + 10 → x ∈ G) ∧ localSq Z G (10 * l + 10) p ≤ (ρ / l ^ 3) ^ 2

theorem regSet_subset (Z G : Finset E4) (ρ l : ℝ) (hl : 2 ≤ l) : regSet Z G ρ l ⊆ G := by
  intro p hp
  have hp' := Finset.mem_filter.1 hp
  exact hp'.2.1 p hp'.1 (by simp only [sub_self, norm_zero]; linarith)

theorem regSet_anti (Z G : Finset E4) (ρ l l' : ℝ) (hρ : 0 < ρ) (hl : 2 ≤ l) (h : l ≤ l') : regSet Z G ρ l' ⊆ regSet Z G ρ l := by
  intro p hp
  have hp' := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨hp'.1, fun x hx hd => hp'.2.1 x hx (by linarith), ?_⟩
  have h1 : localSq Z G (10 * l + 10) p ≤ localSq Z G (10 * l' + 10) p := localSq_mono Z G _ _ p p (by simp; linarith)
  have hl0 : 0 < l := by linarith
  have hl0' : 0 < l' := by linarith
  have h2 : ρ / l' ^ 3 ≤ ρ / l ^ 3 := by gcongr
  have h3 : (ρ / l' ^ 3) ^ 2 ≤ (ρ / l ^ 3) ^ 2 := by
    have : 0 ≤ ρ / l' ^ 3 := by positivity
    gcongr
  linarith [hp'.2.2]

/-- The strains in a ball are at most the square root of the local sum. -/
theorem calm_of_localSq (Z G : Finset E4) (r : ℝ) (p : E4) (hG : ∀ x ∈ Z, ‖x - p‖ ≤ r → x ∈ G) :
    CalmBall (Z : Set E4) (G : Set E4) p r (√(localSq Z G r p)) := by
  intro x hx hd
  have hxG := hG x hx hd
  refine ⟨hxG, fun q hq => ?_⟩
  have hqf : q ∈ fnbrs Z x := Finset.mem_filter.2 ⟨hq.1, hq.2⟩
  have h1 : (‖q - x‖ - 2) ^ 2 ≤ strainAt Z x :=
    Finset.single_le_sum (f := fun q => (‖q - x‖ - 2) ^ 2) (fun _ _ => sq_nonneg _) hqf
  have h2 : strainAt Z x ≤ localSq Z G r p :=
    Finset.single_le_sum (f := fun x => strainAt Z x) (fun x _ => strainAt_nonneg Z x) (Finset.mem_filter.2 ⟨hxG, hd⟩)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h1.trans h2)

/-- The strains around a regular site are at most the square root of the local sum. -/
theorem regSet_calm (Z G : Finset E4) (ρ l : ℝ) (p : E4) (hp : p ∈ regSet Z G ρ l) :
    CalmBall (Z : Set E4) (G : Set E4) p (10 * l + 10) (√(localSq Z G (10 * l + 10) p)) :=
  calm_of_localSq Z G _ p (Finset.mem_filter.1 hp).2.1

theorem regSet_small (Z G : Finset E4) (ρ l : ℝ) (hρ : 0 < ρ) (hl : 2 ≤ l) (p : E4) (hp : p ∈ regSet Z G ρ l) :
    √(localSq Z G (10 * l + 10) p) ≤ ρ / l ^ 3 := by
  have hp' := Finset.mem_filter.1 hp
  have : 0 ≤ ρ / l ^ 3 := by positivity
  exact Real.sqrt_le_iff.2 ⟨this, hp'.2.2⟩

theorem ball_poly (l : ℝ) (hl : 2 ≤ l) : (10 / 9 * (10 * l + 10) + 1) ^ 4 ≤ 18 ^ 4 * l ^ 4 := by
  rw [← mul_pow]
  have h0 : 0 ≤ 10 / 9 * (10 * l + 10) + 1 := by linarith
  have h1 : 10 / 9 * (10 * l + 10) + 1 ≤ 18 * l := by linarith
  gcongr

theorem sum_regSet_le (Z G : Finset E4) (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) (ρ l : ℝ) (hl : 2 ≤ l) :
    ∑ p ∈ regSet Z G ρ l, √(localSq Z G (10 * l + 10) p) ^ 2 ≤ 18 ^ 4 * l ^ 4 * strainSq Z G := by
  calc ∑ p ∈ regSet Z G ρ l, √(localSq Z G (10 * l + 10) p) ^ 2
      = ∑ p ∈ regSet Z G ρ l, localSq Z G (10 * l + 10) p :=
        Finset.sum_congr rfl fun p _ => Real.sq_sqrt (localSq_nonneg Z G _ p)
    _ ≤ ∑ p ∈ Z, localSq Z G (10 * l + 10) p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => localSq_nonneg Z G _ p
    _ ≤ (10 / 9 * (10 * l + 10) + 1) ^ 4 * strainSq Z G := sum_localSq_le Z G hsep _ (by linarith)
    _ ≤ 18 ^ 4 * l ^ 4 * strainSq Z G := mul_le_mul_of_nonneg_right (ball_poly l hl) (strainSq_nonneg Z G)

/-- The number of sites that are not regular at the scale `l`. -/
theorem card_not_regSet (Z G : Finset E4) (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) (ρ l : ℝ) (hρ : 0 < ρ)
    (hl : 2 ≤ l) : ((Z \ regSet Z G ρ l).card : ℝ) ≤ 18 ^ 4 * (1 + 1 / ρ ^ 2) * l ^ 10 * errorF Z G := by
  set r := 10 * l + 10 with hr
  have hr0 : 0 ≤ r := by linarith
  set t := (ρ / l ^ 3) ^ 2 with ht
  have ht0 : 0 < t := by positivity
  set B1 := (Z \ G).biUnion fun x => Z.filter fun p => ‖p - x‖ ≤ r with hB1
  set B2 := Z.filter fun p => t < localSq Z G r p with hB2
  have hsub : Z \ regSet Z G ρ l ⊆ B1 ∪ B2 := by
    intro p hp
    obtain ⟨hpZ, hpn⟩ := Finset.mem_sdiff.1 hp
    by_cases h1 : ∀ x ∈ Z, ‖x - p‖ ≤ r → x ∈ G
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpZ, ?_⟩)
      by_contra h2
      exact hpn (Finset.mem_filter.2 ⟨hpZ, h1, not_lt.1 h2⟩)
    · push Not at h1
      obtain ⟨x, hx, hd, hxG⟩ := h1
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_sdiff.2 ⟨hx, hxG⟩, Finset.mem_filter.2 ⟨hpZ, ?_⟩⟩)
      rwa [norm_sub_rev]
  have hb1 : (B1.card : ℝ) ≤ 18 ^ 4 * l ^ 4 * (Z \ G).card := by
    calc (B1.card : ℝ) ≤ ∑ x ∈ Z \ G, ((Z.filter fun p => ‖p - x‖ ≤ r).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ Z \ G, 18 ^ 4 * l ^ 4 := Finset.sum_le_sum fun x _ => (card_ball_le Z hsep x r hr0).trans (ball_poly l hl)
      _ = 18 ^ 4 * l ^ 4 * (Z \ G).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hb2 : (B2.card : ℝ) * t ≤ 18 ^ 4 * l ^ 4 * strainSq Z G := by
    calc (B2.card : ℝ) * t = ∑ _p ∈ B2, t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B2, localSq Z G r p := Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2.le
      _ ≤ ∑ p ∈ Z, localSq Z G r p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => localSq_nonneg Z G _ p
      _ ≤ (10 / 9 * r + 1) ^ 4 * strainSq Z G := sum_localSq_le Z G hsep _ hr0
      _ ≤ 18 ^ 4 * l ^ 4 * strainSq Z G := mul_le_mul_of_nonneg_right (ball_poly l hl) (strainSq_nonneg Z G)
  have hb2' : (B2.card : ℝ) ≤ 18 ^ 4 * l ^ 10 * (1 / ρ ^ 2) * strainSq Z G := by
    have h1 : (B2.card : ℝ) ≤ 18 ^ 4 * l ^ 4 * strainSq Z G / t := (le_div_iff₀ ht0).2 hb2
    refine h1.trans (le_of_eq ?_)
    have hl0 : l ≠ 0 := by positivity
    rw [ht]
    field_simp
  have hl1 : l ^ 4 ≤ l ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc : ((Z \ regSet Z G ρ l).card : ℝ) ≤ B1.card + B2.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hm0 : (0 : ℝ) ≤ (Z \ G).card := Nat.cast_nonneg _
  have hq0 := strainSq_nonneg Z G
  have h5 : 18 ^ 4 * l ^ 4 * ((Z \ G).card : ℝ) ≤ 18 ^ 4 * l ^ 10 * (Z \ G).card := by gcongr
  have h6 : 0 ≤ 18 ^ 4 * l ^ 10 * (1 / ρ ^ 2) * ((Z \ G).card : ℝ) := by positivity
  have h7 : 0 ≤ 18 ^ 4 * l ^ 10 * strainSq Z G := by positivity
  calc ((Z \ regSet Z G ρ l).card : ℝ) ≤ 18 ^ 4 * l ^ 10 * (Z \ G).card + 18 ^ 4 * l ^ 10 * (1 / ρ ^ 2) * strainSq Z G := by linarith
    _ ≤ 18 ^ 4 * (1 + 1 / ρ ^ 2) * l ^ 10 * errorF Z G := by
      rw [errorF]
      nlinarith [h6, h7]

end D4Crystallization
