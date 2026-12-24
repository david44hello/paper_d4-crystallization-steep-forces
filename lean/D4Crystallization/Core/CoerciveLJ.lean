-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.FarLennardJones
public import D4Crystallization.Core.Produce
public import D4Crystallization.Core.CoerciveLJ_Energy
public import D4Crystallization.Paper.Statements

/-!
# The zero-pressure coercive inequality
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- A sufficiently separated configuration with a frame of error `1/10` has
no noncontact neighbor at distance less than `5/2`. -/
private lemma lj_gap_of_frame {δ : ℝ} {Z : Finset E4} {p : E4}
    (hδ : δ ≤ 1 / 100)
    (hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 2 - δ ≤ ‖y - x‖)
    (O : E4 ≃ₗᵢ[ℝ] E4)
    (hframe : IsFrame (Z : Set E4) p O (1 / 10)) :
    ∀ q ∈ Z, q ≠ p → q ∉ fnbrs Z p → 5 / 2 ≤ ‖q - p‖ := by
  intro q hq hqp hqn
  by_contra hgap
  have hqupper : ‖q - p‖ < 5 / 2 := lt_of_not_ge hgap
  have hqfar : (12 / 5 : ℝ) ≤ ‖q - p‖ := by
    by_contra h
    apply hqn
    exact Finset.mem_filter.mpr ⟨hq, hqp, lt_of_not_ge h⟩
  let w : E4 := O.symm (q - p)
  have hwnorm : ‖w‖ = ‖q - p‖ := O.symm.norm_map _
  have hwlower : (12 / 5 : ℝ) ≤ ‖w‖ := by
    rw [hwnorm]
    exact hqfar
  have hwupper : ‖w‖ < 5 / 2 := by
    rw [hwnorm]
    exact hqupper
  have hwpos : 0 < ‖w‖ := by
    linarith only [hwlower]
  have hunit : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos)]
    exact inv_mul_cancel₀ hwpos.ne'
  obtain ⟨r, hr, hcos⟩ :=
    lemma_2_2_covering_cosine_proof ((‖w‖⁻¹ : ℝ) • w) hunit
  have hrnorm : ‖r‖ = 2 := hr.2
  have hsqrtpos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt : √(2 : ℝ) ≤ 10 / 7 := by
    by_contra h
    have ht : (10 / 7 : ℝ) < √2 := lt_of_not_ge h
    have hprod : 0 ≤ (√(2 : ℝ) - 10 / 7) * (√2 + 10 / 7) :=
      mul_nonneg (by linarith only [ht]) (by positivity)
    nlinarith only [hprod, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrecip : (7 / 10 : ℝ) ≤ 1 / √2 := by
    apply (le_div_iff₀ hsqrtpos).2
    nlinarith only [hsqrt]
  have hweak :
      (7 / 10 : ℝ) ≤ ‖w‖⁻¹ * ((1 / 2 : ℝ) * inner ℝ w r) := by
    calc
      (7 / 10 : ℝ) ≤
          inner ℝ ((‖w‖⁻¹ : ℝ) • w) ((1 / 2 : ℝ) • r) :=
        hrecip.trans hcos
      _ = ‖w‖⁻¹ * ((1 / 2 : ℝ) * inner ℝ w r) := by
        simp [inner_smul_left, inner_smul_right]
        ring
  have hcancel :
      ‖w‖ * (‖w‖⁻¹ * ((1 / 2 : ℝ) * inner ℝ w r)) =
        (1 / 2 : ℝ) * inner ℝ w r := by
    rw [← mul_assoc, mul_inv_cancel₀ hwpos.ne', one_mul]
  have hinner : (7 / 5 : ℝ) * ‖w‖ ≤ inner ℝ w r := by
    have hm := mul_le_mul_of_nonneg_left hweak hwpos.le
    rw [hcancel] at hm
    linarith only [hm]
  have hinterval :
      (‖w‖ - 12 / 5) * (‖w‖ - 5 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hwlower) (sub_nonpos.mpr hwupper.le)
  have hsq := norm_sub_sq_real w r
  rw [hrnorm] at hsq
  have hsymm : inner ℝ r w = inner ℝ w r := (real_inner_comm r w).symm
  have hshortsq : ‖w - r‖ ^ 2 ≤ (13 / 4 : ℝ) := by
    nlinarith only [hsq, hinner, hinterval, hwupper, hsymm]
  have hnear : ‖w - r‖ < 37 / 20 := by
    by_contra h
    have ht : (37 / 20 : ℝ) ≤ ‖w - r‖ := le_of_not_gt h
    have hprod :
        0 ≤ (‖w - r‖ - 37 / 20) * (‖w - r‖ + 37 / 20) :=
      mul_nonneg (sub_nonneg.mpr ht) (by positivity)
    nlinarith only [hshortsq, hprod]
  obtain ⟨x, hx, hxclose⟩ := hframe r hr
  have hOr : ‖O r‖ = 2 := (O.norm_map r).trans hrnorm
  have hxnorm : ‖x - p‖ ≤ (21 / 10 : ℝ) := by
    calc
      ‖x - p‖ = ‖(x - p - O r) + O r‖ := by
        congr 1
        abel
      _ ≤ ‖x - p - O r‖ + ‖O r‖ := norm_add_le _ _
      _ ≤ 21 / 10 := by
        rw [hOr]
        linarith only [hxclose]
  have hxq : x ≠ q := by
    intro h
    subst x
    linarith only [hxnorm, hqfar]
  have hsepqx : 2 - δ ≤ ‖q - x‖ := hsep x hx q hq hxq
  have hdist : ‖q - p - O r‖ = ‖w - r‖ := by
    calc
      ‖q - p - O r‖ = ‖O (w - r)‖ := by
        congr 1
        simp [w, map_sub]
      _ = ‖w - r‖ := O.norm_map _
  have hcloseqx : ‖q - x‖ ≤ ‖w - r‖ + 1 / 10 := by
    calc
      ‖q - x‖ = ‖(q - p - O r) - (x - p - O r)‖ := by
        congr 1
        abel
      _ ≤ ‖q - p - O r‖ + ‖x - p - O r‖ := norm_sub_le _ _
      _ ≤ ‖w - r‖ + 1 / 10 := by
        rw [hdist]
        linarith only [hxclose]
  linarith only [hsepqx, hcloseqx, hnear, hδ]

/-- Pruning, then the energy of the separated set. The choice of `G` comes from the local crystal and is not part of this lemma. -/
private lemma lj_energy_reduction (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ ∧ δ < 1 / 10) : ∃ c s₁ : ℝ, 0 < c ∧ 4 < s₁ ∧
    ∀ s : ℝ, s₁ ≤ s → ∀ X : Finset E4, ∃ Z : Finset E4, Z ⊆ X ∧ (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 - δ ≤ ‖q - p‖) ∧
      ∀ G : Finset E4, G = Z.filter (fun p => (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card = 24) →
        (∀ p ∈ Z, (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card ≤ 24) → ShellData C Z G →
          (∀ p ∈ G, ∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) →
            X.card * ljEnergy s + c * ((X \ Z).card + (Z \ G).card + strainSq Z G) ≤ pairEnergy (ljW s) X := by
  obtain ⟨c, s₁, hc, hs₁, henergy⟩ := separated_energy_lj C δ hC hδ
  obtain ⟨s₂, hs₂, hprune⟩ := prune_lj δ hδ
  refine ⟨min 1 c, max s₁ s₂, lt_min one_pos hc, hs₁.trans_le (le_max_left _ _), ?_⟩
  intro s hs X
  have hs4 : 4 < s := hs₁.trans_le ((le_max_left _ _).trans hs)
  obtain ⟨Z, hZX, hsep, hpr⟩ := hprune s ((le_max_right _ _).trans hs) X
  refine ⟨Z, hZX, hsep, fun G hG hcount S hcon => ?_⟩
  have h1 := henergy s ((le_max_left _ _).trans hs) Z G hsep hG hcount S hcon
  have h2 : (X.card : ℝ) = (X \ Z).card + Z.card := by exact_mod_cast (Finset.card_sdiff_add_card_eq_card hZX).symm
  have h3 : ((X \ Z).card : ℝ) * ljEnergy s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (lj_energy_neg hs4).le
  have h4 : min 1 c * ((X \ Z).card : ℝ) ≤ 1 * (X \ Z).card := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have h5 : min 1 c * errorF Z G ≤ c * errorF Z G := mul_le_mul_of_nonneg_right (min_le_right _ _) (errorF_nonneg Z G)
  rw [errorF] at h1 h5
  rw [h2]
  linarith

/-- (7.7) in the coordinates in which the lattice is `H`: after pruning to a `(2-δ)`-separated subset `Z` the energy excess pays for every
pruned point, every site without a full star, and the squared strains. -/
theorem coercive_lj (hLi : LiLocalCount) : ∃ δ c h₀ C₀ s₁ : ℝ, (0 < δ ∧ δ < 1 / 10) ∧ 0 < c ∧ 0 < h₀ ∧ 0 < C₀ ∧ 4 < s₁ ∧
    ∀ s : ℝ, s₁ ≤ s → ∀ X : Finset E4, ∃ Z G : Finset E4, Z ⊆ X ∧ G ⊆ Z ∧
      (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 - δ ≤ ‖q - p‖) ∧ LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4) ∧
      (∀ p ∈ G, (∀ q ∈ Z, q ≠ p → q ∉ fnbrs Z p → 5 / 2 ≤ ‖q - p‖) ∧
        ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O (1 / 10)) ∧
      X.card * ljEnergy s + c * ((X \ Z).card + (Z \ G).card + strainSq Z G) ≤ pairEnergy (ljW s) X := by
  obtain ⟨δ₀, h₀, C₀, hδ₀, hh₀, hC₀, hlocal⟩ := local_crystal_lj hLi
  let δ : ℝ := min δ₀ (1 / 100)
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have hδsmall : δ ≤ 1 / 100 := min_le_right _ _
  have hδpos : 0 < δ := lt_min hδ₀.1 (by norm_num)
  have hδ : 0 < δ ∧ δ < 1 / 10 :=
    ⟨hδpos, lt_of_le_of_lt hδle hδ₀.2⟩
  obtain ⟨C, hC, hdata⟩ := shell_data h₀ C₀ hh₀ hC₀
  obtain ⟨c, s₁, hc, hs₁, hreduce⟩ := lj_energy_reduction C δ hC hδ
  refine ⟨δ, c, h₀, C₀, s₁, hδ, hc, hh₀, hC₀, hs₁, ?_⟩
  intro s hs X
  obtain ⟨Z, hZX, hsep, henergy⟩ := hreduce s hs X
  let G : Finset E4 := Z.filter fun p =>
    (Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ).card = 24
  have hGZ : G ⊆ Z := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  obtain ⟨hcount, hcrystal⟩ := hlocal δ hδ.1 hδle Z hsep
  obtain ⟨hLC, hgood⟩ := hcrystal G rfl
  obtain ⟨data⟩ := hdata Z G hLC
  refine ⟨Z, G, hZX, hGZ, hsep, hLC, ?_, ?_⟩
  · intro p hp
    obtain ⟨O, hO⟩ := (hgood p hp).2
    exact ⟨lj_gap_of_frame hδsmall hsep O hO, ⟨O, hO⟩⟩
  · exact henergy G rfl hcount data (fun p hp => (hgood p hp).1)

end D4Crystallization
