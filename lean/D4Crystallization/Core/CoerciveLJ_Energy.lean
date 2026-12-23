-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.FarLennardJones
public import D4Crystallization.Core.CoerciveLJ_Prune
public import D4Crystallization.Proofs.LJContact

/-!
# The energy of a separated set for the Lennard–Jones potential

Contacts and distant pairs together: the energy of the lattice, and a positive multiple of the error quantity `F`.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-! ## The lattice identities, split at the first shell -/

theorem lj_summable {s : ℝ} (hs : 4 < s) : Summable fun v : Hnz => ljW s ‖(v : E4)‖ := by
  obtain ⟨h1, -, -, -⟩ := sec7_lj_params_proof s hs
  obtain ⟨h2, -, -, -⟩ := sec7_lj_params_proof (2 * s) (by linarith)
  refine ((h2.mul_left (ljAlpha s ^ 2)).sub (h1.mul_left (2 * ljAlpha s))).congr fun v => ?_
  have hr : 0 < ‖(v : E4)‖ := norm_pos_iff.2 v.2.2
  have h3 : (2 / ‖(v : E4)‖) ^ (2 * s) = ((2 / ‖(v : E4)‖) ^ s) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [lj_formula hs hr, h3]
  ring

/-- The energy of the lattice: the 24 roots and the distant shells. -/
theorem lj_energy_split {s : ℝ} (hs : 4 < s) : ljEnergy s = 24 * ljW s 2 + ∑' v : Hfar, ljW s ‖(v : E4)‖ := by
  obtain ⟨-, -, -, h⟩ := sec7_lj_params_proof s hs
  have h1 := (h (ljScale s) (ljScale_facts hs).1).2.2 rfl
  rw [← tsum_shell_split (ljW s) (lj_summable hs), ← h1]
  rfl

/-- The linear coefficient vanishes. -/
theorem lj_virial_split {s : ℝ} (hs : 4 < s) : deriv (ljW s) 2 + 1 / 48 * ∑' v : Hfar, ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ = 0 := by
  have h1 := tsum_shell_split (fun r => r * deriv (ljW s) r) (eq_7_2_lj_virial_summable_proof s hs)
  have h2 := eq_7_2_lj_virial_proof s hs
  have h3 := h2.1.trans h2.2
  rw [h3] at h1
  linarith

theorem lj_energy_neg {s : ℝ} (hs : 4 < s) : ljEnergy s < 0 := by
  obtain ⟨-, hA1, hA2, -⟩ := sec7_lj_params_proof s hs
  rw [ljEnergy]
  exact neg_neg_of_pos (by positivity)

/-! ## Contacts -/

/-- The points of `Z` within `2 + δ` of `p`. -/
def closeTo (δ : ℝ) (Z : Finset E4) (p : E4) : Finset E4 := Z.filter fun q => q ≠ p ∧ ‖q - p‖ ≤ 2 + δ

theorem closeTo_eq_fnbrs {δ : ℝ} (hδ : δ < 1 / 10) {Z : Finset E4} {p : E4} (hcon : ∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) :
    closeTo δ Z p = fnbrs Z p := by
  ext q
  constructor
  · intro hq
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2 ⟨h1, h2, by linarith⟩
  · intro hq
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2 ⟨h1, h2, hcon q hq⟩

/-- A full star: the second order lower bound for its 24 contacts. -/
theorem full_star_lj {δ c₀ s : ℝ} (hδ : 0 < δ ∧ δ < 1 / 10) {Z : Finset E4} {p : E4} (hp : p ∈ Z)
    (hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 2 - δ ≤ ‖y - x‖) (hcon : ∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) (hcard : (closeTo δ Z p).card = 24)
    (hcontact : ∀ u : ℝ, |u| ≤ δ → ljW s 2 + deriv (ljW s) 2 * u + c₀ * u ^ 2 ≤ ljW s (2 + u)) :
    24 * ljW s 2 + deriv (ljW s) 2 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) + c₀ * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2 ≤
      ∑ q ∈ closeTo δ Z p, ljW s ‖q - p‖ := by
  have heq := closeTo_eq_fnbrs hδ.2 hcon
  rw [heq] at hcard ⊢
  have h1 : ∑ _q ∈ fnbrs Z p, ljW s 2 = 24 * ljW s 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
  rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨h2, h3, -⟩ := Finset.mem_filter.1 hq
  have h4 := hcontact (‖q - p‖ - 2) (abs_le.2 ⟨by linarith [hsep p hp q h2 h3.symm], by linarith [hcon q hq]⟩)
  rwa [add_sub_cancel] at h4

/-- A site with at most 23 contacts loses at least half a unit. -/
theorem defect_star_lj {δ s : ℝ} (hs : 4 < s) (hα : |ljAlpha s - 1| ≤ 1 / 10) {Z : Finset E4} {p : E4} (hcard : (closeTo δ Z p).card ≤ 23) :
    24 * ljW s 2 + 1 / 2 ≤ ∑ q ∈ closeTo δ Z p, ljW s ‖q - p‖ := by
  have h1 : ∑ _q ∈ closeTo δ Z p, (-1 : ℝ) ≤ ∑ q ∈ closeTo δ Z p, ljW s ‖q - p‖ := by
    refine Finset.sum_le_sum fun q hq => lj_ge_neg_one hs ?_
    exact norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hq).2.1)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : ((closeTo δ Z p).card : ℝ) ≤ 23 := by exact_mod_cast hcard
  have h3 : ljW s 2 = (ljAlpha s - 1) ^ 2 - 1 := by
    rw [lj_formula hs two_pos, div_self two_ne_zero, Real.one_rpow]
    ring
  have h4 : (ljAlpha s - 1) ^ 2 ≤ (1 / 10) ^ 2 := sq_le_sq' (abs_le.1 hα).1 (abs_le.1 hα).2
  rw [h3]
  linarith

/-- All contacts of `Z`. -/
theorem contacts_lj {δ c₀ s : ℝ} (hδ : 0 < δ ∧ δ < 1 / 10) (hs : 4 < s) (hα : |ljAlpha s - 1| ≤ 1 / 10) {Z G : Finset E4}
    (hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 2 - δ ≤ ‖y - x‖) (hG : G = Z.filter fun p => (closeTo δ Z p).card = 24)
    (hcount : ∀ p ∈ Z, (closeTo δ Z p).card ≤ 24) (hcon : ∀ p ∈ G, ∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ)
    (hcontact : ∀ u : ℝ, |u| ≤ δ → ljW s 2 + deriv (ljW s) 2 * u + c₀ * u ^ 2 ≤ ljW s (2 + u)) :
    Z.card * (24 * ljW s 2) + deriv (ljW s) 2 * strainSum Z G + c₀ * strainSq Z G + 1 / 2 * (Z \ G).card ≤
      ∑ p ∈ Z, ∑ q ∈ closeTo δ Z p, ljW s ‖q - p‖ := by
  have hGZ : G ⊆ Z := by rw [hG]; exact Finset.filter_subset _ _
  have h1 : ∑ p ∈ G, (24 * ljW s 2 + deriv (ljW s) 2 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) + c₀ * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2) ≤
      ∑ p ∈ G, ∑ q ∈ closeTo δ Z p, ljW s ‖q - p‖ := by
    refine Finset.sum_le_sum fun p hp => full_star_lj hδ (hGZ hp) hsep (hcon p hp) ?_ hcontact
    rw [hG] at hp
    exact (Finset.mem_filter.1 hp).2
  have h2 : ∑ _p ∈ Z \ G, (24 * ljW s 2 + 1 / 2) ≤ ∑ p ∈ Z \ G, ∑ q ∈ closeTo δ Z p, ljW s ‖q - p‖ := by
    refine Finset.sum_le_sum fun p hp => defect_star_lj hs hα ?_
    obtain ⟨hpZ, hpG⟩ := Finset.mem_sdiff.1 hp
    have h3 : (closeTo δ Z p).card ≠ 24 := fun h => hpG (by rw [hG]; exact Finset.mem_filter.2 ⟨hpZ, h⟩)
    have h4 := hcount p hpZ
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hcard : (Z.card : ℝ) = (Z \ G).card + G.card := by exact_mod_cast (Finset.card_sdiff_add_card_eq_card hGZ).symm
  rw [← Finset.sum_sdiff hGZ, hcard, strainSum, strainSq]
  linarith

/-! ## All pairs -/

theorem pairEnergy_split {δ : ℝ} (W : ℝ → ℝ) (Z : Finset E4) : pairEnergy W Z = ∑ p ∈ Z, ∑ q ∈ closeTo δ Z p, W ‖q - p‖ +
    ∑ p ∈ Z, ∑ q ∈ (Z.erase p).filter (fun q => 2 + δ < ‖q - p‖), W ‖q - p‖ := by
  rw [pairEnergy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : closeTo δ Z p = (Z.erase p).filter fun q => ¬ 2 + δ < ‖q - p‖ := by
    ext q
    simp only [closeTo, Finset.mem_filter, Finset.mem_erase, not_lt]
    tauto
  rw [h1, add_comm, Finset.sum_filter_add_sum_filter_not]
  exact Finset.sum_congr rfl fun q _ => by rw [norm_sub_rev]

/-- The energy of a `(2 - δ)`-separated set: the lattice energy and a positive multiple of `F`. -/
theorem separated_energy_lj (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ ∧ δ < 1 / 10) : ∃ c s₁ : ℝ, 0 < c ∧ 4 < s₁ ∧ ∀ s : ℝ, s₁ ≤ s →
    ∀ Z G : Finset E4, (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 2 - δ ≤ ‖y - x‖) → G = Z.filter (fun p => (closeTo δ Z p).card = 24) →
      (∀ p ∈ Z, (closeTo δ Z p).card ≤ 24) → ShellData C Z G → (∀ p ∈ G, ∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) →
        Z.card * ljEnergy s + c * errorF Z G ≤ pairEnergy (ljW s) Z := by
  obtain ⟨c₀, hc₀, a₁, hcontact⟩ := eq_7_3_lj_contact_proof δ hδ
  obtain ⟨a₂, ha₂, hal⟩ := ljAlpha_near (1 / 10) (by norm_num)
  set m : ℝ := min c₀ (1 / 2) with hm
  have hm0 : 0 < m := lt_min hc₀ (by norm_num)
  obtain ⟨a₃, ha₃, hfar⟩ := far_energy_lj C δ (m / 2) hC hδ (by positivity)
  refine ⟨m / 2, max a₁ (max a₂ a₃), by positivity, ha₃.trans_le ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro s hs Z G hsep hG hcount S hcon
  have hs1 : a₁ ≤ s := (le_max_left _ _).trans hs
  have hs2 : a₂ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs3 : a₃ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs4 : 4 < s := ha₃.trans_le hs3
  have hGZ : G ⊆ Z := by rw [hG]; exact Finset.filter_subset _ _
  have h1 := contacts_lj hδ hs4 (hal s hs2) hsep hG hcount hcon (hcontact s hs1)
  have h2 := hfar s hs3 Z G hGZ S (fun p hp q hq hne => by linarith [hsep p hp q hq hne, hδ.2]) hcon
  have h3 : m * strainSq Z G ≤ c₀ * strainSq Z G := mul_le_mul_of_nonneg_right (min_le_left _ _) (strainSq_nonneg Z G)
  have h4 : m * ((Z \ G).card : ℝ) ≤ 1 / 2 * (Z \ G).card := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have h5 := congrArg (fun a => strainSum Z G * a) (lj_virial_split hs4)
  simp only [mul_zero] at h5
  rw [pairEnergy_split (δ := δ), lj_energy_split hs4]
  rw [errorF] at h2 ⊢
  linarith

end D4Crystallization
