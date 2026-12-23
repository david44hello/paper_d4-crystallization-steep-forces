-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.Patch
public import D4Crystallization.Core.ShellField

/-!
# The sum over a distant shell
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- A frame at `p` whose error is at most `C₀` times the local strain, if there is one. -/
def frameAt (Z G : Finset E4) (C₀ : ℝ) (p : E4) : E4 ≃ₗᵢ[ℝ] E4 :=
  if h : ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O (C₀ * √(localSq Z G 3 p)) then h.choose else LinearIsometryEquiv.refl ℝ E4

theorem IsFrame.mono {Z : Set E4} {p : E4} {O : E4 ≃ₗᵢ[ℝ] E4} {ε ε' : ℝ} (h : IsFrame Z p O ε) (he : ε ≤ ε') : IsFrame Z p O ε' :=
  fun r hr => (h r hr).imp fun _ hq => ⟨hq.1, hq.2.trans he⟩

theorem frameAt_spec {h₀ C₀ : ℝ} (hC : 0 < C₀) {Z G : Finset E4} (hLC : LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4)) {p : E4} (hp : p ∈ Z)
    (hG : ∀ x ∈ Z, ‖x - p‖ ≤ 3 → x ∈ G) {h : ℝ} (hh : √(localSq Z G 3 p) ≤ h) (hh₀ : h ≤ h₀) :
    IsFrame (Z : Set E4) p (frameAt Z G C₀ p) (C₀ * h) := by
  have hex : ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O (C₀ * √(localSq Z G 3 p)) :=
    hLC.frame p (by exact_mod_cast hG p hp (by simp)) _ (Real.sqrt_nonneg _) (hh.trans hh₀) (calm_of_localSq Z G 3 p hG)
  have h1 : frameAt Z G C₀ p = hex.choose := by rw [frameAt, dif_pos hex]
  rw [h1]
  exact hex.choose_spec.mono (by gcongr)

/-- The frames of the regular sites form a field of frames. -/
theorem frame_field (h₀ C₀ : ℝ) (hh : 0 < h₀) (hC : 0 < C₀) : ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ Z G : Finset E4,
    LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4) → ∀ l : ℝ, 2 ≤ l →
      FrameField Z (regSet Z G ρ l) (frameAt Z G C₀) l (fun p => C * l ^ 2 * √(localSq Z G (10 * l + 10) p)) ∧
        ∀ p ∈ regSet Z G ρ l, ∀ z ∈ Z, ‖z - p‖ ≤ 4 * l - 2 → ∃ v ∈ H, ‖v‖ ≤ 4 * l ∧ ‖z - p - frameAt Z G C₀ p v‖ ≤ 1 / 100 := by
  obtain ⟨ρ1, C1, hρ1, hC1, hpatch⟩ := patch h₀ C₀ hh hC
  obtain ⟨ρ2, C2, hρ2, hC2, hcover⟩ := patch_cover h₀ C₀ hh hC
  obtain ⟨ε₀, C3, hε₀, hC3, hmatch⟩ := frame_match
  set C := 16 * C1 + 16 * C2 + 4 * C1 + C3 * C₀ with hCdef
  have hCpos : 0 < C := by positivity
  set ρ := min (min h₀ (ρ1 / 16)) (min (ρ2 / 16) (min (ε₀ / C₀) (1 / (100 * C)))) with hρdef
  have hρpos : 0 < ρ := by positivity
  refine ⟨ρ, C, hρpos, hCpos, fun Z G hLC l hl => ?_⟩
  have hr1 : ρ ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : 16 * ρ ≤ ρ1 := by
    have : ρ ≤ ρ1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr3 : 16 * ρ ≤ ρ2 := by
    have : ρ ≤ ρ2 / 16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr4 : C₀ * ρ ≤ ε₀ := by
    have : ρ ≤ ε₀ / C₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hC] at this
    linarith
  have hr5 : C * ρ ≤ 1 / 100 := by
    have h1 : ρ ≤ 1 / (100 * C) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc C * ρ ≤ C * (1 / (100 * C)) := by gcongr
      _ = 1 / 100 := by field_simp
  have hl0 : 0 < l := by linarith
  have hsepF : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖ := fun x hx y hy hne =>
    hLC.sep x (by exact_mod_cast hx) y (by exact_mod_cast hy) hne
  -- the facts at one regular site
  have key : ∀ p ∈ regSet Z G ρ l, ∃ h : ℝ, h = √(localSq Z G (10 * l + 10) p) ∧ 0 ≤ h ∧ h * l ^ 3 ≤ ρ ∧ h * l ^ 2 ≤ ρ ∧ h ≤ ρ ∧
      p ∈ Z ∧ CalmBall (Z : Set E4) (G : Set E4) p (10 * l + 10) h ∧
      (∀ z ∈ Z, ‖z - p‖ ≤ 4 * l + 1 → IsFrame (Z : Set E4) z (frameAt Z G C₀ z) (C₀ * h)) := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    have h3 := regSet_small Z G ρ l hρpos hl p hp
    set h := √(localSq Z G (10 * l + 10) p) with hdef
    have h0 : 0 ≤ h := Real.sqrt_nonneg _
    have h4 : h * l ^ 3 ≤ ρ := by rwa [le_div_iff₀ (by positivity)] at h3
    have h5 : h * l ^ 2 ≤ ρ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h0).trans h4
    have h6 : h ≤ ρ := (le_mul_of_one_le_right h0 (one_le_pow₀ (by linarith))).trans h5
    refine ⟨h, rfl, h0, h4, h5, h6, hp'.1, regSet_calm Z G ρ l p hp, fun z hz hd => ?_⟩
    refine frameAt_spec hC hLC hz (fun x hx hxz => hp'.2.1 x hx ?_) (Real.sqrt_le_sqrt (localSq_mono Z G _ _ z p ?_)) (h6.trans hr1)
    · have : x - p = (x - z) + (z - p) := by abel
      rw [this]
      exact (norm_add_le _ _).trans (by linarith)
    · linarith
  have hball : ∀ p : E4, ∀ h : ℝ, CalmBall (Z : Set E4) (G : Set E4) p (10 * l + 10) h → CalmBall (Z : Set E4) (G : Set E4) p (4 * l + 4) h :=
    fun p h hc x hx hd => hc x hx (by linarith)
  refine ⟨⟨hl, Finset.filter_subset _ _, hsepF, fun p _ => by positivity, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨h, hdef, h0, h4, -⟩ := key p hp
    rw [← hdef, le_div_iff₀ (by positivity)]
    calc C * l ^ 2 * h * (100 * l) = 100 * (C * (h * l ^ 3)) := by ring
      _ ≤ 100 * (C * ρ) := by gcongr
      _ ≤ 1 := by linarith
  · intro p hp v hv hnv
    obtain ⟨h, hdef, h0, h4, h5, h6, hpZ, hcalm, hfr⟩ := key p hp
    rw [← hdef]
    obtain ⟨z, hz, hd, O', hO', hOO⟩ := hpatch (Z : Set E4) (G : Set E4) hLC p (by exact_mod_cast hpZ) (4 * l) h (by linarith) h0
      (by nlinarith) (hball p h hcalm) (frameAt Z G C₀ p) (hfr p hpZ (by simp; linarith)) v hv hnv
    have hz' : z ∈ Z := by exact_mod_cast hz
    have hd1 : ‖z - p - frameAt Z G C₀ p v‖ ≤ C * l ^ 2 * h := by
      refine hd.trans ?_
      have : 0 ≤ (16 * C2 + 4 * C1 + C3 * C₀) * (l ^ 2 * h) := by positivity
      rw [hCdef]
      nlinarith
    have hdz : ‖z - p‖ ≤ 4 * l + 1 := by
      have h7 : C * l ^ 2 * h ≤ 1 := by
        calc C * l ^ 2 * h = C * (h * l ^ 2) := by ring
          _ ≤ C * ρ := by gcongr
          _ ≤ 1 := by linarith
      have h8 : z - p = (z - p - frameAt Z G C₀ p v) + frameAt Z G C₀ p v := by abel
      rw [h8]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      linarith
    refine ⟨z, hz', hd1, ?_⟩
    have hzG : z ∈ (G : Set E4) := (hcalm z hz (by linarith)).1
    obtain ⟨g, hg, hgg⟩ := hmatch (Z : Set E4) z (C₀ * h) (by positivity) (le_trans (by gcongr) hr4) hLC.sep (hLC.card z hzG)
      O' (frameAt Z G C₀ z) hO' (hfr z hz' hdz)
    refine ⟨⟨g, hg⟩, fun w => ?_⟩
    have h9 : frameAt Z G C₀ z (g w) - frameAt Z G C₀ p w = (frameAt Z G C₀ z (g w) - O' w) + (O' w - frameAt Z G C₀ p w) := by abel
    change ‖frameAt Z G C₀ z (g w) - frameAt Z G C₀ p w‖ ≤ _
    rw [h9]
    refine (norm_add_le _ _).trans ((add_le_add (hgg w) (hOO w)).trans ?_)
    have h10 : C * l ^ 2 * h / l = C * l * h := by field_simp
    rw [h10, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
    have h11 : C3 * (C₀ * h) ≤ C3 * C₀ * (l * h) := by
      have : h ≤ l * h := by nlinarith
      calc C3 * (C₀ * h) = C3 * C₀ * h := by ring
        _ ≤ C3 * C₀ * (l * h) := by gcongr
    have h12 : 0 ≤ (16 * C1 + 16 * C2) * (l * h) := by positivity
    rw [hCdef]
    nlinarith
  · intro p hp z hz hdz
    obtain ⟨h, hdef, h0, h4, h5, h6, hpZ, hcalm, hfr⟩ := key p hp
    obtain ⟨v, hv, hnv, hd⟩ := hcover (Z : Set E4) (G : Set E4) hLC p (by exact_mod_cast hpZ) (4 * l) h (by linarith) h0
      (by nlinarith) (hball p h hcalm) (frameAt Z G C₀ p) (hfr p hpZ (by simp; linarith)) z (by exact_mod_cast hz) hdz
    refine ⟨v, hv, hnv, hd.trans ?_⟩
    calc C2 * (4 * l) ^ 2 * h = 16 * C2 * (h * l ^ 2) := by ring
      _ ≤ C * (h * l ^ 2) := by
        have : 16 * C2 ≤ C := by rw [hCdef]; nlinarith [mul_pos hC3 hC]
        gcongr
      _ ≤ C * ρ := by gcongr
      _ ≤ 1 / 100 := hr5

/-- The labeled patches of all calm sites, and what their sums satisfy. `ι` plays the role of the set of frames at one
site, `reg l` is the set of sites that are regular at the scale `l`, and `site p i v` is the point of `Z` at the lattice
position `v` seen from `p` in the frame `i`. -/
structure ShellData (C : ℝ) (Z G : Finset E4) where
  ι : Type
  fintype : Fintype ι
  nonempty : Nonempty ι
  reg : ℝ → Finset E4
  site : E4 → ι → E4 → E4
  reg_subset : ∀ l, reg l ⊆ G
  reg_anti : ∀ l l', l ≤ l' → reg l' ⊆ reg l
  site_mem : ∀ l, ∀ p ∈ reg l, ∀ i, ∀ v ∈ H, ‖v‖ ≤ l → site p i v ∈ Z
  site_dist : ∀ l, ∀ p ∈ reg l, ∀ i, ∀ v ∈ H, ‖v‖ ≤ l → |‖site p i v - p‖ - ‖v‖| ≤ 1 / 10
  site_inj : ∀ l, ∀ p ∈ reg l, ∀ i, ∀ v ∈ H, ∀ v' ∈ H, ‖v‖ ≤ l → ‖v'‖ ≤ l → site p i v = site p i v' → v = v'
  cover : ∀ l, ∀ p ∈ reg l, ∀ q ∈ Z, q ≠ p → q ∉ fnbrs Z p → ‖q - p‖ ≤ l - 2 → ∀ i,
    ∃ v ∈ H, 8 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ l ∧ site p i v = q
  bad : ∀ l, 2 ≤ l → ((Z \ reg l).card : ℝ) ≤ C * l ^ 10 * errorF Z G
  linear : ∀ v ∈ H, 2 ≤ ‖v‖ → |(Fintype.card ι : ℝ)⁻¹ * ∑ p ∈ reg ‖v‖, ∑ i, (‖site p i v - p‖ ^ 2 - ‖v‖ ^ 2) -
    ‖v‖ ^ 2 / 24 * strainSum Z G| ≤ C * ‖v‖ ^ 12 * errorF Z G
  square : ∀ v ∈ H, 2 ≤ ‖v‖ → (Fintype.card ι : ℝ)⁻¹ * ∑ p ∈ reg ‖v‖, ∑ i, (‖site p i v - p‖ - ‖v‖) ^ 2 ≤
    C * ‖v‖ ^ 8 * strainSq Z G

theorem fnbrs_coe (Z : Finset E4) (p : E4) : nbrs (Z : Set E4) p = (fnbrs Z p : Set E4) := by
  ext q
  simp [nbrs, fnbrs]

theorem fnbrs_card {h₀ C₀ : ℝ} {Z G : Finset E4} (hLC : LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4)) {p : E4} (hp : p ∈ G) :
    (fnbrs Z p).card = 24 := by
  have := hLC.card p (by exact_mod_cast hp)
  rwa [fnbrs_coe, Set.ncard_coe_finset] at this

theorem R_card : R_finite.toFinset.card = 24 := by
  rw [← Set.ncard_eq_toFinset_card R R_finite]
  exact eq_1_3_root_shell_proof.2

theorem R_mem_H {r : E4} (hr : r ∈ R) : r ∈ H := hr.1

/-- At a regular site the 24 roots are the 24 contact neighbors. -/
theorem first_shell {h₀ C₀ : ℝ} {Z G A : Finset E4} (hLC : LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4)) (hAG : A ⊆ G)
    {O : E4 → (E4 ≃ₗᵢ[ℝ] E4)} {l : ℝ} {δ : E4 → ℝ} (F : FrameField Z A O l δ) {p : E4} (hp : p ∈ A) (φ : E4 → ℝ) :
    ∑ r ∈ R_finite.toFinset, φ (loc Z O p r) = ∑ q ∈ fnbrs Z p, φ q := by
  have hl := F.two_le
  have hs := F.small' hp
  have hr4 : ∀ r ∈ R_finite.toFinset, r ∈ R := fun r hr => R_finite.mem_toFinset.1 hr
  have hspec : ∀ r ∈ R, loc Z O p r ∈ Z ∧ ‖loc Z O p r - p - O p r‖ ≤ 1 / 200 := by
    intro r hr
    have := F.loc_spec hp hr.1 (by rw [hr.2]; linarith)
    exact ⟨this.1, this.2.1.trans hs⟩
  have hinj : Set.InjOn (loc Z O p) (R_finite.toFinset : Set E4) := by
    intro r hr r' hr' he
    have hr := hr4 r (by exact_mod_cast hr)
    have hr' := hr4 r' (by exact_mod_cast hr')
    by_contra hne
    have h1 := (hspec r hr).2
    have h2 := (hspec r' hr').2
    rw [← he] at h2
    have h3 : 2 ≤ ‖r - r'‖ := sec1_1_H_norms_proof.1 _ (H_sub hr.1 hr'.1) (sub_ne_zero.2 hne)
    have h4 : ‖r - r'‖ = ‖(loc Z O p r - p - O p r') - (loc Z O p r - p - O p r)‖ := by
      rw [← LinearIsometryEquiv.norm_map (O p) (r - r'), map_sub]
      congr 1
      abel
    have h5 := norm_sub_le (loc Z O p r - p - O p r') (loc Z O p r - p - O p r)
    linarith
  have himg : R_finite.toFinset.image (loc Z O p) = fnbrs Z p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro q hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
      have hr := hr4 r hr
      have h1 := hspec r hr
      have h2 : |‖loc Z O p r - p‖ - 2| ≤ 1 / 200 := by
        have := (abs_norm_sub_norm_le (loc Z O p r - p) (O p r)).trans h1.2
        rwa [LinearIsometryEquiv.norm_map, hr.2] at this
      rw [abs_le] at h2
      refine Finset.mem_filter.2 ⟨h1.1, fun he => ?_, by linarith⟩
      rw [he] at h2
      norm_num at h2
    · rw [fnbrs_card hLC (hAG hp), Finset.card_image_of_injOn hinj, R_card]
  rw [← himg, Finset.sum_image hinj]

theorem axis_mem_R : axisVec 0 1 ∈ R := by
  rw [eq_1_3_root_shell_proof.1]
  refine Or.inl ⟨0, 1, Or.inl rfl, ?_⟩
  simp [axisVec]

theorem contact_strain_le {Z : Finset E4} (hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖) {p q : E4} (hp : p ∈ Z)
    (hq : q ∈ fnbrs Z p) : |‖q - p‖ - 2| ≤ 1 := by
  have h := Finset.mem_filter.1 hq
  have h1 := hsep p hp q h.1 (Ne.symm h.2.1)
  rw [abs_le]
  constructor <;> linarith [h.2.2]

/-- The sum over the first shell is `4` times the strain sum, up to the squares and the sites that are not regular. -/
theorem first_shell_sum {h₀ C₀ : ℝ} {Z G A : Finset E4} (hLC : LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4)) (hAG : A ⊆ G)
    {O : E4 → (E4 ≃ₗᵢ[ℝ] E4)} {l : ℝ} {δ : E4 → ℝ} (F : FrameField Z A O l δ) :
    |∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O (axisVec 0 1) a - Fintype.card rootGroup / 6 * strainSum Z G| ≤
      Fintype.card rootGroup * (4 * ((Z \ A).card : ℝ) + strainSq Z G) := by
  set m : ℝ := ((Fintype.card rootGroup : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hn2 : ‖axisVec 0 1‖ = 2 := axis_mem_R.2
  have h1 : ∀ p ∈ A, ∑ g : rootGroup, exc Z O (axisVec 0 1) (p, g) =
      m / 24 * (4 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) + ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2) := by
    intro p hp
    have h2 := rootGroup_average (fun s => ‖loc Z O p s - p‖ ^ 2 - 4) (axisVec 0 1) axis_mem_R
    rw [first_shell hLC hAG F hp fun x => ‖x - p‖ ^ 2 - 4] at h2
    have h3 : ∀ g : rootGroup, exc Z O (axisVec 0 1) (p, g) = ‖loc Z O p ((g : E4 ≃ₗᵢ[ℝ] E4) (axisVec 0 1)) - p‖ ^ 2 - 4 := by
      intro g
      rw [exc, hn2]
      norm_num
    simp only [h3]
    have h4 : ∑ q ∈ fnbrs Z p, (‖q - p‖ ^ 2 - 4) = 4 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) + ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [h4] at h2
    linarith
  have h5 : ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O (axisVec 0 1) a =
      m / 6 * ∑ p ∈ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) + m / 24 * ∑ p ∈ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2 := by
    rw [Finset.sum_product, Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have h6 : strainSum Z G = ∑ p ∈ G \ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) + ∑ p ∈ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) :=
    (Finset.sum_sdiff hAG).symm
  have hGZ : G ⊆ Z := by exact_mod_cast hLC.subset
  have h7 : |∑ p ∈ G \ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2)| ≤ 24 * ((Z \ A).card : ℝ) := by
    calc |∑ p ∈ G \ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2)| ≤ ∑ p ∈ G \ A, |∑ q ∈ fnbrs Z p, (‖q - p‖ - 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ G \ A, (24 : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpG := (Finset.mem_sdiff.1 hp).1
        calc |∑ q ∈ fnbrs Z p, (‖q - p‖ - 2)| ≤ ∑ q ∈ fnbrs Z p, |‖q - p‖ - 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ fnbrs Z p, (1 : ℝ) := Finset.sum_le_sum fun q hq => contact_strain_le F.sep (hGZ hpG) hq
          _ = 24 := by simp [fnbrs_card hLC hpG]
      _ = 24 * ((G \ A).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 24 * ((Z \ A).card : ℝ) := by
        have : (G \ A).card ≤ (Z \ A).card := Finset.card_le_card (Finset.sdiff_subset_sdiff hGZ subset_rfl)
        have : ((G \ A).card : ℝ) ≤ (Z \ A).card := by exact_mod_cast this
        linarith
  have h8 : ∑ p ∈ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2 ≤ strainSq Z G :=
    Finset.sum_le_sum_of_subset_of_nonneg hAG fun p _ _ => Finset.sum_nonneg fun q _ => sq_nonneg _
  have h9 : 0 ≤ ∑ p ∈ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
  rw [h5, h6]
  set X := ∑ p ∈ G \ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2)
  set Y := ∑ p ∈ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2)
  set W := ∑ p ∈ A, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2
  have h10 : m / 6 * Y + m / 24 * W - m / 6 * (X + Y) = m * (W / 24 - X / 6) := by ring
  rw [h10, abs_mul, abs_of_nonneg hm0]
  refine mul_le_mul_of_nonneg_left ?_ hm0
  rw [abs_le] at h7 ⊢
  constructor <;> linarith [h7.1, h7.2]

/-- Every finite local crystal has such labeled patches, with an absolute constant. -/
theorem shell_data (h₀ C₀ : ℝ) (hh : 0 < h₀) (hC : 0 < C₀) : ∃ C : ℝ, 0 < C ∧ ∀ Z G : Finset E4,
    LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4) → Nonempty (ShellData C Z G) := by
  obtain ⟨ρ, C, hρ, hCp, hfield⟩ := frame_field h₀ C₀ hh hC
  set K : ℝ := 18 ^ 4 * (1 + 1 / ρ ^ 2) with hK
  have hK0 : 0 < K := by positivity
  set C' : ℝ := 7 * K + 9 * (C ^ 2 * 18 ^ 4) + 1 with hC'
  refine ⟨C', by positivity, fun Z G hLC => ?_⟩
  have hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖ := fun x hx y hy hne =>
    hLC.sep x (by exact_mod_cast hx) y (by exact_mod_cast hy) hne
  have h2max : ∀ l : ℝ, 2 ≤ max l 2 := fun l => le_max_right _ _
  have hF : ∀ l : ℝ, FrameField Z (regSet Z G ρ (max l 2)) (frameAt Z G C₀) (max l 2)
      (fun p => C * max l 2 ^ 2 * √(localSq Z G (10 * max l 2 + 10) p)) := fun l => (hfield Z G hLC _ (h2max l)).1
  have hle : ∀ (l : ℝ) (i : rootGroup) (v : E4), ‖v‖ ≤ l → ‖(i : E4 ≃ₗᵢ[ℝ] E4) v‖ ≤ 4 * max l 2 := by
    intro l i v hv
    rw [LinearIsometryEquiv.norm_map]
    linarith [le_max_left l 2, h2max l]
  have hspec : ∀ l, ∀ p ∈ regSet Z G ρ (max l 2), ∀ i : rootGroup, ∀ v ∈ H, ‖v‖ ≤ l →
      loc Z (frameAt Z G C₀) p ((i : E4 ≃ₗᵢ[ℝ] E4) v) ∈ Z ∧
      ‖loc Z (frameAt Z G C₀) p ((i : E4 ≃ₗᵢ[ℝ] E4) v) - p - frameAt Z G C₀ p ((i : E4 ≃ₗᵢ[ℝ] E4) v)‖ ≤
        C * max l 2 ^ 2 * √(localSq Z G (10 * max l 2 + 10) p) := by
    intro l p hp i v hv hn
    have h := (hF l).loc_spec hp (rootGroup_H i hv) (hle l i v hn)
    exact ⟨h.1, h.2.1⟩
  have hdist : ∀ l, ∀ p ∈ regSet Z G ρ (max l 2), ∀ i : rootGroup, ∀ v ∈ H, ‖v‖ ≤ l →
      |‖loc Z (frameAt Z G C₀) p ((i : E4 ≃ₗᵢ[ℝ] E4) v) - p‖ - ‖v‖| ≤ C * max l 2 ^ 2 * √(localSq Z G (10 * max l 2 + 10) p) := by
    intro l p hp i v hv hn
    have h := (abs_norm_sub_norm_le _ _).trans (hspec l p hp i v hv hn).2
    rwa [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  have hE := errorF_nonneg Z G
  have hQ := strainSq_nonneg Z G
  have hQE : strainSq Z G ≤ errorF Z G := by
    rw [errorF]
    linarith [Nat.cast_nonneg (α := ℝ) (Z \ G).card]
  have hm0 : (0 : ℝ) < Fintype.card rootGroup := by exact_mod_cast Fintype.card_pos
  have hbad : ∀ l, 2 ≤ l → ((Z \ regSet Z G ρ l).card : ℝ) ≤ K * l ^ 10 * errorF Z G := fun l hl => card_not_regSet Z G hsep ρ l hρ hl
  have hδ : ∀ l, 2 ≤ l → ∑ p ∈ regSet Z G ρ l, (C * l ^ 2 * √(localSq Z G (10 * l + 10) p)) ^ 2 ≤ C ^ 2 * 18 ^ 4 * l ^ 8 * strainSq Z G := by
    intro l hl
    have h1 := sum_regSet_le Z G hsep ρ l hl
    calc ∑ p ∈ regSet Z G ρ l, (C * l ^ 2 * √(localSq Z G (10 * l + 10) p)) ^ 2
        = C ^ 2 * l ^ 4 * ∑ p ∈ regSet Z G ρ l, √(localSq Z G (10 * l + 10) p) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ C ^ 2 * l ^ 4 * (18 ^ 4 * l ^ 4 * strainSq Z G) := by gcongr
      _ = C ^ 2 * 18 ^ 4 * l ^ 8 * strainSq Z G := by ring
  refine ⟨{
    ι := rootGroup
    fintype := inferInstance
    nonempty := inferInstance
    reg := fun l => regSet Z G ρ (max l 2)
    site := fun p i v => loc Z (frameAt Z G C₀) p ((i : E4 ≃ₗᵢ[ℝ] E4) v)
    reg_subset := fun l => regSet_subset Z G ρ _ (h2max l)
    reg_anti := fun l l' h => regSet_anti Z G ρ _ _ hρ (h2max l) (max_le_max_right 2 h)
    site_mem := fun l p hp i v hv hn => (hspec l p hp i v hv hn).1
    site_dist := fun l p hp i v hv hn => (hdist l p hp i v hv hn).trans (((hF l).small' hp).trans (by norm_num))
    site_inj := ?_
    cover := ?_
    bad := ?_
    linear := ?_
    square := ?_ }⟩
  · intro l p hp i v hv v' hv' hn hn' he
    have h1 := (hspec l p hp i v hv hn).2.trans ((hF l).small' hp)
    have h2 := (hspec l p hp i v' hv' hn').2.trans ((hF l).small' hp)
    rw [← he] at h2
    by_contra hne
    have h3 : 2 ≤ ‖v - v'‖ := sec1_1_H_norms_proof.1 _ (H_sub hv hv') (sub_ne_zero.2 hne)
    set x := loc Z (frameAt Z G C₀) p ((i : E4 ≃ₗᵢ[ℝ] E4) v)
    have h4 : ‖v - v'‖ = ‖(x - p - frameAt Z G C₀ p ((i : E4 ≃ₗᵢ[ℝ] E4) v')) - (x - p - frameAt Z G C₀ p ((i : E4 ≃ₗᵢ[ℝ] E4) v))‖ := by
      rw [← LinearIsometryEquiv.norm_map (i : E4 ≃ₗᵢ[ℝ] E4) (v - v'), ← LinearIsometryEquiv.norm_map (frameAt Z G C₀ p), map_sub, map_sub]
      congr 1
      abel
    have h5 := norm_sub_le (x - p - frameAt Z G C₀ p ((i : E4 ≃ₗᵢ[ℝ] E4) v')) (x - p - frameAt Z G C₀ p ((i : E4 ≃ₗᵢ[ℝ] E4) v))
    linarith
  · intro l p hp q hq hqp hqn hd i
    have hl2 : 2 ≤ l := by linarith [norm_nonneg (q - p)]
    have hmax : max l 2 = l := max_eq_left hl2
    obtain ⟨u, hu, hun, hud⟩ := (hfield Z G hLC _ (h2max l)).2 p hp q hq (by rw [hmax]; linarith)
    have hqu : |‖q - p‖ - ‖u‖| ≤ 1 / 100 := by
      have h := (abs_norm_sub_norm_le _ _).trans hud
      rwa [LinearIsometryEquiv.norm_map] at h
    rw [abs_le] at hqu
    have hsurj : (i : E4 ≃ₗᵢ[ℝ] E4) (((i⁻¹ : rootGroup) : E4 ≃ₗᵢ[ℝ] E4) u) = u := by
      change ((i * i⁻¹ : rootGroup) : E4 ≃ₗᵢ[ℝ] E4) u = u
      rw [mul_inv_cancel]
      rfl
    refine ⟨((i⁻¹ : rootGroup) : E4 ≃ₗᵢ[ℝ] E4) u, rootGroup_H _ hu, ?_, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 u hu
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
        have hu2 : ‖u‖ ≤ 2 := by nlinarith [norm_nonneg u]
        exact hqn (Finset.mem_filter.2 ⟨hq, hqp, by linarith⟩)
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      rw [hk]
      linarith
    · rw [LinearIsometryEquiv.norm_map]
      linarith
    · change loc Z (frameAt Z G C₀) p _ = q
      rw [hsurj]
      exact (hF l).loc_unique hp hu hun hq (by linarith)
  · intro l hl
    change ((Z \ regSet Z G ρ (max l 2)).card : ℝ) ≤ _
    rw [max_eq_left hl]
    refine (hbad l hl).trans ?_
    have : K ≤ C' := by rw [hC']; nlinarith [sq_nonneg C]
    gcongr
  · intro v hv hv2
    have hmax : max ‖v‖ 2 = ‖v‖ := max_eq_left hv2
    have hFv := hF ‖v‖
    have hbadv := hbad ‖v‖ hv2
    have hδv := hδ ‖v‖ hv2
    simp only [hmax] at hFv ⊢
    set l := ‖v‖ with hl
    set A := regSet Z G ρ l with hA
    set m : ℝ := ((Fintype.card rootGroup : ℕ) : ℝ) with hm
    have h1 := hFv.sum_exc_quadratic hv le_rfl
    have h2 := first_shell_sum hLC (regSet_subset Z G ρ l hv2) hFv
    rw [← hm] at h1 h2
    have h3 : ∑ p ∈ A, ∑ i : rootGroup, (‖loc Z (frameAt Z G C₀) p ((i : E4 ≃ₗᵢ[ℝ] E4) v) - p‖ ^ 2 - l ^ 2) =
        ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z (frameAt Z G C₀) v a := by
      rw [Finset.sum_product]
      rfl
    rw [h3]
    set X := ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z (frameAt Z G C₀) v a
    set Y := ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z (frameAt Z G C₀) (axisVec 0 1) a
    set N : ℝ := ((Z \ A).card : ℝ)
    set S := ∑ p ∈ A, (C * l ^ 2 * √(localSq Z G (10 * l + 10) p)) ^ 2
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hl0 : 0 < l := by linarith
    have h4 : |X - l ^ 2 / 24 * m * strainSum Z G| ≤ m * (l ^ 2 * (7 * N + 9 * S + strainSq Z G)) := by
      have h5 : X - l ^ 2 / 24 * m * strainSum Z G = (X - l ^ 2 / 4 * Y) + l ^ 2 / 4 * (Y - m / 6 * strainSum Z G) := by ring
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ l ^ 2 / 4)]
      have h6 : l ^ 2 / 4 * |Y - m / 6 * strainSum Z G| ≤ l ^ 2 / 4 * (m * (4 * N + strainSq Z G)) := by gcongr
      have h7 : 0 ≤ m * l ^ 2 * strainSq Z G := by positivity
      nlinarith [h1, h6, h7]
    have h5 : m⁻¹ * X - l ^ 2 / 24 * strainSum Z G = m⁻¹ * (X - l ^ 2 / 24 * m * strainSum Z G) := by field_simp
    rw [h5, abs_mul, abs_of_pos (inv_pos.2 hm0)]
    calc m⁻¹ * |X - l ^ 2 / 24 * m * strainSum Z G| ≤ m⁻¹ * (m * (l ^ 2 * (7 * N + 9 * S + strainSq Z G))) := by gcongr
      _ = l ^ 2 * (7 * N + 9 * S + strainSq Z G) := by field_simp
      _ ≤ l ^ 2 * (7 * (K * l ^ 10 * errorF Z G) + 9 * (C ^ 2 * 18 ^ 4 * l ^ 10 * errorF Z G) + l ^ 10 * errorF Z G) := by
        have h8 : S ≤ C ^ 2 * 18 ^ 4 * l ^ 10 * errorF Z G := by
          refine hδv.trans ?_
          have : l ^ 8 ≤ l ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
          gcongr
        have h9 : strainSq Z G ≤ l ^ 10 * errorF Z G :=
          hQE.trans (le_mul_of_one_le_left hE (one_le_pow₀ (by linarith)))
        gcongr
      _ = C' * l ^ 12 * errorF Z G := by rw [hC']; ring
  · intro v hv hv2
    have hmax : max ‖v‖ 2 = ‖v‖ := max_eq_left hv2
    have hδv := hδ ‖v‖ hv2
    have hd := fun p hp i => hdist ‖v‖ p hp i v hv le_rfl
    simp only [hmax] at hd ⊢
    set l := ‖v‖ with hl
    set A := regSet Z G ρ l with hA
    set m : ℝ := ((Fintype.card rootGroup : ℕ) : ℝ) with hm
    calc m⁻¹ * ∑ p ∈ A, ∑ i : rootGroup, (‖loc Z (frameAt Z G C₀) p ((i : E4 ≃ₗᵢ[ℝ] E4) v) - p‖ - l) ^ 2
        ≤ m⁻¹ * ∑ p ∈ A, ∑ _i : rootGroup, (C * l ^ 2 * √(localSq Z G (10 * l + 10) p)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.2 hm0.le)
          exact sq_le_sq' (abs_le.1 (hd p hp i)).1 (abs_le.1 (hd p hp i)).2
      _ = ∑ p ∈ A, (C * l ^ 2 * √(localSq Z G (10 * l + 10) p)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← hm]
          field_simp
      _ ≤ C ^ 2 * 18 ^ 4 * l ^ 8 * strainSq Z G := hδv
      _ ≤ C' * l ^ 8 * strainSq Z G := by
          have : C ^ 2 * 18 ^ 4 ≤ C' := by rw [hC']; nlinarith [sq_nonneg C]
          gcongr

end D4Crystallization
