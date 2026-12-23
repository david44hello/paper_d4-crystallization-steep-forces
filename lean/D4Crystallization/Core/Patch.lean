-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.LocalCrystal
public import D4Crystallization.Core.RootGroup
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import Mathlib.Tactic

/-!
# Lattice patches around calm sites
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma patch_roots_separated {r s : E4}
    (hr : r ∈ R) (hs : s ∈ R) (hne : r ≠ s) :
    2 ≤ ‖r - s‖ := by
  exact sec1_1_H_norms_proof.1 (r - s)
    (sec1_1_H_lattice_covolume_proof.2.1 r hr.1 s hs.1)
    (sub_ne_zero.mpr hne)

private lemma patch_frame_point_mem_nbrs
    {Z : Set E4} {p q r : E4} {O : E4 ≃ₗᵢ[ℝ] E4} {ε : ℝ}
    (hε : ε ≤ 1 / 10) (hr : r ∈ R) (hq : q ∈ Z)
    (herr : ‖q - p - O r‖ ≤ ε) :
    q ∈ nbrs Z p := by
  have hOr : ‖O r‖ = 2 := (O.norm_map r).trans hr.2
  have hqne : q ≠ p := by
    intro hqp
    have hbad := herr
    rw [hqp, sub_self, zero_sub, norm_neg, hOr] at hbad
    linarith
  have hnorm : ‖q - p‖ ≤ ε + 2 := by
    calc
      ‖q - p‖ = ‖(q - p - O r) + O r‖ := by
        congr 1
        abel
      _ ≤ ‖q - p - O r‖ + ‖O r‖ := norm_add_le _ _
      _ ≤ ε + 2 := by
        rw [hOr]
        linarith
  exact ⟨hq, hqne, by linarith⟩

private lemma patch_frame_labels_surjective
    {Z : Set E4} {p : E4} {O : E4 ≃ₗᵢ[ℝ] E4} {ε : ℝ}
    (hε : ε ≤ 1 / 10) (hcardnbr : (nbrs Z p).ncard = 24)
    (hO : IsFrame Z p O ε) :
    ∀ q ∈ nbrs Z p, ∃ r ∈ R, ‖q - p - O r‖ ≤ ε := by
  classical
  let f : E4 → E4 := fun r =>
    if hr : r ∈ R then Classical.choose (hO r hr) else 0
  have hf (r : E4) (hr : r ∈ R) :
      f r ∈ Z ∧ ‖f r - p - O r‖ ≤ ε := by
    simpa only [f, dif_pos hr] using Classical.choose_spec (hO r hr)
  have hsub : f '' R ⊆ nbrs Z p := by
    rintro _ ⟨r, hr, rfl⟩
    exact patch_frame_point_mem_nbrs hε hr (hf r hr).1 (hf r hr).2
  have hinj : Set.InjOn f R := by
    intro r hr s hs heq
    by_contra hne
    have hdiff : ‖r - s‖ ≤ ε + ε := by
      calc
        ‖r - s‖ = ‖O r - O s‖ := by
          simpa only [map_sub] using (O.norm_map (r - s)).symm
        _ = ‖(f s - p - O s) - (f r - p - O r)‖ := by
          congr 1
          rw [heq]
          abel
        _ ≤ ‖f s - p - O s‖ + ‖f r - p - O r‖ :=
          norm_sub_le _ _
        _ ≤ ε + ε := add_le_add (hf s hs).2 (hf r hr).2
    have hsep := patch_roots_separated hr hs hne
    linarith
  have hfiniteNbr : (nbrs Z p).Finite := by
    apply Set.finite_of_ncard_ne_zero
    rw [hcardnbr]
    norm_num
  have hcardImage : (f '' R).ncard = R.ncard :=
    hinj.ncard_image
  have himage : f '' R = nbrs Z p := by
    exact Set.eq_of_subset_of_ncard_le hsub
      (by
        simp only [hcardnbr, hcardImage, eq_1_3_root_shell_proof.2, le_refl])
      hfiniteNbr
  intro q hq
  have hqimage : q ∈ f '' R := by
    rw [himage]
    exact hq
  obtain ⟨r, hr, hfr⟩ := hqimage
  refine ⟨r, hr, ?_⟩
  simpa only [hfr] using (hf r hr).2

/-- Two frames at a site with 24 contact neighbors differ by an element of the root group. -/
theorem frame_match : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (Z : Set E4) (p : E4) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖) → (nbrs Z p).ncard = 24 →
      ∀ O O' : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z p O ε → IsFrame Z p O' ε →
        ∃ g ∈ rootGroup, ∀ w : E4, ‖O' (g w) - O w‖ ≤ C * ε * ‖w‖ := by
  obtain ⟨δ, K, hδ, hK, hnear⟩ := rootGroup_near
  refine ⟨min (1 / 10 : ℝ) (δ / 2), 2 * K, ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (div_pos hδ (by norm_num))
  · positivity
  · intro Z p ε hε hsmall hsep hcard O O' hO hO'
    have hsmall' : ε ≤ 1 / 10 :=
      hsmall.trans (min_le_left _ _)
    have hδ' : 2 * ε ≤ δ := by
      have hb : ε ≤ δ / 2 := hsmall.trans (min_le_right _ _)
      linarith
    let P : E4 ≃ₗᵢ[ℝ] E4 := O.trans O'.symm
    have hP_apply (v : E4) : O' (P v) = O v := by
      change O' (O'.symm (O v)) = O v
      exact O'.apply_symm_apply _
    have hProots : ∀ r ∈ R, ∃ r' ∈ R, ‖P r - r'‖ ≤ 2 * ε := by
      intro r hr
      obtain ⟨q, hq, herr⟩ := hO r hr
      have hqnbr : q ∈ nbrs Z p :=
        patch_frame_point_mem_nbrs hsmall' hr hq herr
      obtain ⟨r', hr', herr'⟩ :=
        patch_frame_labels_surjective hsmall' hcard hO' q hqnbr
      refine ⟨r', hr', ?_⟩
      calc
        ‖P r - r'‖ = ‖O' (P r - r')‖ := (O'.norm_map _).symm
        _ = ‖O r - O' r'‖ := by
          rw [map_sub, hP_apply]
        _ = ‖(q - p - O' r') - (q - p - O r)‖ := by
          congr 1
          abel
        _ ≤ ‖q - p - O' r'‖ + ‖q - p - O r‖ := norm_sub_le _ _
        _ ≤ ε + ε := add_le_add herr' herr
        _ = 2 * ε := by ring
    obtain ⟨g, hg, hgclose⟩ :=
      hnear (2 * ε) (by positivity) hδ' P hProots
    refine ⟨g, hg, ?_⟩
    intro w
    calc
      ‖O' (g w) - O w‖ = ‖O' (g w - P w)‖ := by
        rw [map_sub, hP_apply]
      _ = ‖g w - P w‖ := O'.norm_map _
      _ = ‖P w - g w‖ := norm_sub_rev _ _
      _ ≤ K * (2 * ε) * ‖w‖ := hgclose w
      _ = (2 * K) * ε * ‖w‖ := by ring

private lemma patch_near_lattice_is_root {x y : E4}
    (hx : x ∈ H) (hy : ‖y‖ = 2)
    (hclose : ‖y - x‖ ≤ (1 / 10 : ℝ)) :
    x ∈ R := by
  have hupper : ‖x‖ ≤ (21 / 10 : ℝ) := by
    have htri : ‖x‖ ≤ 2 + ‖y - x‖ := by
      calc
        ‖x‖ = ‖y - (y - x)‖ := by
          congr 1
          abel
        _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
        _ = 2 + ‖y - x‖ := by rw [hy]
    linarith
  have hlower : (19 / 10 : ℝ) ≤ ‖x‖ := by
    have htri : 2 ≤ ‖y - x‖ + ‖x‖ := by
      calc
        2 = ‖y‖ := hy.symm
        _ = ‖(y - x) + x‖ := by
          congr 1
          abel
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    linarith
  have hsqpos : 0 < ‖x‖ ^ 2 :=
    pow_pos (by linarith) _
  have hsqlt : ‖x‖ ^ 2 < 8 := by
    have hprod :
        0 ≤ ((21 / 10 : ℝ) - ‖x‖) * ((21 / 10 : ℝ) + ‖x‖) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 x hx
  have hkpos : 0 < k := by
    have hkr : (0 : ℝ) < (k : ℝ) := by
      nlinarith only [hk, hsqpos]
    exact_mod_cast hkr
  have hklt : k < 2 := by
    have hkr : (k : ℝ) < 2 := by
      nlinarith only [hk, hsqlt]
    exact_mod_cast hkr
  have hkone : k = 1 := by omega
  have hsq : ‖x‖ ^ 2 = 4 := by
    simpa only [hkone, Nat.cast_one, mul_one] using hk
  refine ⟨hx, ?_⟩
  nlinarith [norm_nonneg x]

/-- A frame at `p` and a frame at the contact neighbor `q ≈ p + O r`: after a change by the root group they are close. -/
theorem frame_adjacent : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (Z : Set E4) (p q r : E4) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖) → p ∈ Z → q ∈ Z → r ∈ R → (nbrs Z q).ncard = 24 →
      ∀ O O' : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z p O ε → ‖q - p - O r‖ ≤ ε → IsFrame Z q O' ε →
        ∃ O'' : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z q O'' ε ∧ ∀ w : E4, ‖O'' w - O w‖ ≤ C * ε * ‖w‖ := by
  obtain ⟨δ, K, hδ, hK, hnear⟩ := rootGroup_near
  refine ⟨min (1 / 100 : ℝ) (δ / 6), 6 * K, ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (div_pos hδ (by norm_num))
  · positivity
  · intro Z p q r ε hε hsmall hsep hp hq hr hcard O O' hO herr hO'
    have hsmall' : ε ≤ 1 / 100 :=
      hsmall.trans (min_le_left _ _)
    have hlabels : ε ≤ 1 / 10 := by linarith
    have hpoints : 2 * ε ≤ 1 / 10 := by linarith
    have hδ' : 6 * ε ≤ δ := by
      have hb : ε ≤ δ / 6 := hsmall.trans (min_le_right _ _)
      linarith
    let P : E4 ≃ₗᵢ[ℝ] E4 := O.trans O'.symm
    have hP_apply (v : E4) : O' (P v) = O v := by
      change O' (O'.symm (O v)) = O v
      exact O'.apply_symm_apply _
    have hnegroot : -r ∈ R := by
      refine ⟨?_, ?_⟩
      · simpa only [zero_sub] using
          (sec1_1_H_lattice_covolume_proof.2.1
            (0 : E4) sec1_1_H_lattice_covolume_proof.1 r hr.1)
      · simpa only [norm_neg] using hr.2
    have hstar : ∀ s : E4,
        (s = 0 ∨ s = -r ∨ (s ∈ R ∧ r + s ∈ R)) →
          ∃ s' ∈ H, ‖P s - s'‖ ≤ 3 * ε := by
      intro s hs
      rcases hs with hzero | hs
      · subst s
        refine ⟨0, sec1_1_H_lattice_covolume_proof.1, ?_⟩
        simp only [map_zero, sub_self, norm_zero]
        positivity
      have hsR : s ∈ R := by
        rcases hs with hsneg | hsroot
        · rw [hsneg]
          exact hnegroot
        · exact hsroot.1
      have hex : ∃ z ∈ Z, ‖z - q - O s‖ ≤ 2 * ε := by
        rcases hs with hsneg | ⟨hsroot, hrs⟩
        · refine ⟨p, hp, ?_⟩
          have he : p - q - O s = -(q - p - O r) := by
            rw [hsneg, map_neg]
            abel
          rw [he, norm_neg]
          linarith
        · obtain ⟨z, hz, hzerr⟩ := hO (r + s) hrs
          refine ⟨z, hz, ?_⟩
          calc
            ‖z - q - O s‖ =
                ‖(z - p - O (r + s)) - (q - p - O r)‖ := by
              rw [map_add]
              congr 1
              abel
            _ ≤ ‖z - p - O (r + s)‖ + ‖q - p - O r‖ :=
              norm_sub_le _ _
            _ ≤ ε + ε := add_le_add hzerr herr
            _ = 2 * ε := by ring
      obtain ⟨z, hz, hzerr⟩ := hex
      have hznbr : z ∈ nbrs Z q :=
        patch_frame_point_mem_nbrs hpoints hsR hz hzerr
      obtain ⟨s', hs', hs'err⟩ :=
        patch_frame_labels_surjective hlabels hcard hO' z hznbr
      refine ⟨s', hs'.1, ?_⟩
      calc
        ‖P s - s'‖ = ‖O' (P s - s')‖ := (O'.norm_map _).symm
        _ = ‖O s - O' s'‖ := by
          rw [map_sub, hP_apply]
        _ = ‖(z - q - O' s') - (z - q - O s)‖ := by
          congr 1
          abel
        _ ≤ ‖z - q - O' s'‖ + ‖z - q - O s‖ :=
          norm_sub_le _ _
        _ ≤ ε + 2 * ε := add_le_add hs'err hzerr
        _ = 3 * ε := by ring
    have hProots : ∀ t ∈ R, ∃ t' ∈ R, ‖P t - t'‖ ≤ 6 * ε := by
      intro t ht
      obtain ⟨s₁, s₂, hs₁, hs₂, htsum⟩ :=
        root_from_star r hr t ht
      obtain ⟨s₁', hs₁'H, hs₁'err⟩ := hstar s₁ hs₁
      obtain ⟨s₂', hs₂'H, hs₂'err⟩ := hstar s₂ hs₂
      have hH : s₁' - s₂' ∈ H :=
        sec1_1_H_lattice_covolume_proof.2.1 s₁' hs₁'H s₂' hs₂'H
      have hterr : ‖P t - (s₁' - s₂')‖ ≤ 6 * ε := by
        rw [htsum, map_sub]
        calc
          ‖P s₁ - P s₂ - (s₁' - s₂')‖ =
              ‖(P s₁ - s₁') - (P s₂ - s₂')‖ := by
            congr 1
            abel
          _ ≤ ‖P s₁ - s₁'‖ + ‖P s₂ - s₂'‖ :=
            norm_sub_le _ _
          _ ≤ 3 * ε + 3 * ε := add_le_add hs₁'err hs₂'err
          _ = 6 * ε := by ring
      have hnearroot : ‖P t - (s₁' - s₂')‖ ≤ 1 / 10 :=
        hterr.trans (by linarith)
      have ht' : s₁' - s₂' ∈ R :=
        patch_near_lattice_is_root hH
          ((P.norm_map t).trans ht.2) hnearroot
      exact ⟨s₁' - s₂', ht', hterr⟩
    obtain ⟨g, hg, hgclose⟩ :=
      hnear (6 * ε) (by positivity) hδ' P hProots
    have hgR : ∀ t : E4, g t ∈ R ↔ t ∈ R := hg
    refine ⟨g.trans O', ?_, ?_⟩
    · intro t ht
      change ∃ z ∈ Z, ‖z - q - O' (g t)‖ ≤ ε
      exact hO' (g t) ((hgR t).2 ht)
    · intro w
      change ‖O' (g w) - O w‖ ≤ (6 * K) * ε * ‖w‖
      calc
        ‖O' (g w) - O w‖ = ‖O' (g w - P w)‖ := by
          rw [map_sub, hP_apply]
        _ = ‖g w - P w‖ := O'.norm_map _
        _ = ‖P w - g w‖ := norm_sub_rev _ _
        _ ≤ K * (6 * ε) * ‖w‖ := hgclose w
        _ = (6 * K) * ε * ‖w‖ := by ring

private lemma patch_root_descent (v : E4) (hv : v ∈ H) (hbig : 2 < ‖v‖) :
    ∃ r ∈ R, ‖v - r‖ ≤ ‖v‖ - (1 / 2 : ℝ) := by
  have hpos : 0 < ‖v‖ := by linarith
  obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 v hv
  have hkgt : 1 < k := by
    have hprod : 0 < (‖v‖ - 2) * (‖v‖ + 2) :=
      mul_pos (by linarith) (by linarith)
    have hkr : (1 : ℝ) < (k : ℝ) := by
      nlinarith only [hk, hprod]
    exact_mod_cast hkr
  have hkge : (2 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 2 ≤ k by omega)
  have hnorm : (5 / 2 : ℝ) ≤ ‖v‖ := by
    by_contra hb
    have hb' : ‖v‖ < (5 / 2 : ℝ) := lt_of_not_ge hb
    have hprod :
        0 ≤ ((5 / 2 : ℝ) - ‖v‖) * ((5 / 2 : ℝ) + ‖v‖) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod, hkge, hk]
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨r, hr, hcos⟩ :=
    lemma_2_2_covering_cosine_proof (‖v‖⁻¹ • v) hunit
  have hcos' : (1 / √2 : ℝ) ≤
      ‖v‖⁻¹ * ((1 / 2 : ℝ) * inner ℝ v r) := by
    calc
      (1 / √2 : ℝ) ≤ (1 / 2 : ℝ) * (‖v‖⁻¹ * inner ℝ v r) := by
        simpa only [real_inner_smul_left, real_inner_smul_right] using hcos
      _ = ‖v‖⁻¹ * ((1 / 2 : ℝ) * inner ℝ v r) := by ring
  have hscaled : ‖v‖ * (1 / √2 : ℝ) ≤
      (1 / 2 : ℝ) * inner ℝ v r := by
    have hm := mul_le_mul_of_nonneg_left hcos' hpos.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] using hm
  have hsqrt : √(2 : ℝ) ≤ 3 / 2 := by
    nlinarith [
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      sq_nonneg (√(2 : ℝ) - 2)]
  have hfrac : (5 / 8 : ℝ) ≤ 1 / √2 := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).2
    nlinarith only [hsqrt]
  have hscaledLower :
      ‖v‖ * (5 / 8 : ℝ) ≤ ‖v‖ * (1 / √2 : ℝ) :=
    mul_le_mul_of_nonneg_left hfrac hpos.le
  have hinner : (5 / 4 : ℝ) * ‖v‖ ≤ inner ℝ v r := by
    linarith only [hscaled, hscaledLower]
  refine ⟨r, hr, ?_⟩
  have hsq : ‖v - r‖ ^ 2 ≤ (‖v‖ - (1 / 2 : ℝ)) ^ 2 := by
    rw [norm_sub_sq_real, hr.2]
    nlinarith only [hinner, hnorm]
  by_contra hnot
  have hgt : ‖v‖ - (1 / 2 : ℝ) < ‖v - r‖ := lt_of_not_ge hnot
  have hprod :
      0 < (‖v - r‖ - (‖v‖ - (1 / 2 : ℝ))) *
        (‖v - r‖ + (‖v‖ - (1 / 2 : ℝ))) :=
    mul_pos (by linarith) (by linarith)
  nlinarith only [hprod, hsq]

/-- A lattice vector admits a short root path whose vertices stay in its norm ball. -/
private lemma patch_root_path (v : E4) (hv : v ∈ H) :
    ∃ (N : ℕ) (w r : ℕ → E4),
      w 0 = 0 ∧ w N = v ∧ (N : ℝ) ≤ 2 * ‖v‖ ∧
      (∀ j : ℕ, j ≤ N → ‖w j‖ ≤ ‖v‖) ∧
      ∀ j : ℕ, j < N → r j ∈ R ∧ w (j + 1) = w j + r j := by
  have hmain : ∀ k : ℕ, ∀ v : E4, v ∈ H →
      ‖v‖ ^ 2 = 4 * (k : ℝ) →
      ∃ (N : ℕ) (w r : ℕ → E4),
        w 0 = 0 ∧ w N = v ∧ (N : ℝ) ≤ 2 * ‖v‖ ∧
        (∀ j : ℕ, j ≤ N → ‖w j‖ ≤ ‖v‖) ∧
        ∀ j : ℕ, j < N → r j ∈ R ∧ w (j + 1) = w j + r j := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv hk
      by_cases hv0 : v = 0
      · subst v
        refine ⟨0, (fun _ => 0), (fun _ => 0), rfl, rfl, ?_, ?_, ?_⟩
        · simp
        · intro j hj
          simp
        · intro j hj
          omega
      by_cases hv2 : ‖v‖ = 2
      · refine ⟨1, (fun j => if j = 0 then 0 else v), (fun _ => v),
          ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · norm_num [hv2]
        · intro j hj
          by_cases hj0 : j = 0
          · simpa only [if_pos hj0, norm_zero] using norm_nonneg v
          · simpa only [if_neg hj0] using (le_refl ‖v‖)
        · intro j hj
          have hj0 : j = 0 := by omega
          subst j
          refine ⟨⟨hv, hv2⟩, ?_⟩
          simp
      have hmin : 2 ≤ ‖v‖ := sec1_1_H_norms_proof.1 v hv hv0
      have hbig : 2 < ‖v‖ := by
        rcases lt_or_eq_of_le hmin with hlt | heq
        · exact hlt
        · exact False.elim (hv2 heq.symm)
      obtain ⟨a, ha, hreduce⟩ := patch_root_descent v hv hbig
      have hvsub : v - a ∈ H :=
        sec1_1_H_lattice_covolume_proof.2.1 v hv a ha.1
      obtain ⟨l, hl⟩ := sec1_1_H_norms_proof.2.1 (v - a) hvsub
      have hlkReal : (l : ℝ) < (k : ℝ) := by
        have hprod :
            0 < (‖v‖ - ‖v - a‖) * (‖v‖ + ‖v - a‖) :=
          mul_pos (by linarith) (by linarith [norm_nonneg (v - a)])
        nlinarith only [hprod, hk, hl]
      have hlk : l < k := by exact_mod_cast hlkReal
      obtain ⟨N, w, s, hw0, hwN, hNbound, hwnorm, hsteps⟩ :=
        ih l hlk (v - a) hvsub hl
      refine ⟨N + 1,
        (fun j => if j ≤ N then w j else v),
        (fun j => if j < N then s j else a), ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [if_pos (Nat.zero_le N)] using hw0
      · have hnot : ¬N + 1 ≤ N := by omega
        simp only [if_neg hnot]
      · simp only [Nat.cast_add, Nat.cast_one]
        linarith only [hNbound, hreduce]
      · intro j hj
        by_cases hjN : j ≤ N
        · simp only [if_pos hjN]
          exact (hwnorm j hjN).trans (by linarith only [hreduce])
        · simpa only [if_neg hjN] using (le_refl ‖v‖)
      · intro j hj
        by_cases hjN : j < N
        · obtain ⟨hsj, hwj⟩ := hsteps j hjN
          have hjle : j ≤ N := Nat.le_of_lt hjN
          have hjnext : j + 1 ≤ N := by omega
          refine ⟨?_, ?_⟩
          · simpa only [if_pos hjN] using hsj
          · simpa only [if_pos hjnext, if_pos hjle, if_pos hjN] using hwj
        · have hjeq : j = N := by omega
          subst j
          have hnot : ¬N + 1 ≤ N := by omega
          have hnotlt : ¬N < N := by omega
          refine ⟨?_, ?_⟩
          · simpa only [if_neg hnotlt] using ha
          · simp only [if_neg hnot, if_pos (le_refl N), if_neg hnotlt, hwN]
            abel
  obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 v hv
  exact hmain k v hv hk

/-- Around a calm site a frame extends to a patch of the lattice, with an error that grows like the square of the radius.
The site found carries a frame close to the given one. -/
theorem patch (h₀ C₀ : ℝ) (hh : 0 < h₀) (hC : 0 < C₀) : ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ Z G : Set E4,
    LocalCrystal h₀ C₀ Z G → ∀ p ∈ Z, ∀ M h : ℝ, 2 ≤ M → 0 ≤ h → h * M ^ 2 ≤ ρ → CalmBall Z G p (M + 4) h →
      ∀ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z p O (C₀ * h) → ∀ v ∈ H, ‖v‖ ≤ M →
        ∃ z ∈ Z, ‖z - p - O v‖ ≤ C * M ^ 2 * h ∧ ∃ O' : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z z O' (C₀ * h) ∧
          ∀ w : E4, ‖O' w - O w‖ ≤ C * M * h * ‖w‖ := by
  obtain ⟨δ, K, hδ, hK, hadj⟩ := frame_adjacent
  let B : ℝ := K * C₀
  have hB : 0 < B := mul_pos hK hC
  let D : ℝ := C₀ + 2 * B
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hCD : C₀ ≤ D := by
    dsimp [D]
    linarith
  have hBD : B ≤ D := by
    dsimp [D]
    linarith
  let C : ℝ := 4 * D + 2 * B + 1
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hClower : 4 * D ≤ C := by
    dsimp [C]
    linarith
  have hBlower : 2 * B ≤ C := by
    dsimp [C]
    linarith
  refine ⟨min h₀ (min (δ / C₀) ((1 / 100 : ℝ) / C)), C,
    ?_, hCpos, ?_⟩
  · exact lt_min hh
      (lt_min (div_pos hδ hC) (div_pos (by norm_num) hCpos))
  · intro Z G hZG p hp M h hM hh0 hsmall hcalm O hO v hv hvM
    have hM0 : 0 ≤ M := by linarith
    have hMsq : 1 ≤ M ^ 2 := by nlinarith
    have hle : h ≤ h * M ^ 2 :=
      le_mul_of_one_le_right hh0 hMsq
    have hhsmall : h ≤ h₀ :=
      hle.trans (hsmall.trans (min_le_left _ _))
    have hδbound : h * M ^ 2 ≤ δ / C₀ :=
      hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεsmall : C₀ * h ≤ δ := by
      have hb : h ≤ δ / C₀ := hle.trans hδbound
      calc
        C₀ * h = h * C₀ := mul_comm _ _
        _ ≤ δ := (le_div_iff₀ hC).mp hb
    have herrbound : h * M ^ 2 ≤ (1 / 100 : ℝ) / C :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have herror : C * M ^ 2 * h ≤ (1 / 100 : ℝ) := by
      calc
        C * M ^ 2 * h = (h * M ^ 2) * C := by ring
        _ ≤ 1 / 100 := (le_div_iff₀ hCpos).mp herrbound
    obtain ⟨N, w, r, hw0, hwN, hNnorm, hwnorm, hpath⟩ :=
      patch_root_path v hv
    have hNM : (N : ℝ) ≤ 2 * M :=
      hNnorm.trans (mul_le_mul_of_nonneg_left hvM (by norm_num))
    have hwbound (j : ℕ) (hj : j ≤ N) : ‖w j‖ ≤ M :=
      (hwnorm j hj).trans hvM
    have hbound (k : ℕ) (hk : k ≤ N) :
        D * (k : ℝ) ^ 2 * h ≤ C * M ^ 2 * h := by
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      have hkM : (k : ℝ) ≤ 2 * M := hkN.trans hNM
      have hksq : (k : ℝ) ^ 2 ≤ (2 * M) ^ 2 := by
        have hprod : 0 ≤ (2 * M - (k : ℝ)) * (2 * M + (k : ℝ)) :=
          mul_nonneg (by linarith) (by positivity)
        nlinarith only [hprod]
      calc
        D * (k : ℝ) ^ 2 * h ≤ D * (2 * M) ^ 2 * h :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hksq hD.le) hh0
        _ = (4 * D) * M ^ 2 * h := by ring
        _ ≤ C * M ^ 2 * h :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hClower (sq_nonneg M)) hh0
    have hstates : ∀ n : ℕ, n ≤ N →
        ∃ z ∈ Z, ‖z - p - O (w n)‖ ≤ D * (n : ℝ) ^ 2 * h ∧
          ∃ Q : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z z Q (C₀ * h) ∧
            ∀ u : E4, ‖Q u - O u‖ ≤ (n : ℝ) * B * h * ‖u‖ := by
      intro n
      induction n with
      | zero =>
          intro _
          refine ⟨p, hp, ?_, O, hO, ?_⟩
          · simp [hw0]
          · intro u
            simp
      | succ n ih =>
          intro hn
          have hnprev : n ≤ N := (Nat.le_succ n).trans hn
          have hnlt : n < N := Nat.lt_of_succ_le hn
          obtain ⟨z, hz, hzerr, Q, hQ, hQclose⟩ := ih hnprev
          obtain ⟨hr, hwr⟩ := hpath n hnlt
          obtain ⟨z', hz', hstep⟩ := hQ (r n) hr
          have hposnext :
              ‖z' - p - O (w (n + 1))‖ ≤
                D * ((n + 1 : ℕ) : ℝ) ^ 2 * h := by
            calc
              ‖z' - p - O (w (n + 1))‖ =
                  ‖((z' - z - Q (r n)) + (z - p - O (w n))) +
                    (Q (r n) - O (r n))‖ := by
                rw [hwr, map_add]
                congr 1
                abel
              _ ≤ ‖(z' - z - Q (r n)) + (z - p - O (w n))‖ +
                    ‖Q (r n) - O (r n)‖ := norm_add_le _ _
              _ ≤ (‖z' - z - Q (r n)‖ + ‖z - p - O (w n)‖) +
                    ‖Q (r n) - O (r n)‖ :=
                add_le_add (norm_add_le _ _) le_rfl
              _ ≤ (C₀ * h + D * (n : ℝ) ^ 2 * h) +
                    ((n : ℝ) * B * h * ‖r n‖) :=
                add_le_add (add_le_add hstep hzerr) (hQclose (r n))
              _ = C₀ * h + D * (n : ℝ) ^ 2 * h +
                    (n : ℝ) * B * h * 2 := by rw [hr.2]
              _ ≤ D * ((n + 1 : ℕ) : ℝ) ^ 2 * h := by
                simp only [Nat.cast_add, Nat.cast_one]
                have ha : 0 ≤ (D - C₀) * h :=
                  mul_nonneg (sub_nonneg.mpr hCD) hh0
                have hb : 0 ≤ (D - B) * (n : ℝ) * h :=
                  mul_nonneg
                    (mul_nonneg (sub_nonneg.mpr hBD) (Nat.cast_nonneg n)) hh0
                nlinarith only [ha, hb]
          have htotalnext :
              D * ((n + 1 : ℕ) : ℝ) ^ 2 * h ≤ (1 / 100 : ℝ) :=
            (hbound (n + 1) hn).trans herror
          have hOnorm : ‖O (w (n + 1))‖ ≤ M := by
            rw [O.norm_map]
            exact hwbound (n + 1) hn
          have hnewdist : ‖z' - p‖ ≤ M + 1 := by
            calc
              ‖z' - p‖ = ‖(z' - p - O (w (n + 1))) + O (w (n + 1))‖ := by
                congr 1
                abel
              _ ≤ ‖z' - p - O (w (n + 1))‖ + ‖O (w (n + 1))‖ :=
                norm_add_le _ _
              _ ≤ D * ((n + 1 : ℕ) : ℝ) ^ 2 * h + M :=
                add_le_add hposnext hOnorm
              _ ≤ M + 1 := by linarith
          have hz'G : z' ∈ G :=
            (hcalm z' hz' (by linarith)).1
          have hcalm' : CalmBall Z G z' 3 h := by
            intro x hx hxnear
            apply hcalm x hx
            calc
              ‖x - p‖ = ‖(x - z') + (z' - p)‖ := by
                congr 1
                abel
              _ ≤ ‖x - z'‖ + ‖z' - p‖ := norm_add_le _ _
              _ ≤ M + 4 := by linarith
          obtain ⟨Q', hQ'⟩ :=
            hZG.frame z' hz'G h hh0 hhsmall hcalm'
          obtain ⟨Q'', hQ'', hQstep⟩ :=
            hadj Z z z' (r n) (C₀ * h) (mul_nonneg hC.le hh0)
              hεsmall hZG.sep hz hz' hr (hZG.card z' hz'G)
              Q Q' hQ hstep hQ'
          refine ⟨z', hz', hposnext, Q'', hQ'', ?_⟩
          intro u
          calc
            ‖Q'' u - O u‖ = ‖(Q'' u - Q u) + (Q u - O u)‖ := by
              congr 1
              abel
            _ ≤ ‖Q'' u - Q u‖ + ‖Q u - O u‖ := norm_add_le _ _
            _ ≤ K * (C₀ * h) * ‖u‖ + (n : ℝ) * B * h * ‖u‖ :=
              add_le_add (hQstep u) (hQclose u)
            _ = ((n + 1 : ℕ) : ℝ) * B * h * ‖u‖ := by
              simp only [Nat.cast_add, Nat.cast_one]
              dsimp [B]
              ring
    obtain ⟨z, hz, hzerr, Q, hQ, hQclose⟩ := hstates N le_rfl
    refine ⟨z, hz, ?_, Q, hQ, ?_⟩
    · rw [hwN] at hzerr
      exact hzerr.trans (hbound N le_rfl)
    · intro u
      calc
        ‖Q u - O u‖ ≤ (N : ℝ) * B * h * ‖u‖ := hQclose u
        _ ≤ (2 * M) * B * h * ‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hNM hB.le) hh0) (norm_nonneg u)
        _ = (2 * B) * M * h * ‖u‖ := by ring
        _ ≤ C * M * h * ‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBlower hM0) hh0) (norm_nonneg u)

/-- The patch reaches every point of `Z` in a slightly smaller ball. -/
theorem patch_cover (h₀ C₀ : ℝ) (hh : 0 < h₀) (hC : 0 < C₀) : ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ Z G : Set E4,
    LocalCrystal h₀ C₀ Z G → ∀ p ∈ Z, ∀ M h : ℝ, 2 ≤ M → 0 ≤ h → h * M ^ 2 ≤ ρ → CalmBall Z G p (M + 4) h →
      ∀ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z p O (C₀ * h) → ∀ z ∈ Z, ‖z - p‖ ≤ M - 2 →
        ∃ v ∈ H, ‖v‖ ≤ M ∧ ‖z - p - O v‖ ≤ C * M ^ 2 * h := by
  obtain ⟨ρ, C, hρ, hCpos, hpatch⟩ := patch h₀ C₀ hh hC
  refine ⟨min ρ ((1 / 100 : ℝ) / C), C, ?_, hCpos, ?_⟩
  · exact lt_min hρ (div_pos (by norm_num) hCpos)
  · intro Z G hZG p hp M h hM hh0 hsmall hcalm O hO z hz hzM
    have hsmallρ : h * M ^ 2 ≤ ρ :=
      le_trans hsmall (min_le_left _ _)
    have hsmallC : h * M ^ 2 ≤ (1 / 100 : ℝ) / C :=
      le_trans hsmall (min_le_right _ _)
    have herror : C * M ^ 2 * h ≤ (1 / 100 : ℝ) := by
      calc
        C * M ^ 2 * h = (h * M ^ 2) * C := by ring
        _ ≤ 1 / 100 := (le_div_iff₀ hCpos).mp hsmallC
    have hsqrt : √(2 : ℝ) ≤ 3 / 2 := by
      nlinarith [
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        sq_nonneg (√(2 : ℝ) - 2)]
    obtain ⟨v, hv, hdist⟩ :=
      sec1_1_H_covering_radius_proof.1 (O.symm (z - p))
    have hvdist : ‖O.symm (z - p) - v‖ ≤ √2 := by
      simpa only [dist_eq_norm] using hdist
    have hvM : ‖v‖ ≤ M := by
      calc
        ‖v‖ = ‖O.symm (z - p) - (O.symm (z - p) - v)‖ := by
          congr 1
          abel
        _ ≤ ‖O.symm (z - p)‖ + ‖O.symm (z - p) - v‖ :=
          norm_sub_le _ _
        _ = ‖z - p‖ + ‖O.symm (z - p) - v‖ := by
          rw [O.symm.norm_map]
        _ ≤ (M - 2) + √2 := add_le_add hzM hvdist
        _ ≤ M := by linarith
    obtain ⟨z', hz', herr, _⟩ :=
      hpatch Z G hZG p hp M h hM hh0 hsmallρ hcalm O hO v hv hvM
    have hnear : ‖z - p - O v‖ ≤ √2 := by
      calc
        ‖z - p - O v‖ = ‖O (O.symm (z - p) - v)‖ := by
          rw [map_sub, O.apply_symm_apply]
        _ = ‖O.symm (z - p) - v‖ := O.norm_map _
        _ ≤ √2 := hvdist
    have hclose : ‖z' - z‖ < 9 / 5 := by
      calc
        ‖z' - z‖ = ‖(z' - p - O v) - (z - p - O v)‖ := by
          congr 1
          abel
        _ ≤ ‖z' - p - O v‖ + ‖z - p - O v‖ :=
          norm_sub_le _ _
        _ ≤ (1 / 100 : ℝ) + √2 :=
          add_le_add (herr.trans herror) hnear
        _ < 9 / 5 := by linarith
    have heq : z' = z := by
      by_contra hne
      exact (not_le_of_gt hclose)
        (hZG.sep z hz z' hz' (fun heq => hne heq.symm))
    refine ⟨v, hv, hvM, ?_⟩
    simpa only [heq] using herr

/-- If all contact lengths are exactly `2` the set is a rigid motion of `H`. -/
theorem rigid_of_exact (h₀ C₀ : ℝ) (hh : 0 < h₀) (hC : 0 < C₀) (Z : Set E4) (hZ : LocalCrystal h₀ C₀ Z Z)
    (hne : Z.Nonempty) (hexact : ∀ p ∈ Z, ∀ q ∈ nbrs Z p, ‖q - p‖ = 2) : ∃ f : E4 ≃ᵢ E4, Z = f '' H := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, hpatch⟩ := patch h₀ C₀ hh hC
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, hcover⟩ := patch_cover h₀ C₀ hh hC
  obtain ⟨p, hp⟩ := hne
  have hcalm : ∀ ρ : ℝ, CalmBall Z Z p ρ 0 := by
    intro ρ x hx _
    refine ⟨hx, ?_⟩
    intro q hq
    rw [hexact x hx q hq]
    norm_num
  obtain ⟨O, hO⟩ :=
    hZ.frame p hp 0 (by norm_num) hh.le (hcalm 3)
  let f : E4 ≃ᵢ E4 :=
    O.toIsometryEquiv.trans (IsometryEquiv.addLeft p)
  have hf (v : E4) : f v = p + O v := by
    rfl
  refine ⟨f, ?_⟩
  apply Set.Subset.antisymm
  · intro z hz
    let M : ℝ := max 2 (‖z - p‖ + 2)
    have hM : 2 ≤ M := le_max_left _ _
    have hzM : ‖z - p‖ ≤ M - 2 := by
      have hb : ‖z - p‖ + 2 ≤ M := le_max_right _ _
      linarith
    have hsmall : (0 : ℝ) * M ^ 2 ≤ ρ₂ := by
      simpa only [zero_mul] using hρ₂.le
    obtain ⟨v, hv, _, herr⟩ :=
      hcover Z Z hZ p hp M 0 hM (by norm_num) hsmall
        (hcalm (M + 4)) O hO z hz hzM
    have hzero : z - p - O v = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm
      · simpa only [mul_zero] using herr
      · exact norm_nonneg _
    have hsub : z - p = O v := sub_eq_zero.mp hzero
    refine ⟨v, hv, ?_⟩
    rw [hf, ← hsub]
    abel
  · rintro _ ⟨v, hv, rfl⟩
    let M : ℝ := max 2 ‖v‖
    have hM : 2 ≤ M := le_max_left _ _
    have hvM : ‖v‖ ≤ M := le_max_right _ _
    have hsmall : (0 : ℝ) * M ^ 2 ≤ ρ₁ := by
      simpa only [zero_mul] using hρ₁.le
    obtain ⟨z, hz, herr, _⟩ :=
      hpatch Z Z hZ p hp M 0 hM (by norm_num) hsmall
        (hcalm (M + 4)) O hO v hv hvM
    have hzero : z - p - O v = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm
      · simpa only [mul_zero] using herr
      · exact norm_nonneg _
    have hsub : z - p = O v := sub_eq_zero.mp hzero
    have heq : f v = z := by
      rw [hf, ← hsub]
      abel
    rw [heq]
    exact hz

end D4Crystallization
