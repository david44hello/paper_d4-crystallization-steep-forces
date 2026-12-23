-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.LocalCrystal
public import D4Crystallization.Core.ConeVolume
public import D4Crystallization.Core.SmallSets
public import Mathlib.Tactic

/-!
# The truncated Voronoi volume at a calm site
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma coe_fnbrs_eq (Z : Finset E4) (p : E4) :
    (fnbrs Z p : Set E4) = nbrs (Z : Set E4) p := by
  ext q
  simp [fnbrs, nbrs]

private lemma quartic_supporting_line (d : ℝ) :
    (1 : ℝ) / 3 + (2 / 3) * (d - 2) ≤ (d / 2) ^ 4 / 3 := by
  have hpoly : 0 ≤ (d - 2) ^ 2 * ((d + 2) ^ 2 + 8) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith

private lemma contact_linear_le_quartic (Z : Finset E4) (p : E4)
    (hcard : (fnbrs Z p).card = 24) :
    8 + 2 / 3 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ≤
      ∑ q ∈ fnbrs Z p, (‖q - p‖ / 2) ^ 4 / 3 := by
  have hsum :
      (∑ q ∈ fnbrs Z p, ((1 : ℝ) / 3 + (2 / 3) * (‖q - p‖ - 2))) ≤
        ∑ q ∈ fnbrs Z p, (‖q - p‖ / 2) ^ 4 / 3 :=
    Finset.sum_le_sum fun q _ => quartic_supporting_line ‖q - p‖
  calc
    8 + 2 / 3 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) =
        ∑ q ∈ fnbrs Z p,
          ((1 : ℝ) / 3 + (2 / 3) * (‖q - p‖ - 2)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hcard]
      norm_num
    _ ≤ ∑ q ∈ fnbrs Z p, (‖q - p‖ / 2) ^ 4 / 3 := hsum

/-- The covering cosine estimate, expressed as a squared-distance bound. -/
private lemma covering_root_distance (v : E4) (hv : 0 < ‖v‖) :
    ∃ r ∈ R, ‖v - r‖ ^ 2 ≤ ‖v‖ ^ 2 + 4 - 2 * √2 * ‖v‖ := by
  have hu : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
      inv_mul_cancel₀ (ne_of_gt hv)]
  obtain ⟨r, hr, hinner⟩ :=
    lemma_2_2_covering_cosine_proof ((‖v‖⁻¹ : ℝ) • v) hu
  have hsqrt : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hinv : (1 : ℝ) / √2 = √2 / 2 := by
    apply (div_eq_iff (ne_of_gt hsqrt)).2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hmul :
      ‖v‖ * ⟪(‖v‖⁻¹ : ℝ) • v, (1 / 2 : ℝ) • r⟫_ℝ =
        (1 / 2 : ℝ) * ⟪v, r⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hv), one_mul]
  have hscaled := mul_le_mul_of_nonneg_left hinner (norm_nonneg v)
  rw [hinv, hmul] at hscaled
  have hroot : √2 * ‖v‖ ≤ ⟪v, r⟫_ℝ := by
    nlinarith only [hscaled]
  have hrnorm : ‖r‖ = 2 := hr.2
  refine ⟨r, hr, ?_⟩
  rw [norm_sub_sq_real, hrnorm]
  nlinarith only [hroot]

/-- A sufficiently accurate frame point is a contact neighbor of the center. -/
private lemma frame_point_contact (Z : Finset E4) (p : E4)
    (δ : ℝ) (hδsmall : δ ≤ 1 / 100)
    (O : E4 ≃ₗᵢ[ℝ] E4) (r : E4) (hr : r ∈ R)
    (y : E4) (hy : y ∈ Z) (hyclose : ‖y - p - O r‖ ≤ δ) :
    y ∈ fnbrs Z p ∧ ‖y - p‖ ≤ 6 := by
  have hOr : ‖O r‖ = 2 := by
    rw [O.norm_map]
    exact hr.2
  have hyupper : ‖y - p‖ ≤ δ + 2 := by
    calc
      ‖y - p‖ = ‖(y - p - O r) + O r‖ := by
        congr 1
        abel
      _ ≤ ‖y - p - O r‖ + ‖O r‖ := norm_add_le _ _
      _ ≤ δ + 2 := add_le_add hyclose (le_of_eq hOr)
  have hyne : y ≠ p := by
    intro hyp
    have hbad : (2 : ℝ) ≤ δ := by
      simpa [hyp, hOr] using hyclose
    linarith
  constructor
  · simp only [fnbrs, Finset.mem_filter]
    exact ⟨hy, hyne, by linarith⟩
  · linarith

/-- Distinct roots are at least distance two apart. -/
private lemma roots_separated (r s : E4) (hr : r ∈ R) (hs : s ∈ R)
    (hrs : r ≠ s) :
    2 ≤ ‖r - s‖ := by
  apply sec1_1_H_norms_proof.1
  · exact sec1_1_H_lattice_covolume_proof.2.1 r hr.1 s hs.1
  · exact sub_ne_zero.mpr hrs

/-- An accurate frame labels all 24 contact neighbors, without repetition. -/
private lemma frame_contact_labeling (Z : Finset E4) (p : E4)
    (δ : ℝ) (hδsmall : δ ≤ 1 / 100)
    (hcard : (fnbrs Z p).card = 24)
    (O : E4 ≃ₗᵢ[ℝ] E4) (hO : IsFrame (Z : Set E4) p O δ) :
    ∃ f : E4 → E4,
      Set.InjOn f R ∧
      (fnbrs Z p : Set E4) = f '' R ∧
      ∀ r ∈ R, f r ∈ fnbrs Z p ∧ ‖f r - p - O r‖ ≤ δ := by
  let f : E4 → E4 :=
    fun r => if hr : r ∈ R then Classical.choose (hO r hr) else p
  have hf : ∀ r ∈ R, f r ∈ fnbrs Z p ∧ ‖f r - p - O r‖ ≤ δ := by
    intro r hr
    have hspec : f r ∈ Z ∧ ‖f r - p - O r‖ ≤ δ := by
      simpa only [f, dif_pos hr, Finset.mem_coe] using
        Classical.choose_spec (hO r hr)
    exact ⟨(frame_point_contact Z p δ hδsmall O r hr
      (f r) hspec.1 hspec.2).1, hspec.2⟩
  have hinj : Set.InjOn f R := by
    intro r hr s hs heq
    by_contra hrs
    have hlower : 2 ≤ ‖O r - O s‖ := by
      rw [← map_sub, O.norm_map]
      exact roots_separated r s hr hs hrs
    have hupper : ‖O r - O s‖ ≤ δ + δ := by
      calc
        ‖O r - O s‖ =
            ‖(f s - p - O s) - (f r - p - O r)‖ := by
          rw [heq]
          congr 1
          abel
        _ ≤ ‖f s - p - O s‖ + ‖f r - p - O r‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add (hf s hs).2 (hf r hr).2
    linarith
  have hRfinite : R.Finite :=
    Set.finite_of_ncard_pos (by
      rw [eq_1_3_root_shell_proof.2]
      norm_num)
  let t : Finset E4 := hRfinite.toFinset
  have ht (r : E4) : r ∈ t ↔ r ∈ R := by
    simp [t]
  have htcard : t.card = 24 := by
    change hRfinite.toFinset.card = 24
    rw [← Set.ncard_eq_toFinset_card R hRfinite]
    exact eq_1_3_root_shell_proof.2
  have hcardim : (t.image f).card = t.card := by
    apply Finset.card_image_iff.mpr
    intro r hr s hs heq
    exact hinj ((ht r).mp hr) ((ht s).mp hs) heq
  have himage : t.image f = fnbrs Z p := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      exact (hf r ((ht r).mp hr)).1
    · simpa only [hcard, hcardim, htcard] using (le_refl (24 : ℕ))
  refine ⟨f, hinj, ?_, hf⟩
  ext q
  change q ∈ fnbrs Z p ↔ ∃ r ∈ R, f r = q
  rw [← himage, Finset.mem_image]
  simp only [ht]

/-- Normalization costs at most half the length error and half the vector error. -/
private lemma normalized_vector_close (v r : E4) (δ : ℝ)
    (hv : 0 < ‖v‖) (hstrain : |‖v‖ - 2| ≤ δ) (hclose : ‖v - r‖ ≤ δ) :
    ‖(‖v‖⁻¹ : ℝ) • v - (1 / 2 : ℝ) • r‖ ≤ δ := by
  have hrad :
      ‖(‖v‖⁻¹ : ℝ) • v - (1 / 2 : ℝ) • v‖ ≤ δ / 2 := by
    calc
      ‖(‖v‖⁻¹ : ℝ) • v - (1 / 2 : ℝ) • v‖ =
          |‖v‖⁻¹ - (1 / 2 : ℝ)| * ‖v‖ := by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      _ = |(‖v‖⁻¹ - (1 / 2 : ℝ)) * ‖v‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg v)]
      _ = |1 - ‖v‖ / 2| := by
        congr 1
        rw [sub_mul, inv_mul_cancel₀ (ne_of_gt hv)]
        ring
      _ = |‖v‖ - 2| / 2 := by
        rw [show (1 : ℝ) - ‖v‖ / 2 = -(‖v‖ - 2) / 2 by ring,
          abs_div, abs_neg]
        norm_num
      _ ≤ δ / 2 := by
        linarith only [hstrain]
  have hhalf : ‖(1 / 2 : ℝ) • (v - r)‖ ≤ δ / 2 := by
    calc
      ‖(1 / 2 : ℝ) • (v - r)‖ = (1 / 2 : ℝ) * ‖v - r‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      _ ≤ δ / 2 := by
        linarith only [hclose]
  calc
    ‖(‖v‖⁻¹ : ℝ) • v - (1 / 2 : ℝ) • r‖ =
        ‖((‖v‖⁻¹ : ℝ) • v - (1 / 2 : ℝ) • v) +
          (1 / 2 : ℝ) • (v - r)‖ := by
      congr 1
      rw [smul_sub]
      abel
    _ ≤ ‖(‖v‖⁻¹ : ℝ) • v - (1 / 2 : ℝ) • v‖ +
        ‖(1 / 2 : ℝ) • (v - r)‖ := norm_add_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hrad hhalf
    _ = δ := by ring

/-- The scalar calculation behind the exclusion of additional nearby sites. -/
private lemma noncontact_gap_scalar (δ d a b : ℝ)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1) (hd : 1 ≤ d)
    (ha : 0 ≤ a) (haupper : a ≤ 5) (hb : 0 ≤ b)
    (hlower : 2 - δ ≤ b) (hupper : b ≤ a + δ)
    (hquad : a ^ 2 ≤ d ^ 2 + 4 - 2 * √2 * d) :
    √8 - 100 * δ ≤ d := by
  have hlower_sq : (2 - δ) ^ 2 ≤ b ^ 2 := by
    have hsum : 0 ≤ b + (2 - δ) := by
      linarith only [hb, hδsmall]
    have hprod := mul_nonneg (sub_nonneg.mpr hlower) hsum
    nlinarith only [hprod]
  have hupper_sq : b ^ 2 ≤ (a + δ) ^ 2 := by
    have hsum : 0 ≤ a + δ + b := by
      linarith only [ha, hδ, hb]
    have hprod := mul_nonneg (sub_nonneg.mpr hupper) hsum
    nlinarith only [hprod]
  have haδ : a * δ ≤ 5 * δ := by
    have hprod := mul_nonneg (sub_nonneg.mpr haupper) hδ
    nlinarith only [hprod]
  have hsqrt8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hgap_quad : d * (√8 - d) ≤ 14 * δ := by
    rw [hsqrt8]
    nlinarith only [hlower_sq, hupper_sq, hquad, haδ]
  by_cases hgap : d ≤ √8
  · have hprod := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hgap)
    nlinarith only [hprod, hgap_quad, hδ]
  · have hstrict : √8 < d := lt_of_not_ge hgap
    linarith only [hstrict, hδ]

/--
A point outside the contact shell is at distance at least `√8 - O(δ)`.
Only the contact-length control near the frame points is used here.
-/
private lemma framed_noncontact_gap (Z : Finset E4) (p : E4)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 100)
    (hstrain : ∀ x ∈ Z, ‖x - p‖ ≤ 6 →
      ∀ q ∈ fnbrs Z x, |‖q - x‖ - 2| ≤ δ)
    (O : E4 ≃ₗᵢ[ℝ] E4) (hO : IsFrame (Z : Set E4) p O δ)
    (z : E4) (hz : z ∈ Z) (hzp : z ≠ p) (hznot : z ∉ fnbrs Z p) :
    √8 - 100 * δ ≤ ‖z - p‖ := by
  have hzfar : 12 / 5 ≤ ‖z - p‖ := by
    by_contra hn
    apply hznot
    simp only [fnbrs, Finset.mem_filter]
    exact ⟨hz, hzp, lt_of_not_ge hn⟩
  by_cases hzlarge : 3 ≤ ‖z - p‖
  · have hsqrt8 : √(8 : ℝ) ≤ 3 := by
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
      nlinarith [sq_nonneg (√(8 : ℝ) - 3)]
    linarith only [hsqrt8, hzlarge, hδ]
  have hzsmall : ‖z - p‖ ≤ 3 := by
    linarith only [hzlarge]
  have hvnorm : ‖O.symm (z - p)‖ = ‖z - p‖ := O.symm.norm_map _
  obtain ⟨r, hr, hideal_sq⟩ :=
    covering_root_distance (O.symm (z - p)) (by
      rw [hvnorm]
      linarith only [hzfar])
  obtain ⟨y, hy, hyclose⟩ := hO r hr
  obtain ⟨hynbr, hyp6⟩ :=
    frame_point_contact Z p δ hδsmall O r hr y hy hyclose
  have hzy : z ≠ y := by
    intro h
    apply hznot
    simpa only [h] using hynbr
  have hzy_lower : 2 - δ ≤ ‖z - y‖ := by
    by_cases hclose : ‖z - y‖ < 12 / 5
    · have hznbr : z ∈ fnbrs Z y := by
        simp only [fnbrs, Finset.mem_filter]
        exact ⟨hz, hzy, hclose⟩
      have hlen := (abs_le.mp (hstrain y hy hyp6 z hznbr)).1
      linarith only [hlen]
    · have hlarge : 12 / 5 ≤ ‖z - y‖ := le_of_not_gt hclose
      linarith only [hlarge, hδ]
  have hideal :
      ‖z - p - O r‖ = ‖O.symm (z - p) - r‖ := by
    calc
      ‖z - p - O r‖ = ‖O (O.symm (z - p) - r)‖ := by
        rw [map_sub, O.apply_symm_apply]
      _ = ‖O.symm (z - p) - r‖ := O.norm_map _
  have hdist :
      ‖z - y‖ ≤ ‖O.symm (z - p) - r‖ + δ := by
    calc
      ‖z - y‖ = ‖(z - p - O r) - (y - p - O r)‖ := by
        congr 1
        abel
      _ ≤ ‖z - p - O r‖ + ‖y - p - O r‖ := norm_sub_le _ _
      _ ≤ ‖O.symm (z - p) - r‖ + δ := by
        rw [hideal]
        exact add_le_add le_rfl hyclose
  have hrnorm : ‖r‖ = 2 := hr.2
  have hideal_upper : ‖O.symm (z - p) - r‖ ≤ 5 := by
    have ht := norm_sub_le (O.symm (z - p)) r
    rw [hvnorm, hrnorm] at ht
    linarith only [ht, hzsmall]
  rw [hvnorm] at hideal_sq
  exact noncontact_gap_scalar δ ‖z - p‖ ‖O.symm (z - p) - r‖ ‖z - y‖
    hδ (by linarith only [hδsmall]) (by linarith only [hzfar])
    (norm_nonneg _) hideal_upper (norm_nonneg _) hzy_lower hdist hideal_sq

/-- The maximizing root controls the radial coordinate throughout its cone. -/
private lemma rootCone_inner_lower (x r : E4) (hr : r ∈ R)
    (hx : x ∈ rootCone r) :
    √2 * ‖x‖ ≤ ⟪x, r⟫_ℝ := by
  by_cases hxzero : x = 0
  · simp [hxzero]
  obtain ⟨s, hs, hdist⟩ :=
    covering_root_distance x (norm_pos_iff.mpr hxzero)
  have hsnorm : ‖s‖ = 2 := hs.2
  rw [norm_sub_sq_real, hsnorm] at hdist
  have hmax : ⟪x, s⟫_ℝ ≤ ⟪x, r⟫_ℝ := hx s hs
  nlinarith only [hdist, hmax]

/-- On the ball of radius two, an error `δ` in the normal costs at most `2δ`. -/
private lemma normal_inner_error (x r n : E4) (δ : ℝ)
    (hx : ‖x‖ ≤ 2) (hn : ‖n - (1 / 2 : ℝ) • r‖ ≤ δ) :
    |⟪x, n⟫_ℝ - (1 / 2 : ℝ) * ⟪x, r⟫_ℝ| ≤ 2 * δ := by
  have h := abs_real_inner_le_norm x (n - (1 / 2 : ℝ) • r)
  rw [inner_sub_right, real_inner_smul_right] at h
  exact h.trans (mul_le_mul hx hn (norm_nonneg _) (by norm_num))

/-- Every sufficiently small perturbation of a root pyramid stays in a fixed ball. -/
private lemma pyramid_point_bounds (δ d : ℝ)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 100)
    (r n : E4) (hr : r ∈ R)
    (hn : ‖n - (1 / 2 : ℝ) • r‖ ≤ δ)
    (hd : |d - 2| ≤ δ)
    (x : E4) (hx : x ∈ rootCone r) (hcut : ⟪x, n⟫_ℝ ≤ d / 2) :
    ‖x‖ ≤ 2 ∧ ⟪x, r⟫_ℝ ≤ 2 + 5 * δ := by
  have hsqrt : (7 / 5 : ℝ) ≤ √2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hnonneg := Real.sqrt_nonneg (2 : ℝ)
    nlinarith only [hsq, hnonneg]
  have hroot : (7 / 5 : ℝ) * ‖x‖ ≤ ⟪x, r⟫_ℝ :=
    (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg x)).trans
      (rootCone_inner_lower x r hr hx)
  have herr :
      |⟪x, n⟫_ℝ - (1 / 2 : ℝ) * ⟪x, r⟫_ℝ| ≤ ‖x‖ * δ := by
    have h := abs_real_inner_le_norm x (n - (1 / 2 : ℝ) • r)
    rw [inner_sub_right, real_inner_smul_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg x))
  have hδx : ‖x‖ * δ ≤ ‖x‖ * (1 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_left hδsmall (norm_nonneg x)
  have hdhigh : d - 2 ≤ δ := (abs_le.mp hd).2
  have hxbound : ‖x‖ ≤ 2 := by
    have hlow := (abs_le.mp herr).1
    nlinarith only [hlow, hdhigh, hcut, hδsmall, hδx, hroot]
  have herrtwo := normal_inner_error x r n δ hxbound hn
  refine ⟨hxbound, ?_⟩
  have hlow := (abs_le.mp herrtwo).1
  linarith only [hlow, hdhigh, hcut]

/--
Crossing another contact halfspace inside a pyramid forces the point into
the two slabs used in `ridge_volume`. Opposite roots cannot cause such a crossing.
-/
private lemma pyramid_crossing_ridge (δ dr ds : ℝ)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 100)
    (r s nr ns : E4) (hr : r ∈ R) (hs : s ∈ R)
    (hnr : ‖nr - (1 / 2 : ℝ) • r‖ ≤ δ)
    (hns : ‖ns - (1 / 2 : ℝ) • s‖ ≤ δ)
    (hdr : |dr - 2| ≤ δ) (hds : |ds - 2| ≤ δ)
    (x : E4) (hx : x ∈ rootCone r)
    (hxr : ⟪x, nr⟫_ℝ ≤ dr / 2)
    (hxs : ds / 2 < ⟪x, ns⟫_ℝ) :
    s ≠ -r ∧ ‖x‖ ≤ 3 ∧
      |⟪x, r - s⟫_ℝ| ≤ 100 * δ ∧
      |⟪x, r⟫_ℝ - 2| ≤ 100 * δ := by
  obtain ⟨hxnorm, hrootupper⟩ :=
    pyramid_point_bounds δ dr hδ hδsmall r nr hr hnr hdr x hx hxr
  have herrs := normal_inner_error x s ns δ hxnorm hns
  have herrorupper := (abs_le.mp herrs).2
  have hdslow := (abs_le.mp hds).1
  have hslower : 2 - 5 * δ < ⟪x, s⟫_ℝ := by
    linarith only [herrorupper, hdslow, hxs]
  have hmax : ⟪x, s⟫_ℝ ≤ ⟪x, r⟫_ℝ := hx s hs
  have htrans : s ≠ -r := by
    intro hsneg
    have hneg : ⟪x, s⟫_ℝ = -⟪x, r⟫_ℝ := by
      rw [hsneg, inner_neg_right]
    linarith only [hδsmall, hslower, hmax, hneg]
  refine ⟨htrans, hxnorm.trans (by norm_num), ?_, ?_⟩
  · rw [inner_sub_right, abs_of_nonneg (sub_nonneg.mpr hmax)]
    linarith only [hrootupper, hslower, hδ]
  · rw [abs_le]
    constructor <;> linarith only [hrootupper, hslower, hmax, hδ]

/-- The supporting halfspace of a unit normal is a Voronoi halfspace. -/
private lemma unit_cut_norm_le (x n : E4) (d : ℝ)
    (hn : ‖n‖ = 1) (hd : 0 ≤ d) (hcut : ⟪x, n⟫_ℝ ≤ d / 2) :
    ‖x‖ ≤ ‖x - d • n‖ := by
  have hexp := norm_sub_sq_real x (d • n)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, hn,
    real_inner_smul_right] at hexp
  have hprod := mul_nonneg hd (sub_nonneg.mpr hcut)
  have hsq : ‖x‖ ^ 2 ≤ ‖x - d • n‖ ^ 2 := by
    nlinarith only [hexp, hprod]
  exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - d • n))).mp hsq

/-- Distance in the coordinates obtained by translating and applying the frame. -/
private lemma rigid_point_distance (p x q : E4)
    (O : E4 ≃ₗᵢ[ℝ] E4) :
    ‖p + O x - q‖ = ‖x - O.symm (q - p)‖ := by
  calc
    ‖p + O x - q‖ = ‖O (x - O.symm (q - p))‖ := by
      rw [map_sub, O.apply_symm_apply]
      congr 1
      abel
    _ = ‖x - O.symm (q - p)‖ := O.norm_map _

/-- A radially outer point of a pyramid satisfies the hypotheses of `corner_volume`. -/
private lemma pyramid_corner_condition (δ d : ℝ)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 100)
    (r n : E4) (hr : r ∈ R)
    (hn : ‖n - (1 / 2 : ℝ) • r‖ ≤ δ)
    (hd : |d - 2| ≤ δ)
    (x : E4) (hx : x ∈ rootCone r) (hcut : ⟪x, n⟫_ℝ ≤ d / 2)
    (hrad : √2 - 100 * δ ≤ ‖x‖) :
    (∀ s ∈ R, ⟪x, s⟫_ℝ ≤ 2 * (1 + 100 * δ)) ∧
      √2 - 100 * δ ≤ ‖x‖ := by
  have hb := pyramid_point_bounds δ d hδ hδsmall r n hr hn hd x hx hcut
  refine ⟨?_, hrad⟩
  intro s hs
  have hmax := hx s hs
  linarith only [hmax, hb.2, hδ]

/--
Every point clipped from a labeled pyramid belongs to the corner set or to
one of the transverse ridge sets. This includes clipping by noncontact sites.
-/
private lemma pyramid_clipping_containment (Z : Finset E4) (p : E4)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 100)
    (O : E4 ≃ₗᵢ[ℝ] E4) (f n : E4 → E4)
    (hfimage : (fnbrs Z p : Set E4) = f '' R)
    (hdata : ∀ r ∈ R,
      |‖f r - p‖ - 2| ≤ δ ∧
      ‖n r‖ = 1 ∧
      ‖n r - (1 / 2 : ℝ) • r‖ ≤ δ ∧
      f r - p = O (‖f r - p‖ • n r))
    (hgap : ∀ z ∈ Z, z ≠ p → z ∉ fnbrs Z p →
      √8 - 100 * δ ≤ ‖z - p‖)
    (r : E4) (hr : r ∈ R) (x : E4)
    (hx : x ∈ rootCone r)
    (hcut : ⟪x, n r⟫_ℝ ≤ ‖f r - p‖ / 2)
    (hbad : p + O x ∉
      voronoiCell (Z : Set E4) p ∩ Metric.ball p (√2)) :
    x ∈ {y : E4 |
      (∀ s ∈ R, ⟪y, s⟫_ℝ ≤ 2 * (1 + 100 * δ)) ∧
        √2 - 100 * δ ≤ ‖y‖} ∨
      ∃ s ∈ R, s ≠ r ∧ s ≠ -r ∧
        x ∈ {y : E4 |
          ‖y‖ ≤ 3 ∧ |⟪y, r - s⟫_ℝ| ≤ 100 * δ ∧
            |⟪y, r⟫_ℝ - 2| ≤ 100 * δ} := by
  by_cases hrad : √2 - 100 * δ ≤ ‖x‖
  · exact Or.inl (pyramid_corner_condition δ ‖f r - p‖ hδ hδsmall
      r (n r) hr (hdata r hr).2.2.1 (hdata r hr).1 x hx hcut hrad)
  · right
    by_cases hcross :
        ∃ s ∈ R, ‖f s - p‖ / 2 < ⟪x, n s⟫_ℝ
    · obtain ⟨s, hs, hxs⟩ := hcross
      have hsr : s ≠ r := by
        intro heq
        subst s
        exact (not_lt_of_ge hcut) hxs
      obtain ⟨hsneg, hxnorm, hdiff, hroot⟩ :=
        pyramid_crossing_ridge δ ‖f r - p‖ ‖f s - p‖ hδ hδsmall
          r s (n r) (n s) hr hs
          (hdata r hr).2.2.1 (hdata s hs).2.2.1
          (hdata r hr).1 (hdata s hs).1 x hx hcut hxs
      exact ⟨s, hs, hsr, hsneg, hxnorm, hdiff, hroot⟩
    · exfalso
      apply hbad
      have hcenter : ‖p + O x - p‖ = ‖x‖ := by
        calc
          ‖p + O x - p‖ = ‖O x‖ := by
            congr 1
            abel
          _ = ‖x‖ := O.norm_map _
      have hradlt : ‖x‖ < √2 - 100 * δ := lt_of_not_ge hrad
      constructor
      · change ∀ q ∈ (Z : Set E4), ‖p + O x - p‖ ≤ ‖p + O x - q‖
        intro q hq
        rw [hcenter, rigid_point_distance p x q O]
        by_cases hqp : q = p
        · subst q
          simp
        · by_cases hcontact : q ∈ fnbrs Z p
          · have himage : q ∈ f '' R := by
              rw [← hfimage]
              exact hcontact
            obtain ⟨s, hs, rfl⟩ := himage
            have hscut : ⟪x, n s⟫_ℝ ≤ ‖f s - p‖ / 2 := by
              by_contra hn
              exact hcross ⟨s, hs, lt_of_not_ge hn⟩
            rw [(hdata s hs).2.2.2, O.symm_apply_apply]
            exact unit_cut_norm_le x (n s) ‖f s - p‖
              (hdata s hs).2.1 (norm_nonneg _) hscut
          · have hgapq := hgap q hq hqp hcontact
            have htriangle :
                ‖q - p‖ ≤ ‖x‖ + ‖x - O.symm (q - p)‖ := by
              calc
                ‖q - p‖ = ‖O.symm (q - p)‖ := (O.symm.norm_map _).symm
                _ = ‖x - (x - O.symm (q - p))‖ := by
                  congr 1
                  abel
                _ ≤ ‖x‖ + ‖x - O.symm (q - p)‖ := norm_sub_le _ _
            have hsqrt8 : √(8 : ℝ) = 2 * √2 := by
              rw [show (8 : ℝ) = 4 * 2 by norm_num,
                Real.sqrt_mul (by norm_num)]
              norm_num
            rw [hsqrt8] at hgapq
            linarith only [htriangle, hgapq, hradlt, hδ]
      · change dist (p + O x) p < √2
        rw [dist_eq_norm, hcenter]
        linarith only [hradlt, hδ]

private lemma voronoi_lower_rootCone_isClosed (r : E4) :
    IsClosed (rootCone r) := by
  simp only [rootCone, Set.setOf_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

private lemma voronoi_lower_cell_isClosed (Z : Set E4) (p : E4) :
    IsClosed (voronoiCell Z p) := by
  simp only [voronoiCell, Set.setOf_forall]
  refine isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

private lemma voronoi_lower_pyramid_isClosed (r n : E4) (c : ℝ) :
    IsClosed {x : E4 | x ∈ rootCone r ∧ ⟪x, n⟫_ℝ ≤ c} := by
  change IsClosed (rootCone r ∩ {x : E4 | ⟪x, n⟫_ℝ ≤ c})
  exact (voronoi_lower_rootCone_isClosed r).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- Finite additivity for the closed pyramids with null pairwise intersections. -/
private lemma voronoi_lower_union_volume
    (t : Finset E4) (P : E4 → Set E4)
    (hclosed : ∀ r ∈ t, IsClosed (P r))
    (hnull : ∀ r ∈ t, ∀ s ∈ t, r ≠ s → volume (P r ∩ P s) = 0) :
    volume (⋃ r ∈ t, P r) = ∑ r ∈ t, volume (P r) := by
  classical
  revert hclosed hnull
  induction t using Finset.induction_on with
  | empty =>
      intro _ _
      simp
  | @insert r t hrt ih =>
      intro hclosed hnull
      have hr : r ∈ insert r t := Finset.mem_insert_self _ _
      have ht : ∀ s ∈ t, s ∈ insert r t :=
        fun s hs => Finset.mem_insert_of_mem hs
      have htclosed : ∀ s ∈ t, IsClosed (P s) :=
        fun s hs => hclosed s (ht s hs)
      have htnull :
          ∀ a ∈ t, ∀ b ∈ t, a ≠ b → volume (P a ∩ P b) = 0 :=
        fun a ha b hb hab => hnull a (ht a ha) b (ht b hb) hab
      have hzero :
          AEDisjoint (volume : Measure E4) (⋃ s ∈ t, P s) (P r) := by
        change volume ((⋃ s ∈ t, P s) ∩ P r) = 0
        apply le_antisymm ?_ bot_le
        calc
          volume ((⋃ s ∈ t, P s) ∩ P r) ≤
              volume (⋃ s ∈ t, P s ∩ P r) := by
            apply measure_mono
            intro x hx
            obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx.1
            exact Set.mem_iUnion₂.mpr ⟨s, hs, hxs, hx.2⟩
          _ ≤ ∑ s ∈ t, volume (P s ∩ P r) :=
            measure_biUnion_finset_le t (fun s => P s ∩ P r)
          _ = 0 := by
            apply Finset.sum_eq_zero
            intro s hs
            exact hnull s (ht s hs) r hr (fun heq => hrt (heq ▸ hs))
      have hunion :
          (⋃ s ∈ insert r t, P s) = (⋃ s ∈ t, P s) ∪ P r := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
        aesop
      rw [hunion,
        measure_union₀ (hclosed r hr).measurableSet.nullMeasurableSet hzero,
        ih htclosed htnull, Finset.sum_insert hrt]
      exact add_comm _ _

/-- Translation followed by a frame change preserves volume. -/
private lemma voronoi_lower_rigid_preimage_volume
    (p : E4) (O : E4 ≃ₗᵢ[ℝ] E4) (S : Set E4)
    (hS : MeasurableSet S) :
    volume ((fun x : E4 => p + O x) ⁻¹' S) = volume S := by
  have hO : MeasurePreserving O (volume : Measure E4) volume :=
    O.measurePreserving
  have hshift :
      MeasurePreserving (fun x : E4 => p + x) (volume : Measure E4) volume := by
    first
    | exact measurePreserving_add_left volume p
    | exact measurePreserving_add_left p volume
  have hmp :
      MeasurePreserving (fun x : E4 => p + O x) (volume : Measure E4) volume :=
    hshift.comp hO
  calc
    volume ((fun x : E4 => p + O x) ⁻¹' S) =
        (Measure.map (fun x : E4 => p + O x) volume) S :=
      (Measure.map_apply hmp.measurable hS).symm
    _ = volume S := by rw [hmp.map_eq]

/--
Finite-volume accounting for an almost-disjoint family, after a rigid change
of coordinates. All geometric estimates are supplied as hypotheses.
-/
private lemma voronoi_lower_finite_volume_comparison
    (Z : Finset E4) (p : E4) (O : E4 ≃ₗᵢ[ℝ] E4)
    (t : Finset E4) (P : E4 → Set E4)
    (L : ℝ) (hL : 0 ≤ L)
    (hclosed : ∀ r ∈ t, IsClosed (P r))
    (hfinite : ∀ r ∈ t, volume (P r) ≠ ⊤)
    (hnull : ∀ r ∈ t, ∀ s ∈ t, r ≠ s → volume (P r ∩ P s) = 0)
    (hloss :
      volume ((⋃ r ∈ t, P r) \
        (fun x : E4 => p + O x) ⁻¹'
          (voronoiCell (Z : Set E4) p ∩ Metric.ball p (√2))) ≤
        ENNReal.ofReal L) :
    (∑ r ∈ t, (volume (P r)).toReal) - L ≤
      localVolume (Z : Set E4) p := by
  let W : Set E4 := ⋃ r ∈ t, P r
  let T : Set E4 :=
    voronoiCell (Z : Set E4) p ∩ Metric.ball p (√2)
  let V : Set E4 := (fun x : E4 => p + O x) ⁻¹' T
  have hT : MeasurableSet T :=
    (voronoi_lower_cell_isClosed (Z : Set E4) p).measurableSet.inter
      measurableSet_ball
  have htransport : volume V = volume T :=
    voronoi_lower_rigid_preimage_volume p O T hT
  have hTfinite : volume T ≠ ⊤ :=
    ne_top_of_le_ne_top
      (measure_ball_lt_top (μ := volume) (x := p) (r := √2)).ne
      (measure_mono
        (show T ⊆ Metric.ball p (√2) from Set.inter_subset_right))
  have hVfinite : volume V ≠ ⊤ := by
    rw [htransport]
    exact hTfinite
  have hsum : volume W = ∑ r ∈ t, volume (P r) :=
    voronoi_lower_union_volume t P hclosed hnull
  have hsumreal :
      (volume W).toReal = ∑ r ∈ t, (volume (P r)).toReal := by
    rw [hsum]
    exact ENNReal.toReal_sum hfinite
  have hsubset : W ⊆ V ∪ (W \ V) := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Or.inl hv
    · exact Or.inr ⟨hx, hv⟩
  have hloss' : volume (W \ V) ≤ ENNReal.ofReal L := hloss
  have htotal : volume W ≤ volume V + ENNReal.ofReal L := by
    calc
      volume W ≤ volume (V ∪ (W \ V)) := measure_mono hsubset
      _ ≤ volume V + volume (W \ V) := measure_union_le _ _
      _ ≤ volume V + ENNReal.ofReal L := by gcongr
  have hreal :=
    ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hVfinite, ENNReal.ofReal_ne_top⟩) htotal
  rw [ENNReal.toReal_add hVfinite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hL, hsumreal, htransport] at hreal
  change (∑ r ∈ t, (volume (P r)).toReal) - L ≤ (volume T).toReal
  linarith only [hreal]

/--
The volume comparison in explicitly labeled, normalized coordinates.
The clipping loss is bounded by one corner set and at most 576 ridge sets.
-/
private lemma labeled_pyramid_comparison :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ (Z : Finset E4) (p : E4), p ∈ Z →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
      ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (f n : E4 → E4),
        Set.InjOn f R →
        (fnbrs Z p : Set E4) = f '' R →
        (∀ r ∈ R,
          |‖f r - p‖ - 2| ≤ δ ∧
          ‖n r‖ = 1 ∧
          ‖n r - (1 / 2 : ℝ) • r‖ ≤ δ ∧
          f r - p = O (‖f r - p‖ • n r)) →
        (∀ z ∈ Z, z ≠ p → z ∉ fnbrs Z p →
          √8 - 100 * δ ≤ ‖z - p‖) →
        (∑ q ∈ fnbrs Z p, (‖q - p‖ / 2) ^ 4 / 3) - K * δ ^ 2 ≤
          localVolume (Z : Set E4) p := by
  obtain ⟨Cc, hCc, hcorner⟩ := corner_volume
  obtain ⟨Cr, hCr, hridge⟩ := ridge_volume
  refine ⟨1 / 10000, 10000 * (Cc + 576 * Cr),
    by norm_num, by positivity, ?_⟩
  intro Z p hp δ hδ hsmall O f n hfinj hfimage hdata hgap
  have hδsmall : δ ≤ 1 / 100 := by
    linarith only [hsmall]
  have hcorner_bound :=
    hcorner (100 * δ) (by positivity) (by linarith only [hsmall])
  have hridge_bound (r : E4) (hr : r ∈ R)
      (s : E4) (hs : s ∈ R) (hsr : s ≠ r) (hsneg : s ≠ -r) :=
    hridge (100 * δ) (by positivity) r hr s hs hsr hsneg
  have hpyramid_bound (r : E4) (hr : r ∈ R) :=
    pyramid_volume r hr (n r) (hdata r hr).2.1
      (((hdata r hr).2.2.1).trans
        (show δ ≤ 1 / 10 by linarith only [hδsmall]))
      (‖f r - p‖ / 2) (by positivity)
  have hpyramid_closed (r : E4) :
      IsClosed {x : E4 |
        x ∈ rootCone r ∧ ⟪x, n r⟫_ℝ ≤ ‖f r - p‖ / 2} :=
    voronoi_lower_pyramid_isClosed r (n r) (‖f r - p‖ / 2)
  have hclipping (r : E4) (hr : r ∈ R) (x : E4)
      (hx : x ∈ rootCone r ∧ ⟪x, n r⟫_ℝ ≤ ‖f r - p‖ / 2)
      (hbad : p + O x ∉
        voronoiCell (Z : Set E4) p ∩ Metric.ball p (√2)) :=
    pyramid_clipping_containment Z p δ hδ hδsmall O f n hfimage hdata hgap
      r hr x hx.1 hx.2 hbad
  have hRfinite : R.Finite :=
    Set.finite_of_ncard_pos (by
      rw [eq_1_3_root_shell_proof.2]
      norm_num)
  let t : Finset E4 := hRfinite.toFinset
  have ht (r : E4) : r ∈ t ↔ r ∈ R := by
    simp [t]
  have htcard : t.card = 24 := by
    change hRfinite.toFinset.card = 24
    rw [← Set.ncard_eq_toFinset_card R hRfinite]
    exact eq_1_3_root_shell_proof.2
  let P : E4 → Set E4 := fun r =>
    {x : E4 | x ∈ rootCone r ∧ ⟪x, n r⟫_ℝ ≤ ‖f r - p‖ / 2}
  let A : Set E4 :=
    {x : E4 |
      (∀ s ∈ R, ⟪x, s⟫_ℝ ≤ 2 * (1 + 100 * δ)) ∧
        √2 - 100 * δ ≤ ‖x‖}
  let B : E4 → E4 → Set E4 := fun r s =>
    if s ≠ r ∧ s ≠ -r then
      {x : E4 |
        ‖x‖ ≤ 3 ∧ |⟪x, r - s⟫_ℝ| ≤ 100 * δ ∧
          |⟪x, r⟫_ℝ - 2| ≤ 100 * δ}
    else ∅
  let E : Set E4 := A ∪ ⋃ r ∈ t, ⋃ s ∈ t, B r s
  have hB_bound (r : E4) (hr : r ∈ R)
      (s : E4) (hs : s ∈ R) :
      volume (B r s) ≤ ENNReal.ofReal (Cr * (100 * δ) ^ 2) := by
    dsimp only [B]
    split_ifs with h
    · exact hridge_bound r hr s hs h.1 h.2
    · simp
  have hBridges :
      volume (⋃ r ∈ t, ⋃ s ∈ t, B r s) ≤
        ∑ r ∈ t, ∑ s ∈ t, ENNReal.ofReal (Cr * (100 * δ) ^ 2) := by
    refine
      (measure_biUnion_finset_le t (fun r => ⋃ s ∈ t, B r s)).trans ?_
    refine Finset.sum_le_sum fun r hr => ?_
    refine (measure_biUnion_finset_le t (B r)).trans ?_
    exact Finset.sum_le_sum fun s hs =>
      hB_bound r ((ht r).mp hr) s ((ht s).mp hs)
  have hconstant :
      (ENNReal.ofReal (Cc * (100 * δ) ^ 2) +
        ∑ r ∈ t, ∑ s ∈ t, ENNReal.ofReal (Cr * (100 * δ) ^ 2)) =
      ENNReal.ofReal ((10000 * (Cc + 576 * Cr)) * δ ^ 2) := by
    have hpoly :
        (10000 * (Cc + 576 * Cr)) * δ ^ 2 =
          Cc * (100 * δ) ^ 2 + 576 * (Cr * (100 * δ) ^ 2) := by
      ring
    rw [hpoly, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 576 by norm_num)]
    simp only [Finset.sum_const, htcard, nsmul_eq_mul]
    norm_num [← mul_assoc]
  have hE :
      volume E ≤
        ENNReal.ofReal ((10000 * (Cc + 576 * Cr)) * δ ^ 2) := by
    calc
      volume E ≤ volume A + volume (⋃ r ∈ t, ⋃ s ∈ t, B r s) :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (Cc * (100 * δ) ^ 2) +
          ∑ r ∈ t, ∑ s ∈ t, ENNReal.ofReal (Cr * (100 * δ) ^ 2) :=
        add_le_add hcorner_bound hBridges
      _ = ENNReal.ofReal ((10000 * (Cc + 576 * Cr)) * δ ^ 2) :=
        hconstant
  have hclipset :
      ((⋃ r ∈ t, P r) \
        (fun x : E4 => p + O x) ⁻¹'
          (voronoiCell (Z : Set E4) p ∩ Metric.ball p (√2))) ⊆ E := by
    intro x hx
    obtain ⟨r, hrt, hxr⟩ := Set.mem_iUnion₂.mp hx.1
    have hbad :
        p + O x ∉ voronoiCell (Z : Set E4) p ∩ Metric.ball p (√2) :=
      hx.2
    rcases hclipping r ((ht r).mp hrt) x hxr hbad with
      hcornerx | ⟨s, hs, hsr, hsneg, hxs⟩
    · exact Or.inl hcornerx
    · right
      refine Set.mem_iUnion₂.mpr ⟨r, hrt, ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨s, (ht s).mpr hs, ?_⟩
      have htrans : s ≠ r ∧ s ≠ -r := ⟨hsr, hsneg⟩
      simpa only [B, if_pos htrans] using hxs
  have hloss :
      volume ((⋃ r ∈ t, P r) \
        (fun x : E4 => p + O x) ⁻¹'
          (voronoiCell (Z : Set E4) p ∩ Metric.ball p (√2))) ≤
        ENNReal.ofReal ((10000 * (Cc + 576 * Cr)) * δ ^ 2) :=
    (measure_mono hclipset).trans hE
  have hnull :
      ∀ r ∈ t, ∀ s ∈ t, r ≠ s → volume (P r ∩ P s) = 0 := by
    intro r hr s hs hrs
    apply measure_mono_null ?_
      (rootCone_null r ((ht r).mp hr) s ((ht s).mp hs) hrs)
    intro x hx
    exact ⟨hx.1.1, hx.2.1⟩
  have hfimage_finset : fnbrs Z p = t.image f := by
    ext q
    change q ∈ (fnbrs Z p : Set E4) ↔ q ∈ t.image f
    rw [hfimage]
    simp only [Set.mem_image, Finset.mem_image, ht]
  have hquartic :
      (∑ q ∈ fnbrs Z p, (‖q - p‖ / 2) ^ 4 / 3) ≤
        ∑ r ∈ t, (volume (P r)).toReal := by
    rw [hfimage_finset, Finset.sum_image]
    · exact Finset.sum_le_sum fun r hr =>
        (hpyramid_bound r ((ht r).mp hr)).2
    · intro r hr s hs heq
      exact hfinj ((ht r).mp hr) ((ht s).mp hs) heq
  have haccount :=
    voronoi_lower_finite_volume_comparison Z p O t P
      ((10000 * (Cc + 576 * Cr)) * δ ^ 2) (by positivity)
      (fun r _ => hpyramid_closed r)
      (fun r hr => (hpyramid_bound r ((ht r).mp hr)).1)
      hnull hloss
  exact (sub_le_sub_right hquartic _).trans haccount

/--
The additional sites satisfy the noncontact gap, and only the strains
at the central site remain relevant.
-/
private lemma quartic_comparison_of_noncontact_gap :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ (Z : Finset E4) (p : E4), p ∈ Z →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
        (∀ x ∈ Z, ∀ q ∈ Z, x ≠ q → 9 / 5 ≤ ‖q - x‖) →
        (fnbrs Z p).card = 24 →
        (∀ q ∈ fnbrs Z p, |‖q - p‖ - 2| ≤ δ) →
        (∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O δ) →
        (∀ z ∈ Z, z ≠ p → z ∉ fnbrs Z p →
          √8 - 100 * δ ≤ ‖z - p‖) →
        (∑ q ∈ fnbrs Z p, (‖q - p‖ / 2) ^ 4 / 3) - K * δ ^ 2 ≤
          localVolume (Z : Set E4) p := by
  obtain ⟨ε, K, hε, hK, hgeom⟩ := labeled_pyramid_comparison
  refine ⟨min ε (1 / 100), K, ?_, hK, ?_⟩
  · exact lt_min_iff.mpr ⟨hε, by norm_num⟩
  · intro Z p hp δ hδ hsmall hsep hcard hstrain hframe hgap
    have hδε : δ ≤ ε := hsmall.trans (min_le_left _ _)
    have hδsmall : δ ≤ 1 / 100 := hsmall.trans (min_le_right _ _)
    obtain ⟨O, hO⟩ := hframe
    obtain ⟨f, hfinj, hfimage, hf⟩ :=
      frame_contact_labeling Z p δ hδsmall hcard O hO
    let n : E4 → E4 :=
      fun r => (‖f r - p‖⁻¹ : ℝ) • O.symm (f r - p)
    refine hgeom Z p hp δ hδ hδε O f n hfinj hfimage ?_ hgap
    intro r hr
    have hlen : |‖f r - p‖ - 2| ≤ δ := hstrain (f r) (hf r hr).1
    have hpos : 0 < ‖f r - p‖ := by
      have hlow := (abs_le.mp hlen).1
      linarith only [hlow, hδsmall]
    have hrot_eq :
        O.symm (f r - p - O r) = O.symm (f r - p) - r := by
      rw [map_sub, O.symm_apply_apply]
    have hrotclose : ‖O.symm (f r - p) - r‖ ≤ δ := by
      rw [← hrot_eq, O.symm.norm_map]
      exact (hf r hr).2
    have hrotstrain : |‖O.symm (f r - p)‖ - 2| ≤ δ := by
      simpa only [O.symm.norm_map] using hlen
    have hrotpos : 0 < ‖O.symm (f r - p)‖ := by
      simpa only [O.symm.norm_map] using hpos
    refine ⟨hlen, ?_, ?_, ?_⟩
    · change ‖(‖f r - p‖⁻¹ : ℝ) • O.symm (f r - p)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        O.symm.norm_map, inv_mul_cancel₀ (ne_of_gt hpos)]
    · simpa only [n, O.symm.norm_map] using
        normalized_vector_close (O.symm (f r - p)) r δ
          hrotpos hrotstrain hrotclose
    · change f r - p =
        O (‖f r - p‖ • ((‖f r - p‖⁻¹ : ℝ) • O.symm (f r - p)))
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul,
        O.apply_symm_apply]

/--
The geometric estimate, with a single error parameter controlling both
contact strains and frame accuracy. It does not require a crystalline set `G`
or a frame hypothesis at sites other than `p`.
-/
private lemma framed_quartic_comparison :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ (Z : Finset E4) (p : E4), p ∈ Z →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
        (∀ x ∈ Z, ∀ q ∈ Z, x ≠ q → 9 / 5 ≤ ‖q - x‖) →
        (fnbrs Z p).card = 24 →
        (∀ x ∈ Z, ‖x - p‖ ≤ 6 →
          ∀ q ∈ fnbrs Z x, |‖q - x‖ - 2| ≤ δ) →
        (∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O δ) →
        (∑ q ∈ fnbrs Z p, (‖q - p‖ / 2) ^ 4 / 3) - K * δ ^ 2 ≤
          localVolume (Z : Set E4) p := by
  obtain ⟨ε, K, hε, hK, hgeom⟩ := quartic_comparison_of_noncontact_gap
  refine ⟨min ε (1 / 100), K, ?_, hK, ?_⟩
  · exact lt_min_iff.mpr ⟨hε, by norm_num⟩
  · intro Z p hp δ hδ hsmall hsep hcard hstrain hframe
    have hδε : δ ≤ ε := hsmall.trans (min_le_left _ _)
    have hδsmall : δ ≤ 1 / 100 := hsmall.trans (min_le_right _ _)
    obtain ⟨O, hO⟩ := hframe
    refine hgeom Z p hp δ hδ hδε hsep hcard ?_ ⟨O, hO⟩ ?_
    · exact hstrain p hp (by simp)
    · intro z hz hzp hznot
      exact framed_noncontact_gap Z p δ hδ hδsmall hstrain O hO z hz hzp hznot

/-- (4.2), with a linear part that has no error: Lemma 4.1. -/
theorem voronoi_lower (h₀ C₀ : ℝ) (hh : 0 < h₀) (hC : 0 < C₀) : ∃ h₁ C : ℝ, 0 < h₁ ∧ 0 < C ∧ ∀ Z G : Finset E4,
    LocalCrystal h₀ C₀ (Z : Set E4) (G : Set E4) → ∀ p ∈ Z, ∀ h : ℝ, 0 ≤ h → h ≤ h₁ → CalmBall (Z : Set E4) (G : Set E4) p 6 h →
      8 + 2 / 3 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) - C * h ^ 2 ≤ localVolume (Z : Set E4) p := by
  obtain ⟨ε, K, hε, hK, hgeom⟩ := framed_quartic_comparison
  have ha : 0 < C₀ + 1 := by linarith
  refine ⟨min h₀ (ε / (C₀ + 1)), K * (C₀ + 1) ^ 2, ?_, by positivity, ?_⟩
  · exact lt_min_iff.mpr ⟨hh, div_pos hε ha⟩
  · intro Z G hLC p hp h hnonneg hsmall hcalm
    let δ : ℝ := (C₀ + 1) * h
    have hhh₀ : h ≤ h₀ :=
      hsmall.trans (min_le_left _ _)
    have hbound : h ≤ ε / (C₀ + 1) :=
      hsmall.trans (min_le_right _ _)
    have hδnonneg : 0 ≤ δ := by
      dsimp [δ]
      positivity
    have hδε : δ ≤ ε := by
      have hm : h * (C₀ + 1) ≤ ε := (le_div_iff₀ ha).mp hbound
      simpa only [δ, mul_comm] using hm
    have hhδ : h ≤ δ := by
      dsimp [δ]
      nlinarith [mul_nonneg (le_of_lt hC) hnonneg]
    have hframe_error : C₀ * h ≤ δ := by
      dsimp [δ]
      nlinarith
    have hpG : p ∈ G := (hcalm p hp (by simp)).1
    have hcalm3 : CalmBall (Z : Set E4) (G : Set E4) p 3 h := by
      intro x hx hxp
      exact hcalm x hx (hxp.trans (by norm_num))
    have hcard : (fnbrs Z p).card = 24 := by
      have hc := hLC.card p hpG
      rw [← coe_fnbrs_eq Z p] at hc
      simpa using hc
    have hstrain :
        ∀ x ∈ Z, ‖x - p‖ ≤ 6 →
          ∀ q ∈ fnbrs Z x, |‖q - x‖ - 2| ≤ δ := by
      intro x hx hxp q hq
      have hqn : q ∈ nbrs (Z : Set E4) x := by
        rw [← coe_fnbrs_eq Z x]
        exact hq
      exact ((hcalm x hx hxp).2 q hqn).trans hhδ
    obtain ⟨O, hO⟩ := hLC.frame p hpG h hnonneg hhh₀ hcalm3
    have hframe : ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame (Z : Set E4) p O δ := by
      refine ⟨O, ?_⟩
      intro r hr
      obtain ⟨q, hq, herr⟩ := hO r hr
      exact ⟨q, hq, herr.trans hframe_error⟩
    have hvolume := hgeom Z p hp δ hδnonneg hδε hLC.sep hcard hstrain hframe
    calc
      8 + 2 / 3 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) -
          (K * (C₀ + 1) ^ 2) * h ^ 2 =
          (8 + 2 / 3 * ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2)) - K * δ ^ 2 := by
        dsimp [δ]
        ring
      _ ≤ (∑ q ∈ fnbrs Z p, (‖q - p‖ / 2) ^ 4 / 3) - K * δ ^ 2 :=
        sub_le_sub_right (contact_linear_le_quartic Z p hcard) _
      _ ≤ localVolume (Z : Set E4) p := hvolume

end D4Crystallization
