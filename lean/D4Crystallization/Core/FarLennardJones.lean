-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.LJBasics
public import Mathlib.Analysis.PSeries

/-!
# The energy of the distant pairs for the Lennard–Jones potential
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-! ## The pairs that belong to no lattice position -/

/-- The pairs `(p, q)` at distance `d ≥ 2` for which `p` is not regular at the scale `d + 3`. -/
def omittedPairs {C : ℝ} {Z G : Finset E4} (S : ShellData C Z G) (p : E4) : Finset E4 :=
  (Z.erase p).filter fun q => 2 ≤ ‖q - p‖ ∧ p ∉ S.reg (‖q - p‖ + 3)

theorem omitted_layer {C : ℝ} (hC : 0 < C) {Z G : Finset E4} (S : ShellData C Z G) (hsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) (k : ℕ) :
    ∑ p ∈ Z, ∑ q ∈ (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k), (2 / ‖q - p‖) ^ 20 ≤
      C * errorF Z G * (3 ^ 14 * 2 ^ 24) * (1 / (k : ℝ) ^ 2) := by
  have hF := errorF_nonneg Z G
  by_cases hk : k < 2
  · have h0 : ∑ p ∈ Z, ∑ q ∈ (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k), (2 / ‖q - p‖) ^ 20 = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Finset.filter_eq_empty_iff.2 fun q hq he => ?_, Finset.sum_empty]
      have h1 := (Finset.mem_filter.1 hq).2.1
      have h2 : 2 ≤ ⌊‖q - p‖⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    rw [h0]
    positivity
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hone : ∀ p ∈ Z, ∑ q ∈ (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k), (2 / ‖q - p‖) ^ 20 ≤
        if p ∈ Z \ S.reg (k + 4) then (2 * (k + 4)) ^ 4 * (2 / (k : ℝ)) ^ 20 else 0 := by
      intro p hp
      have hmem : ∀ q ∈ (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k), q ∈ Z ∧ (k : ℝ) ≤ ‖q - p‖ ∧ ‖q - p‖ ≤ k + 1 ∧ p ∉ S.reg (k + 4) := by
        intro q hq
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
        obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 h1
        have h6 := Nat.floor_le (norm_nonneg (q - p))
        have h7 := (Nat.lt_floor_add_one ‖q - p‖).le
        rw [h2] at h6 h7
        exact ⟨(Finset.mem_erase.1 h3).2, h6, h7, fun h => h5 (S.reg_anti _ _ (by linarith) h)⟩
      split_ifs with hpr
      · calc ∑ q ∈ (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k), (2 / ‖q - p‖) ^ 20
            ≤ ∑ _q ∈ (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k), (2 / (k : ℝ)) ^ 20 := by
              refine Finset.sum_le_sum fun q hq => ?_
              have := (hmem q hq).2.1
              gcongr
          _ = ((omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k)).card * (2 / (k : ℝ)) ^ 20 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (k + 4)) ^ 4 * (2 / (k : ℝ)) ^ 20 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h1 : (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k) ⊆ Z.filter fun q => ‖q - p‖ ≤ (k : ℝ) + 1 := fun q hq =>
                Finset.mem_filter.2 ⟨(hmem q hq).1, (hmem q hq).2.2.1⟩
              have h2 : (((omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k)).card : ℝ) ≤ (Z.filter fun q => ‖q - p‖ ≤ (k : ℝ) + 1).card := by
                exact_mod_cast Finset.card_le_card h1
              refine h2.trans ((card_ball_le Z hsep p _ (by positivity)).trans ?_)
              refine pow_le_pow_left₀ (by positivity) ?_ 4
              linarith
      · refine le_of_eq (Finset.sum_eq_zero fun q hq => ?_)
        exact absurd (Finset.mem_sdiff.2 ⟨hp, (hmem q hq).2.2.2⟩) hpr
    refine (Finset.sum_le_sum hone).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Z.filter fun p => p ∈ Z \ S.reg (k + 4)).card : ℝ) ≤ C * (k + 4) ^ 10 * errorF Z G := by
      refine le_trans ?_ (S.bad (k + 4) (by linarith))
      exact_mod_cast Finset.card_le_card fun p hp => (Finset.mem_filter.1 hp).2
    have hk4 : (k : ℝ) + 4 ≤ 3 * k := by linarith
    calc ((Z.filter fun p => p ∈ Z \ S.reg (k + 4)).card : ℝ) * ((2 * (k + 4)) ^ 4 * (2 / (k : ℝ)) ^ 20)
        ≤ C * (3 * k) ^ 10 * errorF Z G * ((2 * (3 * k)) ^ 4 * (2 / (k : ℝ)) ^ 20) := by
          have h1 : C * ((k : ℝ) + 4) ^ 10 * errorF Z G ≤ C * (3 * k) ^ 10 * errorF Z G := by gcongr
          have h2 : (2 * ((k : ℝ) + 4)) ^ 4 ≤ (2 * (3 * k)) ^ 4 := by gcongr
          have h3 := hcard.trans h1
          gcongr
      _ = C * errorF Z G * (3 ^ 14 * 2 ^ 24) * (1 / (k : ℝ) ^ 6) := by field_simp
      _ ≤ C * errorF Z G * (3 ^ 14 * 2 ^ 24) * (1 / (k : ℝ) ^ 2) := by
          have : (k : ℝ) ^ 2 ≤ k ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
          gcongr

/-- The omitted pairs carry little weight. -/
theorem omitted_bound (C : ℝ) (hC : 0 < C) : ∃ K : ℝ, 0 < K ∧ ∀ (Z G : Finset E4) (S : ShellData C Z G),
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) → ∑ p ∈ Z, ∑ q ∈ omittedPairs S p, (2 / ‖q - p‖) ^ 20 ≤ K * errorF Z G := by
  have hzeta : Summable fun k : ℕ => 1 / (k : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  have hz0 : 0 ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ 2 := tsum_nonneg fun k => by positivity
  refine ⟨C * (3 ^ 14 * 2 ^ 24) * (∑' k : ℕ, 1 / (k : ℝ) ^ 2 + 1), by positivity, fun Z G S hsep => ?_⟩
  have hF := errorF_nonneg Z G
  set N : ℕ := (Z ×ˢ Z).sup (fun a => ⌊‖a.2 - a.1‖⌋₊) + 1 with hN
  have hfib : ∀ p ∈ Z, ∑ q ∈ omittedPairs S p, (2 / ‖q - p‖) ^ 20 =
      ∑ k ∈ Finset.range N, ∑ q ∈ (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k), (2 / ‖q - p‖) ^ 20 := by
    intro p hp
    refine (Finset.sum_fiberwise_of_maps_to (fun q hq => ?_) _).symm
    have hqZ := (Finset.mem_erase.1 (Finset.mem_filter.1 hq).1).2
    have h1 := Finset.le_sup (f := fun a : E4 × E4 => ⌊‖a.2 - a.1‖⌋₊) (Finset.mem_product.2 ⟨hp, hqZ⟩ : (p, q) ∈ Z ×ˢ Z)
    exact Finset.mem_range.2 (Nat.lt_succ_of_le h1)
  rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
  calc ∑ k ∈ Finset.range N, ∑ p ∈ Z, ∑ q ∈ (omittedPairs S p).filter (fun q => ⌊‖q - p‖⌋₊ = k), (2 / ‖q - p‖) ^ 20
      ≤ ∑ k ∈ Finset.range N, C * errorF Z G * (3 ^ 14 * 2 ^ 24) * (1 / (k : ℝ) ^ 2) := Finset.sum_le_sum fun k _ => omitted_layer hC S hsep k
    _ = C * errorF Z G * (3 ^ 14 * 2 ^ 24) * ∑ k ∈ Finset.range N, 1 / (k : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C * errorF Z G * (3 ^ 14 * 2 ^ 24) * (∑' k : ℕ, 1 / (k : ℝ) ^ 2 + 1) := by
        have := hzeta.sum_le_tsum (Finset.range N) fun k _ => by positivity
        gcongr
        linarith
    _ = C * (3 ^ 14 * 2 ^ 24) * (∑' k : ℕ, 1 / (k : ℝ) ^ 2 + 1) * errorF Z G := by ring

/-! ## The energy of one shell -/

theorem shell_algebra {C F T s l e W W' X Y Z N N' q : ℝ} (hC : 0 < C) (hF : 0 ≤ F) (hs : 20 ≤ s) (hl : 14 / 5 ≤ l) (he : 0 ≤ e)
    (hW : |W| ≤ 8 * e) (hW' : |l * W'| ≤ 12 * s * e) (hX : |X - l ^ 2 / 24 * T| ≤ C * l ^ 12 * F) (hY : Y ≤ C * l ^ 8 * q) (hq : q ≤ F)
    (hN0 : 0 ≤ N') (hN : N' ≤ C * l ^ 10 * F) (hZ : Z = N' + N) :
    Z * W + T / 48 * (l * W') - 30 * C * F * (s ^ 2 * (l ^ 12 * e)) ≤ N * W + W' / (2 * l) * X - 4 * s ^ 2 * e * Y := by
  have hl0 : 0 < l := by linarith
  have p1 : l ^ 10 ≤ l ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p2 : l ^ 8 ≤ l ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ (by linarith)
  have hss : s ≤ s ^ 2 := by nlinarith
  have hD : 0 ≤ C * F * (l ^ 12 * e) := by positivity
  have h1 : N' * W ≤ 8 * (C * F * (s ^ 2 * (l ^ 12 * e))) := by
    calc N' * W ≤ N' * (8 * e) := mul_le_mul_of_nonneg_left (le_of_abs_le hW) hN0
      _ ≤ C * l ^ 12 * F * (8 * e) := by gcongr; exact hN.trans (by gcongr)
      _ = 8 * (1 * (C * F * (l ^ 12 * e))) := by ring
      _ ≤ 8 * (s ^ 2 * (C * F * (l ^ 12 * e))) := by gcongr
      _ = _ := by ring
  have h2 : W' / (2 * l) * X = T / 48 * (l * W') + l * W' * ((X - l ^ 2 / 24 * T) / (2 * l ^ 2)) := by
    field_simp
    ring
  have h3 : -(6 * (C * F * (s ^ 2 * (l ^ 12 * e)))) ≤ l * W' * ((X - l ^ 2 / 24 * T) / (2 * l ^ 2)) := by
    have h4 : |l * W' * ((X - l ^ 2 / 24 * T) / (2 * l ^ 2))| ≤ 12 * s * e * (C * l ^ 12 * F / 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * l ^ 2)]
      refine mul_le_mul hW' ?_ (by positivity) (by positivity)
      have h5 : 1 ≤ l ^ 2 := one_le_pow₀ (by linarith)
      calc |X - l ^ 2 / 24 * T| / (2 * l ^ 2) ≤ C * l ^ 12 * F / (2 * l ^ 2) := by gcongr
        _ ≤ C * l ^ 12 * F / 2 := by
          refine div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h6 : 12 * s * e * (C * l ^ 12 * F / 2) ≤ 6 * (C * F * (s ^ 2 * (l ^ 12 * e))) := by
      calc 12 * s * e * (C * l ^ 12 * F / 2) = 6 * (s * (C * F * (l ^ 12 * e))) := by ring
        _ ≤ 6 * (s ^ 2 * (C * F * (l ^ 12 * e))) := by gcongr
        _ = _ := by ring
    linarith [(abs_le.1 (h4.trans h6)).1]
  have h7 : 4 * s ^ 2 * e * Y ≤ 4 * (C * F * (s ^ 2 * (l ^ 12 * e))) := by
    calc 4 * s ^ 2 * e * Y ≤ 4 * s ^ 2 * e * (C * l ^ 12 * F) := by
          refine mul_le_mul_of_nonneg_left (hY.trans ?_) (by positivity)
          calc C * l ^ 8 * q ≤ C * l ^ 8 * F := by gcongr
            _ ≤ C * l ^ 12 * F := by gcongr
      _ = _ := by ring
  have h8 : 0 ≤ C * F * (s ^ 2 * (l ^ 12 * e)) := by positivity
  rw [h2, hZ]
  linarith

/-- One shell: the average over the frames of the energies of its pairs. -/
theorem shell_energy_lj {C : ℝ} (hC : 0 < C) {Z G : Finset E4} (hGZ : G ⊆ Z) (S : ShellData C Z G) {s : ℝ} (hs : 20 ≤ s)
    (hα0 : 0 ≤ ljAlpha s) (hα2 : ljAlpha s ≤ 2) (v : Hfar) :
    letI := S.fintype
    Z.card * ljW s ‖(v : E4)‖ + strainSum Z G / 48 * (‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖) -
        30 * C * errorF Z G * (s ^ 2 * (‖(v : E4)‖ ^ 12 * shellEps s ‖(v : E4)‖)) ≤
      (Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, ljW s ‖S.site p i v - p‖ := by
  letI := S.fintype
  haveI := S.nonempty
  have hl := Hfar_norm v
  have hl2 := Hfar_norm_two v
  have hreg : S.reg ‖(v : E4)‖ ⊆ Z := (S.reg_subset _).trans hGZ
  have hcard : (Z.card : ℝ) = (Z \ S.reg ‖(v : E4)‖).card + (S.reg ‖(v : E4)‖).card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hreg).symm
  have hsum : ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, (ljW s ‖(v : E4)‖ + deriv (ljW s) ‖(v : E4)‖ / (2 * ‖(v : E4)‖) * (‖S.site p i v - p‖ ^ 2 - ‖(v : E4)‖ ^ 2) -
      4 * s ^ 2 * shellEps s ‖(v : E4)‖ * (‖S.site p i v - p‖ - ‖(v : E4)‖) ^ 2) ≤ ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, ljW s ‖S.site p i v - p‖ :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun i _ => lj_tangent hs hα0 hα2 hl (S.site_far p i v hp).2.2
  have hm : (0 : ℝ) < Fintype.card S.ι := by exact_mod_cast Fintype.card_pos
  have hexp : (Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, (ljW s ‖(v : E4)‖ +
      deriv (ljW s) ‖(v : E4)‖ / (2 * ‖(v : E4)‖) * (‖S.site p i v - p‖ ^ 2 - ‖(v : E4)‖ ^ 2) -
      4 * s ^ 2 * shellEps s ‖(v : E4)‖ * (‖S.site p i v - p‖ - ‖(v : E4)‖) ^ 2) =
      (S.reg ‖(v : E4)‖).card * ljW s ‖(v : E4)‖ + deriv (ljW s) ‖(v : E4)‖ / (2 * ‖(v : E4)‖) *
        ((Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, (‖S.site p i v - p‖ ^ 2 - ‖(v : E4)‖ ^ 2)) -
        4 * s ^ 2 * shellEps s ‖(v : E4)‖ * ((Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, (‖S.site p i v - p‖ - ‖(v : E4)‖) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm.le))
  rw [hexp]
  have hb := lj_bounds hs hα0 hα2 hl
  exact shell_algebra hC (errorF_nonneg Z G) hs hl (shellEps_nonneg hl) hb.1 hb.2 (S.linear v v.2.1 hl2) (S.square v v.2.1 hl2)
    (by rw [errorF]; linarith [Nat.cast_nonneg (α := ℝ) (Z \ G).card]) (Nat.cast_nonneg _) (S.bad _ hl2) hcard

/-! ## All pairs -/

/-- Finitely many lattice positions reach every pair that any position reaches. -/
theorem positions_finite {C : ℝ} {Z G : Finset E4} (S : ShellData C Z G) : ∃ A₀ : Finset Hfar, ∀ A, A₀ ⊆ A → ∀ i, ∀ p ∈ Z, ∀ q ∈ Z, ∀ v : Hfar,
    p ∈ S.reg ‖(v : E4)‖ → S.site p i v = q → q ∈ S.selected A p i := by
  letI := S.fintype
  let ch : S.ι → E4 → E4 → Finset Hfar := fun i p q =>
    if h : ∃ v : Hfar, p ∈ S.reg ‖(v : E4)‖ ∧ S.site p i v = q then {h.choose} else ∅
  refine ⟨Finset.univ.biUnion fun i => Z.biUnion fun p => Z.biUnion fun q => ch i p q, fun A hA i p hp q hq v hv hs => ?_⟩
  have hex : ∃ v : Hfar, p ∈ S.reg ‖(v : E4)‖ ∧ S.site p i v = q := ⟨v, hv, hs⟩
  have hch : hex.choose ∈ ch i p q := by
    simp only [ch, dif_pos hex, Finset.mem_singleton]
  have hAmem : hex.choose ∈ A := hA (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_biUnion.2 ⟨q, hq, hch⟩⟩⟩)
  exact Finset.mem_image.2 ⟨hex.choose, Finset.mem_filter.2 ⟨hAmem, hex.choose_spec.1⟩, hex.choose_spec.2⟩

/-- For one frame index: the pairs that belong to no position cost little. -/
theorem unselected_energy {C δ : ℝ} (hδ : 0 < δ ∧ δ < 1 / 10) {Z G : Finset E4} (hGZ : G ⊆ Z) (S : ShellData C Z G)
    (hcon : ∀ p ∈ G, ∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) {s : ℝ} (hs : 20 ≤ s) (hα2 : ljAlpha s ≤ 2) (A : Finset Hfar) (i : S.ι)
    (hA : ∀ p ∈ Z, ∀ q ∈ Z, ∀ v : Hfar, p ∈ S.reg ‖(v : E4)‖ → S.site p i v = q → q ∈ S.selected A p i) :
    ∑ p ∈ Z, ∑ q ∈ S.selected A p i, ljW s ‖q - p‖ - 4 * (2 / (2 + δ)) ^ (s - 20) * ∑ p ∈ Z, ∑ q ∈ omittedPairs S p, (2 / ‖q - p‖) ^ 20 ≤
      ∑ p ∈ Z, ∑ q ∈ (Z.erase p).filter (fun q => 2 + δ < ‖q - p‖), ljW s ‖q - p‖ := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  set B := (Z.erase p).filter fun q => 2 + δ < ‖q - p‖ with hB
  have hsub : S.selected A p i ⊆ B := by
    intro q hq
    have h1 := S.selected_subset A p i hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    have h2 := (S.site_far p i v (Finset.mem_filter.1 hv).2).2.1
    exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h1).1, by linarith [hδ.2]⟩
  rw [← Finset.sum_sdiff hsub]
  have hrest : ∀ q ∈ B \ S.selected A p i, q ∈ omittedPairs S p := by
    intro q hq
    obtain ⟨hqB, hqs⟩ := Finset.mem_sdiff.1 hq
    obtain ⟨hqe, hqd⟩ := Finset.mem_filter.1 hqB
    obtain ⟨hqp, hqZ⟩ := Finset.mem_erase.1 hqe
    refine Finset.mem_filter.2 ⟨hqe, by linarith [hδ.1], fun hreg => hqs ?_⟩
    have hpG := S.reg_subset _ hreg
    obtain ⟨v, hv, hv8, hvn, hvs⟩ := S.cover _ p hreg q hqZ hqp (fun hf => by linarith [hcon p hpG q hf]) (by linarith) i
    exact hA p hp q hqZ ⟨v, hv, hv8⟩ (S.reg_anti _ _ hvn hreg) hvs
  have hθ : (0 : ℝ) ≤ (2 / (2 + δ)) ^ (s - 20) := Real.rpow_nonneg (div_nonneg two_pos.le (by linarith [hδ.1])) _
  have h3 : -(4 * (2 / (2 + δ)) ^ (s - 20) * ∑ q ∈ omittedPairs S p, (2 / ‖q - p‖) ^ 20) ≤ ∑ q ∈ B \ S.selected A p i, ljW s ‖q - p‖ := by
    calc -(4 * (2 / (2 + δ)) ^ (s - 20) * ∑ q ∈ omittedPairs S p, (2 / ‖q - p‖) ^ 20)
        ≤ -(4 * (2 / (2 + δ)) ^ (s - 20) * ∑ q ∈ B \ S.selected A p i, (2 / ‖q - p‖) ^ 20) := by
          refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact Finset.sum_le_sum_of_subset_of_nonneg hrest fun q _ _ => by positivity
      _ = ∑ q ∈ B \ S.selected A p i, -(4 * ((2 / (2 + δ)) ^ (s - 20) * (2 / ‖q - p‖) ^ 20)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ ≤ ∑ q ∈ B \ S.selected A p i, ljW s ‖q - p‖ := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqd := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hq).1).2
          have hd0 : 0 < ‖q - p‖ := by linarith [hδ.1]
          refine le_trans (neg_le_neg ?_) (lj_lower hs hα2 hd0)
          have h4 := pow_split (div_pos two_pos hd0) (div_le_div_of_nonneg_left two_pos.le (by linarith [hδ.1]) hqd.le) hs
          linarith
  linarith

/-- (7.6), (7.7): for `W(r) = U_s(λ_s r)` with large `s`, all ordered pairs at distance more than `2 + δ` have together at least
the energy of the lattice shells, the linear term, and `-κ F`. Contacts of the sites of `G` have length at most `2 + δ`. -/
theorem far_energy_lj (C δ κ : ℝ) (hC : 0 < C) (hδ : 0 < δ ∧ δ < 1 / 10) (hκ : 0 < κ) : ∃ s₁ : ℝ, 4 < s₁ ∧ ∀ s : ℝ, s₁ ≤ s →
    ∀ Z G : Finset E4, G ⊆ Z → ShellData C Z G → (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖) →
      (∀ p ∈ G, ∀ q ∈ fnbrs Z p, ‖q - p‖ ≤ 2 + δ) →
        Z.card * ∑' v : Hfar, ljW s ‖(v : E4)‖ + strainSum Z G / 48 * ∑' v : Hfar, ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ -
            κ * errorF Z G ≤
          ∑ p ∈ Z, ∑ q ∈ (Z.erase p).filter (fun q => 2 + δ < ‖q - p‖), ljW s ‖q - p‖ := by
  obtain ⟨K, hK, homit⟩ := omitted_bound C hC
  have hsum8 := Hfar_summable_inv 8 (by norm_num)
  set K₈ : ℝ := ∑' v : Hfar, (‖(v : E4)‖ ^ 8)⁻¹ with hK₈
  have hK₈0 : 0 ≤ K₈ := tsum_nonneg fun v => by positivity
  have hθ0 : 0 < 2 / (2 + δ) := div_pos two_pos (by linarith [hδ.1])
  have hθ1 : 2 / (2 + δ) < 1 := by rw [div_lt_one (by linarith [hδ.1])]; linarith [hδ.1]
  obtain ⟨a₁, ha₁, hsm1⟩ := small_pow (20 / 27) (by norm_num) (by norm_num) (κ / (60 * C * 3 ^ 20 * (K₈ + 1))) (by positivity)
  obtain ⟨a₂, ha₂, hsm2⟩ := small_pow (2 / (2 + δ)) hθ0 hθ1 (κ / (8 * K)) (by positivity)
  obtain ⟨a₃, ha₃, hal⟩ := ljAlpha_near 1 one_pos
  refine ⟨max a₁ (max a₂ a₃), by linarith [le_max_left a₁ (max a₂ a₃)], fun s hs Z G hGZ S hsep hcon => ?_⟩
  have hs1 : a₁ ≤ s := (le_max_left _ _).trans hs
  have hs2 : a₂ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs3 : a₃ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs20 : 20 ≤ s := ha₁.trans hs1
  have hα := abs_le.1 (hal s hs3)
  have hα0 : 0 ≤ ljAlpha s := by linarith [hα.1]
  have hα2 : ljAlpha s ≤ 2 := by linarith [hα.2]
  have hF := errorF_nonneg Z G
  letI := S.fintype
  haveI := S.nonempty
  have hm : (0 : ℝ) < Fintype.card S.ι := by exact_mod_cast Fintype.card_pos
  -- the majorant series
  set g : Hfar → ℝ := fun v => s ^ 2 * (‖(v : E4)‖ ^ 12 * shellEps s ‖(v : E4)‖) with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => by have := shellEps_nonneg (s := s) (Hfar_norm v); positivity
  have hgle : ∀ v, g v ≤ s ^ 2 * (20 / 27) ^ (s - 20) * 3 ^ 20 * (‖(v : E4)‖ ^ 8)⁻¹ := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (shellEps_decay hs20 (Hfar_norm v)) (sq_nonneg s)
    refine h1.trans (le_of_eq (by ring))
  have hgs : Summable g := Summable.of_nonneg_of_le hg0 hgle (hsum8.mul_left _)
  have hgt : ∑' v, g v ≤ κ / (60 * C) := by
    have h1 : ∑' v, g v ≤ s ^ 2 * (20 / 27) ^ (s - 20) * 3 ^ 20 * K₈ := by
      rw [hK₈, ← tsum_mul_left]
      exact hgs.tsum_le_tsum hgle (hsum8.mul_left _)
    refine h1.trans ?_
    have h2 := hsm1 s hs1
    calc s ^ 2 * (20 / 27) ^ (s - 20) * 3 ^ 20 * K₈ ≤ κ / (60 * C * 3 ^ 20 * (K₈ + 1)) * 3 ^ 20 * (K₈ + 1) := by
          gcongr
          linarith
      _ = κ / (60 * C) := by field_simp
  have hge : ∀ v : Hfar, s * shellEps s ‖(v : E4)‖ ≤ g v := by
    intro v
    have h1 := shellEps_nonneg (s := s) (Hfar_norm v)
    have h2 : 1 ≤ ‖(v : E4)‖ ^ 12 := one_le_pow₀ (by linarith [Hfar_norm v])
    have h3 : s ≤ s ^ 2 := by nlinarith
    calc s * shellEps s ‖(v : E4)‖ ≤ s ^ 2 * (1 * shellEps s ‖(v : E4)‖) := by rw [one_mul]; gcongr
      _ ≤ s ^ 2 * (‖(v : E4)‖ ^ 12 * shellEps s ‖(v : E4)‖) := by gcongr
  have hWs : Summable fun v : Hfar => ljW s ‖(v : E4)‖ := by
    refine Summable.of_norm_bounded (hgs.mul_left 8) fun v => ?_
    have h1 := (lj_bounds hs20 hα0 hα2 (Hfar_norm v)).1
    have h2 := shellEps_nonneg (s := s) (Hfar_norm v)
    rw [Real.norm_eq_abs]
    nlinarith [hge v]
  have hWs' : Summable fun v : Hfar => ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ := by
    refine Summable.of_norm_bounded (hgs.mul_left 12) fun v => ?_
    have h1 := (lj_bounds hs20 hα0 hα2 (Hfar_norm v)).2
    rw [Real.norm_eq_abs]
    nlinarith [hge v]
  have h1 := hWs.mul_left (Z.card : ℝ)
  have h2 := hWs'.mul_left (strainSum Z G / 48)
  have h3 := hgs.mul_left (30 * C * errorF Z G)
  have hhas := ((h1.add h2).sub h3).hasSum
  rw [(h1.add h2).tsum_sub h3, h1.tsum_add h2, tsum_mul_left, tsum_mul_left, tsum_mul_left] at hhas
  obtain ⟨A₀, hA₀⟩ := positions_finite S
  set RHS := ∑ p ∈ Z, ∑ q ∈ (Z.erase p).filter (fun q => 2 + δ < ‖q - p‖), ljW s ‖q - p‖ with hRHS
  have hOm : 4 * (2 / (2 + δ)) ^ (s - 20) * ∑ p ∈ Z, ∑ q ∈ omittedPairs S p, (2 / ‖q - p‖) ^ 20 ≤ κ / 2 * errorF Z G := by
    have h4 := hsm2 s hs2
    have h5 : (0 : ℝ) ≤ (2 / (2 + δ)) ^ (s - 20) := Real.rpow_nonneg hθ0.le _
    have h6 : (2 / (2 + δ)) ^ (s - 20) ≤ κ / (8 * K) := (le_mul_of_one_le_left h5 (one_le_pow₀ (by linarith))).trans h4
    calc 4 * (2 / (2 + δ)) ^ (s - 20) * ∑ p ∈ Z, ∑ q ∈ omittedPairs S p, (2 / ‖q - p‖) ^ 20
        ≤ 4 * (κ / (8 * K)) * (K * errorF Z G) := by
          refine mul_le_mul (by linarith) (homit Z G S hsep) ?_ (by positivity)
          exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by positivity
      _ = κ / 2 * errorF Z G := by field_simp; ring
  have hfin : ∀ A : Finset Hfar, A₀ ⊆ A → ∑ v ∈ A, (Z.card * ljW s ‖(v : E4)‖ + strainSum Z G / 48 * (‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖) -
      30 * C * errorF Z G * g v) ≤ RHS + κ / 2 * errorF Z G := by
    intro A hA
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset S.ι)) =>
      unselected_energy hδ hGZ S hcon hs20 hα2 A i fun p hp q hq v hv hvs => hA₀ A hA i p hp q hq v hv hvs
    rw [Finset.sum_sub_distrib, S.sum_selected_swap A Z (fun l => (S.reg_subset l).trans hGZ) (ljW s), Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h4
    have h5 : ∑ v ∈ A, (Z.card * ljW s ‖(v : E4)‖ + strainSum Z G / 48 * (‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖) - 30 * C * errorF Z G * g v) ≤
        ∑ v ∈ A, (Fintype.card S.ι : ℝ)⁻¹ * ∑ p ∈ S.reg ‖(v : E4)‖, ∑ i, ljW s ‖S.site p i v - p‖ :=
      Finset.sum_le_sum fun v _ => shell_energy_lj hC hGZ S hs20 hα0 hα2 v
    rw [← Finset.mul_sum] at h5
    refine h5.trans ?_
    rw [inv_mul_le_iff₀ hm]
    have h6 := mul_le_mul_of_nonneg_left hOm hm.le
    linarith
  have hlim := le_of_tendsto hhas ((Filter.eventually_ge_atTop A₀).mono fun A hA => hfin A hA)
  have h7 : 30 * C * errorF Z G * ∑' v, g v ≤ κ / 2 * errorF Z G := by
    calc 30 * C * errorF Z G * ∑' v, g v ≤ 30 * C * errorF Z G * (κ / (60 * C)) := by gcongr
      _ = κ / 2 * errorF Z G := by field_simp; ring
  linarith

end D4Crystallization
