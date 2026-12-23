-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.LJBasics
public import D4Crystallization.Proofs.Interface
public import Mathlib.Analysis.PSeries

/-!
# Pruning for the Lennard–Jones potential

As long as two points of a finite set are nearer than `2 - δ`, one point of a closest pair can be deleted, and the pair energy
drops by at least one.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-! ## Sums over separated sets -/

/-- A ball of radius `r` holds at most `(2 r / d + 1)⁴` points of a set with distances at least `d`. -/
theorem card_ball_scaled (X : Finset E4) {d : ℝ} (hd : 0 < d) (hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → d ≤ ‖q - p‖) (y : E4) (r : ℝ)
    (hr : 0 ≤ r) : ((X.filter fun q => ‖q - y‖ ≤ r).card : ℝ) ≤ (2 / d * r + 1) ^ 4 := by
  have h2d : 0 < 2 / d := by positivity
  have hinj : Function.Injective fun x : E4 => (2 / d) • x := smul_right_injective E4 h2d.ne'
  have hdiff : ∀ a b : E4, ‖(2 / d) • a - (2 / d) • b‖ = 2 / d * ‖a - b‖ := by
    intro a b
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg h2d.le]
  have h := prop_3_3_packing_count_proof (X.image fun x : E4 => (2 / d) • x) (by
    intro a ha b hb hne
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    have hne' : b' ≠ a' := fun h => hne (by rw [h])
    have h1 := hsep b' hb' a' ha' hne'
    rw [hdiff]
    calc (2 : ℝ) = 2 / d * d := by field_simp
      _ ≤ 2 / d * ‖a' - b'‖ := by gcongr) ((2 / d) • y) (2 / d * r) (by positivity)
  refine le_trans ?_ h
  have hsub : (X.filter fun q => ‖q - y‖ ≤ r).image (fun x : E4 => (2 / d) • x) ⊆
      (X.image fun x : E4 => (2 / d) • x).filter fun q => ‖q - (2 / d) • y‖ ≤ 2 / d * r := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    have ha'' := Finset.mem_filter.1 ha'
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ha''.1, ?_⟩
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left ha''.2 h2d.le
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at this
  exact_mod_cast this

theorem sep_layer (X : Finset E4) {d : ℝ} (hd : 0 < d) (hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → d ≤ ‖q - p‖) {x : E4} (hx : x ∈ X) (k : ℕ) :
    ∑ q ∈ (X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k), (d / ‖q - x‖) ^ 20 ≤ 625 * (1 / (k : ℝ) ^ 2) := by
  have hmem : ∀ q ∈ (X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k), q ∈ X ∧ (k : ℝ) * d ≤ ‖q - x‖ ∧ ‖q - x‖ ≤ (k + 1) * d ∧ 1 ≤ k := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h1
    have h5 := hsep x hx q h4 h3.symm
    have h6 := Nat.floor_le (div_nonneg (norm_nonneg (q - x)) hd.le)
    have h7 := (Nat.lt_floor_add_one (‖q - x‖ / d)).le
    have h8 : 1 ≤ ⌊‖q - x‖ / d⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hd]; linarith)
    rw [h2] at h6 h7 h8
    exact ⟨h4, (le_div_iff₀ hd).1 h6, (div_le_iff₀ hd).1 h7, h8⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.sum_eq_zero fun q hq => absurd (hmem q hq).2.2.2 (by norm_num)]
    positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hterm : ∀ q ∈ (X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k), (d / ‖q - x‖) ^ 20 ≤ (1 / (k : ℝ)) ^ 20 := by
    intro q hq
    have h1 := (hmem q hq).2.1
    have h2 : 0 < (k : ℝ) * d := by positivity
    refine pow_le_pow_left₀ (by positivity) ?_ 20
    rw [div_le_div_iff₀ (by linarith) hk0]
    linarith
  have hsub : (X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k) ⊆ X.filter fun q => ‖q - x‖ ≤ (k + 1) * d := fun q hq =>
    Finset.mem_filter.2 ⟨(hmem q hq).1, (hmem q hq).2.2.1⟩
  have hcard : (((X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k)).card : ℝ) ≤ (5 * k) ^ 4 := by
    have h1 : (((X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k)).card : ℝ) ≤ (X.filter fun q => ‖q - x‖ ≤ (k + 1) * d).card := by
      exact_mod_cast Finset.card_le_card hsub
    refine h1.trans ((card_ball_scaled X hd hsep x _ (by positivity)).trans ?_)
    have h2 : 2 / d * ((k + 1) * d) = 2 * ((k : ℝ) + 1) := by field_simp
    rw [h2]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc ∑ q ∈ (X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k), (d / ‖q - x‖) ^ 20
      ≤ ((X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k)).card * (1 / (k : ℝ)) ^ 20 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hterm
    _ ≤ (5 * k) ^ 4 * (1 / (k : ℝ)) ^ 20 := by gcongr
    _ = 625 * (1 / (k : ℝ) ^ 16) := by field_simp; norm_num
    _ ≤ 625 * (1 / (k : ℝ) ^ 2) := by
        have : (k : ℝ) ^ 2 ≤ k ^ 16 := pow_le_pow_right₀ hk1 (by norm_num)
        gcongr

/-- The scale-invariant sum over a separated set. -/
theorem sep_sum : ∃ K : ℝ, 0 < K ∧ ∀ (X : Finset E4) (d : ℝ), 0 < d → (∀ p ∈ X, ∀ q ∈ X, p ≠ q → d ≤ ‖q - p‖) → ∀ x ∈ X,
    ∑ q ∈ X.erase x, (d / ‖q - x‖) ^ 20 ≤ K := by
  have hzeta : Summable fun k : ℕ => 1 / (k : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  have hz0 : 0 ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ 2 := tsum_nonneg fun k => by positivity
  refine ⟨625 * (∑' k : ℕ, 1 / (k : ℝ) ^ 2 + 1), by positivity, fun X d hd hsep x hx => ?_⟩
  set N : ℕ := (X.erase x).sup (fun q => ⌊‖q - x‖ / d⌋₊) + 1 with hN
  have hfib : ∑ q ∈ X.erase x, (d / ‖q - x‖) ^ 20 =
      ∑ k ∈ Finset.range N, ∑ q ∈ (X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k), (d / ‖q - x‖) ^ 20 := by
    refine (Finset.sum_fiberwise_of_maps_to (fun q hq => ?_) _).symm
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun q : E4 => ⌊‖q - x‖ / d⌋₊) hq))
  rw [hfib]
  calc ∑ k ∈ Finset.range N, ∑ q ∈ (X.erase x).filter (fun q => ⌊‖q - x‖ / d⌋₊ = k), (d / ‖q - x‖) ^ 20
      ≤ ∑ k ∈ Finset.range N, 625 * (1 / (k : ℝ) ^ 2) := Finset.sum_le_sum fun k _ => sep_layer X hd hsep hx k
    _ = 625 * ∑ k ∈ Finset.range N, 1 / (k : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 625 * (∑' k : ℕ, 1 / (k : ℝ) ^ 2 + 1) := by
        have := hzeta.sum_le_tsum (Finset.range N) fun k _ => by positivity
        gcongr
        linarith

/-! ## The potential -/

theorem lj_ge_neg_one {s r : ℝ} (hs : 4 < s) (hr : 0 < r) : -1 ≤ ljW s r := by
  rw [lj_formula hs hr]
  nlinarith [sq_nonneg (ljAlpha s * (2 / r) ^ s - 1)]

/-- One lower bound for all distances. -/
theorem lj_lower_all {s r : ℝ} (hs : 20 ≤ s) (hα2 : ljAlpha s ≤ 2) (hr : 0 < r) : -(4 * (2 / r) ^ 20) ≤ ljW s r := by
  have h20 : (2 / r) ^ (20 : ℝ) = (2 / r) ^ 20 := by exact_mod_cast Real.rpow_natCast (2 / r) 20
  have hx : 0 < 2 / r := by positivity
  rcases le_total 2 r with h | h
  · have h1 : (2 / r) ^ s ≤ (2 / r) ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx ((div_le_one hr).2 h) hs
    rw [h20] at h1
    linarith [lj_lower hs hα2 hr]
  · have h1 : 1 ≤ (2 / r) ^ 20 := one_le_pow₀ ((one_le_div hr).2 h)
    linarith [lj_ge_neg_one (by linarith : 4 < s) hr]

/-- A pair at distance `d < 2 - δ` beats every multiple of `(2/d)²⁰` once `s` is large. -/
theorem lj_close {s d K : ℝ} (hs : 20 ≤ s) (hK : 0 < K) (hα1 : 1 / 2 ≤ ljAlpha s) (hd : 0 < d) (hd2 : d ≤ 2)
    (hbig : 4 * (4 * K + 5) ≤ (2 / d) ^ (s - 20)) : 4 * K * (2 / d) ^ 20 + 1 ≤ ljW s d := by
  have hx : 0 < 2 / d := by positivity
  have h20 : (2 / d) ^ (20 : ℝ) = (2 / d) ^ 20 := by exact_mod_cast Real.rpow_natCast (2 / d) 20
  have hsplit : (2 / d) ^ s = (2 / d) ^ (s - 20) * (2 / d) ^ 20 := by
    rw [← h20, ← Real.rpow_add hx]
    ring_nf
  have hM : 1 ≤ (2 / d) ^ 20 := one_le_pow₀ ((one_le_div hd).2 hd2)
  rw [lj_formula (by linarith) hd]
  have ht : 4 * (4 * K + 5) * (2 / d) ^ 20 ≤ (2 / d) ^ s := by
    rw [hsplit]
    gcongr
  generalize (2 / d) ^ 20 = M at *
  generalize (2 / d) ^ s = t at *
  generalize ljAlpha s = α at *
  have hKM : 0 ≤ K * M := by positivity
  have hKM2 : K ≤ K * M := le_mul_of_one_le_right hK.le hM
  have ht0 : 4 * (4 * K + 5) ≤ t := by nlinarith
  have h1 : t / 2 ≤ α * t := by nlinarith
  have h2 : 2 * (4 * K + 5) ≤ α * t := by linarith
  have h3 : 2 * (4 * K + 5) * M ≤ α * t := by linarith
  have h4 : 1 * (α * t) ≤ (α * t - 2) * (α * t) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

/-! ## One deletion -/

/-- The pair energy without one point. -/
theorem pairEnergy_erase (W : ℝ → ℝ) (X : Finset E4) {x : E4} (hx : x ∈ X) :
    pairEnergy W X = pairEnergy W (X.erase x) + 2 * ∑ q ∈ X.erase x, W ‖q - x‖ := by
  have h1 : ∀ p ∈ X.erase x, ∑ q ∈ X.erase p, W ‖p - q‖ = W ‖p - x‖ + ∑ q ∈ (X.erase x).erase p, W ‖p - q‖ := by
    intro p hp
    have h2 : x ∈ X.erase p := Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hp).1.symm, hx⟩
    rw [← Finset.add_sum_erase _ _ h2, Finset.erase_right_comm]
  have h3 : ∑ q ∈ X.erase x, W ‖x - q‖ = ∑ q ∈ X.erase x, W ‖q - x‖ := Finset.sum_congr rfl fun q _ => by rw [norm_sub_rev]
  rw [pairEnergy, ← Finset.add_sum_erase _ _ hx, Finset.sum_congr rfl h1, Finset.sum_add_distrib, h3, pairEnergy]
  ring

/-- Deleting one point of a closest pair at distance `d < 2 - δ` lowers the energy by at least one. -/
theorem prune_step (δ : ℝ) (hδ : 0 < δ ∧ δ < 1 / 10) : ∃ s₁ : ℝ, 20 ≤ s₁ ∧ ∀ s : ℝ, s₁ ≤ s → ∀ (X : Finset E4) (x y : E4), x ∈ X → y ∈ X →
    x ≠ y → ‖y - x‖ < 2 - δ → (∀ p ∈ X, ∀ q ∈ X, p ≠ q → ‖y - x‖ ≤ ‖q - p‖) →
      pairEnergy (ljW s) (X.erase x) + 1 ≤ pairEnergy (ljW s) X := by
  obtain ⟨K, hK, hsum⟩ := sep_sum
  have hρ0 : 0 < (2 - δ) / 2 := by linarith [hδ.2]
  obtain ⟨a₁, ha₁, hsm⟩ := small_pow ((2 - δ) / 2) hρ0 (by linarith [hδ.1]) (1 / (4 * (4 * K + 5))) (by positivity)
  obtain ⟨a₂, ha₂, hal⟩ := ljAlpha_near (1 / 2) (by norm_num)
  refine ⟨max a₁ a₂, ha₁.trans (le_max_left _ _), fun s hs X x y hx hy hne hlt hmin => ?_⟩
  have hs1 : a₁ ≤ s := (le_max_left _ _).trans hs
  have hs20 : 20 ≤ s := ha₁.trans hs1
  have hα := abs_le.1 (hal s ((le_max_right _ _).trans hs))
  have hd : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hα2 : ljAlpha s ≤ 2 := by linarith [hα.2]
  -- the power is large
  have hbig : 4 * (4 * K + 5) ≤ (2 / ‖y - x‖) ^ (s - 20) := by
    have h1 := hsm s hs1
    have h2 : (0 : ℝ) < ((2 - δ) / 2) ^ (s - 20) := Real.rpow_pos_of_pos hρ0 _
    have h3 : ((2 - δ) / 2) ^ (s - 20) ≤ 1 / (4 * (4 * K + 5)) := (le_mul_of_one_le_left h2.le (one_le_pow₀ (by linarith))).trans h1
    have h4 : 4 * (4 * K + 5) ≤ (((2 - δ) / 2) ^ (s - 20))⁻¹ := by
      rw [le_inv_comm₀ (by positivity) h2, ← one_div]
      exact h3
    refine h4.trans ?_
    rw [← Real.inv_rpow hρ0.le, inv_div]
    refine Real.rpow_le_rpow (div_nonneg two_pos.le (by linarith [hδ.2])) ?_ (by linarith)
    exact div_le_div_of_nonneg_left two_pos.le hd hlt.le
  have hclose := lj_close hs20 hK (by linarith [hα.1]) hd (by linarith [hδ.1]) hbig
  have hyx : y ∈ X.erase x := Finset.mem_erase.2 ⟨hne.symm, hy⟩
  have hrest : -(4 * K * (2 / ‖y - x‖) ^ 20) ≤ ∑ q ∈ (X.erase x).erase y, ljW s ‖q - x‖ := by
    have h1 := hsum X ‖y - x‖ hd hmin x hx
    have h2 : ∑ q ∈ (X.erase x).erase y, (‖y - x‖ / ‖q - x‖) ^ 20 ≤ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun q _ _ => by positivity).trans h1
    have h3 : ∀ q ∈ (X.erase x).erase y, -(4 * (2 / ‖y - x‖) ^ 20) * (‖y - x‖ / ‖q - x‖) ^ 20 ≤ ljW s ‖q - x‖ := by
      intro q hq
      have hqx := (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).1
      have hr : 0 < ‖q - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hqx)
      refine le_trans (le_of_eq ?_) (lj_lower_all hs20 hα2 hr)
      have h4 : 2 / ‖q - x‖ = 2 / ‖y - x‖ * (‖y - x‖ / ‖q - x‖) := by field_simp
      rw [h4, mul_pow]
      ring
    refine le_trans ?_ (Finset.sum_le_sum h3)
    rw [← Finset.mul_sum]
    have h5 : 0 ≤ 4 * (2 / ‖y - x‖) ^ 20 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h5]
  rw [pairEnergy_erase _ X hx, ← Finset.add_sum_erase _ _ hyx]
  linarith

/-- Pruning to a `(2 - δ)`-separated subset. Every deleted point pays at least one unit of energy. -/
theorem prune_lj (δ : ℝ) (hδ : 0 < δ ∧ δ < 1 / 10) : ∃ s₁ : ℝ, 20 ≤ s₁ ∧ ∀ s : ℝ, s₁ ≤ s → ∀ X : Finset E4, ∃ Z : Finset E4, Z ⊆ X ∧
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 2 - δ ≤ ‖q - p‖) ∧ pairEnergy (ljW s) Z + (X \ Z).card ≤ pairEnergy (ljW s) X := by
  obtain ⟨s₁, hs₁, hstep⟩ := prune_step δ hδ
  refine ⟨s₁, hs₁, fun s hs X => ?_⟩
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 2 - δ ≤ ‖q - p‖
    · exact ⟨X, Finset.Subset.refl X, hsep, by simp⟩
    push Not at hsep
    obtain ⟨p, hp, q, hq, hpq, hlt⟩ := hsep
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image X.offDiag (fun a : E4 × E4 => ‖a.2 - a.1‖) ⟨(p, q), Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩⟩
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.1 ha
    have hlt' : ‖a.2 - a.1‖ < 2 - δ := (hamin (p, q) (Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩)).trans_lt hlt
    have h1 := hstep s hs X a.1 a.2 hx hy hne hlt' fun u hu v hv huv => hamin (u, v) (Finset.mem_offDiag.2 ⟨hu, hv, huv⟩)
    obtain ⟨Z, hZ, hZsep, hZe⟩ := ih _ (Finset.erase_ssubset hx)
    have hxZ : a.1 ∉ Z := fun h => (Finset.mem_erase.1 (hZ h)).1 rfl
    refine ⟨Z, hZ.trans (Finset.erase_subset _ _), hZsep, ?_⟩
    have h2 : (X \ Z).card = (X.erase a.1 \ Z).card + 1 := by
      have h3 : X.erase a.1 \ Z = (X \ Z).erase a.1 := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [h3, Finset.card_erase_add_one (Finset.mem_sdiff.2 ⟨hx, hxZ⟩)]
    rw [h2]
    push_cast
    linarith

end D4Crystallization
