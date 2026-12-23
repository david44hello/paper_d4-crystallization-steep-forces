-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.ShellUse
public import D4Crystallization.Proofs.PruningLJ
public import D4Crystallization.Proofs.LatticeSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The rescaled Lennard–Jones potential for large exponents
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- The number `α = A_s / A_{2s}`. -/
def ljAlpha (s : ℝ) : ℝ := Asum s / Asum (2 * s)

theorem ljScale_facts {s : ℝ} (hs : 4 < s) : 0 < ljScale s ∧ (2 * ljScale s) ^ (-s) = ljAlpha s := by
  obtain ⟨-, hA1, hA2, -⟩ := sec7_lj_params_proof s hs
  have hs0 : s ≠ 0 := by linarith
  have h2 : 2 * ljScale s = (Asum (2 * s) / Asum s) ^ (1 / s) := by
    unfold ljScale
    ring
  have hpos : 0 < 2 * ljScale s := by
    rw [h2]
    exact Real.rpow_pos_of_pos (div_pos hA2 hA1) _
  refine ⟨by linarith, ?_⟩
  rw [h2, ← Real.rpow_mul (div_pos hA2 hA1).le]
  have h3 : 1 / s * -s = -1 := by field_simp
  rw [h3, Real.rpow_neg_one, inv_div, ljAlpha]

theorem scale_split {s lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) : (lam * r) ^ (-s) = (2 * lam) ^ (-s) * (2 / r) ^ s := by
  have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos two_pos s).ne'
  have hls : lam ^ s ≠ 0 := (Real.rpow_pos_of_pos hlam s).ne'
  have hrs : r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
  rw [Real.mul_rpow hlam.le hr.le, Real.mul_rpow (by norm_num) hlam.le, Real.div_rpow (by norm_num) hr.le, Real.rpow_neg hlam.le,
    Real.rpow_neg hr.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

theorem rpow_double {s x : ℝ} (hx : 0 < x) : x ^ (-2 * s) = (x ^ (-s)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  push_cast
  ring

/-- `W(r) = α² (2/r)^{2s} - 2 α (2/r)^s`. -/
theorem lj_formula {s r : ℝ} (hs : 4 < s) (hr : 0 < r) : ljW s r = (ljAlpha s * (2 / r) ^ s) ^ 2 - 2 * (ljAlpha s * (2 / r) ^ s) := by
  obtain ⟨hlam, hα⟩ := ljScale_facts hs
  change ljPot s (ljScale s * r) = _
  unfold ljPot
  rw [rpow_double (mul_pos hlam hr), scale_split hlam hr, hα]

/-- `r W'(r) = -2s α² (2/r)^{2s} + 2 s α (2/r)^s`. -/
theorem lj_virial {s r : ℝ} (hs : 4 < s) (hr : 0 < r) :
    r * deriv (ljW s) r = -2 * s * (ljAlpha s * (2 / r) ^ s) ^ 2 + 2 * s * (ljAlpha s * (2 / r) ^ s) := by
  obtain ⟨hlam, hα⟩ := ljScale_facts hs
  have hx : 0 < ljScale s * r := mul_pos hlam hr
  have hlin : HasDerivAt (fun y : ℝ => ljScale s * y) (ljScale s) r := by simpa using (hasDerivAt_id' r).const_mul (ljScale s)
  have h1 := hlin.rpow_const (p := -2 * s) (Or.inl hx.ne')
  have h2 := hlin.rpow_const (p := -s) (Or.inl hx.ne')
  have hd : HasDerivAt (ljW s) (ljScale s * (-2 * s) * (ljScale s * r) ^ (-2 * s - 1) -
      2 * (ljScale s * -s * (ljScale s * r) ^ (-s - 1))) r := h1.sub (h2.const_mul 2)
  have hne := hx.ne'
  have hlne := hlam.ne'
  have hrne := hr.ne'
  have h3 : r * deriv (ljW s) r = -2 * s * (ljScale s * r) ^ (-2 * s) + 2 * s * (ljScale s * r) ^ (-s) := by
    rw [hd.deriv, Real.rpow_sub_one hne, Real.rpow_sub_one hne]
    field_simp
    ring
  rw [h3, rpow_double hx, scale_split hlam hr, hα]

/-! ## Sums of large powers -/

/-- `s² ρ^{s - 20}` tends to zero. -/
theorem small_pow (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (κ : ℝ) (hκ : 0 < κ) : ∃ s₁ : ℝ, 20 ≤ s₁ ∧ ∀ s : ℝ, s₁ ≤ s → s ^ 2 * ρ ^ (s - 20) ≤ κ := by
  have hb : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg hρ hρ1)
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (-Real.log ρ) hb).const_mul (ρ ^ (-20 : ℝ))
  rw [mul_zero] at h1
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hκ))
  refine ⟨max a 20, le_max_right _ _, fun s hs => ?_⟩
  have h2 := ha s ((le_max_left _ _).trans hs)
  refine le_trans (le_of_eq ?_) h2.le
  rw [show s - 20 = s + (-20) by ring, Real.rpow_add hρ, Real.rpow_def_of_pos hρ s]
  have h3 : s ^ (2 : ℝ) = s ^ 2 := by exact_mod_cast Real.rpow_natCast s 2
  rw [h3, neg_neg]
  ring

theorem pow_split {x ρ s : ℝ} (hx : 0 < x) (hxρ : x ≤ ρ) (hs : 20 ≤ s) : x ^ s ≤ ρ ^ (s - 20) * x ^ 20 := by
  have h1 : x ^ s = x ^ (s - 20) * x ^ (20 : ℝ) := by rw [← Real.rpow_add hx]; ring_nf
  have h2 : x ^ (20 : ℝ) = x ^ 20 := by exact_mod_cast Real.rpow_natCast x 20
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxρ (by linarith)) (by positivity)

theorem Hfar_summable_inv (k : ℕ) (hk : 5 ≤ k) : Summable fun v : Hfar => (‖(v : E4)‖ ^ k)⁻¹ := by
  have h := summable_H_subset (S := Hfar) (fun v hv => hv.1) (s := (k : ℝ)) (by exact_mod_cast hk)
  refine h.congr fun v => ?_
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]

/-- `24 ≤ A_t ≤ 24 + K (5/7)^{t - 20}`. -/
theorem Asum_bounds : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 20 ≤ t → 24 ≤ Asum t ∧ Asum t ≤ 24 + K * (5 / 7) ^ (t - 20) := by
  set S : ℝ := ∑' v : Hfar, (‖(v : E4)‖ ^ 20)⁻¹ with hS
  have hsum := Hfar_summable_inv 20 (by norm_num)
  have hS0 : 0 ≤ S := tsum_nonneg fun v => by positivity
  refine ⟨2 ^ 20 * S + 1, by positivity, fun t ht => ?_⟩
  obtain ⟨h1, -, -, -⟩ := sec7_lj_params_proof t (by linarith)
  have hsplit : Asum t = 24 * (2 / 2) ^ t + ∑' v : Hfar, (2 / ‖(v : E4)‖) ^ t := tsum_shell_split (fun r => (2 / r) ^ t) h1
  rw [div_self (two_ne_zero), Real.one_rpow, mul_one] at hsplit
  have hnn : ∀ v : Hfar, 0 ≤ (2 / ‖(v : E4)‖) ^ t := fun v => by positivity
  have hle : ∀ v : Hfar, (2 / ‖(v : E4)‖) ^ t ≤ (5 / 7) ^ (t - 20) * 2 ^ 20 * (‖(v : E4)‖ ^ 20)⁻¹ := by
    intro v
    have h2 := Hfar_norm v
    have h3 : 2 / ‖(v : E4)‖ ≤ 5 / 7 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    refine (pow_split (div_pos two_pos (by linarith)) h3 ht).trans (le_of_eq ?_)
    rw [div_pow]
    ring
  have hs2 := hsum.mul_left ((5 / 7 : ℝ) ^ (t - 20) * 2 ^ 20)
  have h4 := (Summable.of_nonneg_of_le hnn hle hs2).tsum_le_tsum hle hs2
  rw [tsum_mul_left] at h4
  have h5 : 0 ≤ ∑' v : Hfar, (2 / ‖(v : E4)‖) ^ t := tsum_nonneg hnn
  have h6 : (0 : ℝ) ≤ (5 / 7 : ℝ) ^ (t - 20) := by positivity
  rw [hsplit]
  constructor <;> nlinarith

/-- `α → 1`. -/
theorem ljAlpha_near (ε : ℝ) (hε : 0 < ε) : ∃ s₁ : ℝ, 20 ≤ s₁ ∧ ∀ s : ℝ, s₁ ≤ s → |ljAlpha s - 1| ≤ ε := by
  obtain ⟨K, hK, hA⟩ := Asum_bounds
  obtain ⟨s₁, hs₁, hsmall⟩ := small_pow (5 / 7) (by norm_num) (by norm_num) (ε / K) (by positivity)
  refine ⟨s₁, hs₁, fun s hs => ?_⟩
  have h20 : 20 ≤ s := hs₁.trans hs
  have hbound : ∀ t : ℝ, s ≤ t → 24 ≤ Asum t ∧ Asum t ≤ 24 + ε := by
    intro t ht
    obtain ⟨h1, h2⟩ := hA t (h20.trans ht)
    refine ⟨h1, h2.trans ?_⟩
    have h3 := hsmall t (hs.trans ht)
    have h4 : (0 : ℝ) ≤ (5 / 7 : ℝ) ^ (t - 20) := by positivity
    have h5 : (5 / 7 : ℝ) ^ (t - 20) ≤ t ^ 2 * (5 / 7) ^ (t - 20) := le_mul_of_one_le_left h4 (one_le_pow₀ (by linarith))
    have h6 : K * (5 / 7 : ℝ) ^ (t - 20) ≤ K * (ε / K) := mul_le_mul_of_nonneg_left (h5.trans h3) hK.le
    have h7 : K * (ε / K) = ε := by field_simp
    linarith
  obtain ⟨a1, a2⟩ := hbound s le_rfl
  obtain ⟨b1, b2⟩ := hbound (2 * s) (by linarith)
  have h1 : ljAlpha s - 1 = (Asum s - Asum (2 * s)) / Asum (2 * s) := by
    rw [ljAlpha]
    field_simp
  rw [h1, abs_div, abs_of_pos (by linarith : 0 < Asum (2 * s)), div_le_iff₀ (by linarith)]
  have h2 : |Asum s - Asum (2 * s)| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith

/-! ## Tangents of powers -/

theorem rpow_tangent_lower {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) : 1 - p * (q - 1) ≤ q ^ (-p) := by
  rw [Real.rpow_def_of_pos hq]
  have h1 := Real.add_one_le_exp (Real.log q * -p)
  have h2 := Real.log_le_sub_one_of_pos hq
  nlinarith

theorem rpow_tangent_self {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) : q ^ (-p) ≤ 1 - p * q ^ (-p - 1) * (q - 1) := by
  have h1 := rpow_tangent_lower (inv_pos.2 hq) hp
  have h2 : (q⁻¹) ^ (-p) * q ^ (-p) = 1 := by
    rw [Real.inv_rpow hq.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
  have h3 : q ^ (-p - 1) = q ^ (-p) * q⁻¹ := by rw [Real.rpow_sub_one hq.ne']; rfl
  have h4 : 0 < q ^ (-p) := Real.rpow_pos_of_pos hq _
  have h5 := mul_le_mul_of_nonneg_right h1 h4.le
  rw [h2] at h5
  rw [h3]
  have h6 : p * (q ^ (-p) * q⁻¹) * (q - 1) = p * q ^ (-p) * (1 - q⁻¹) := by field_simp
  rw [h6]
  linarith

/-- The second order upper bound for a negative power. -/
theorem rpow_tangent_upper {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) :
    q ^ (-p) ≤ 1 - p * (q - 1) + p * (p + 1) * max 1 (q ^ (-p - 2)) * (q - 1) ^ 2 := by
  have h1 := rpow_tangent_self hq hp
  have hm1 : 1 ≤ max 1 (q ^ (-p - 2)) := le_max_left _ _
  have hm2 : q ^ (-p - 2) ≤ max 1 (q ^ (-p - 2)) := le_max_right _ _
  have hpp : 0 ≤ p * (p + 1) := by positivity
  rcases le_total 1 q with h | h
  · have h2 := rpow_tangent_lower hq (by linarith : 0 ≤ p + 1)
    rw [show -(p + 1) = -p - 1 by ring] at h2
    have h3 : p * (q - 1) * (1 - (p + 1) * (q - 1)) ≤ p * (q - 1) * q ^ (-p - 1) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hp (by linarith))
    have h4 : p * (p + 1) * (q - 1) ^ 2 * 1 ≤ p * (p + 1) * (q - 1) ^ 2 * max 1 (q ^ (-p - 2)) :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    linarith
  · have h2 := rpow_tangent_self hq (by linarith : 0 ≤ p + 1)
    rw [show -(p + 1) = -p - 1 by ring, show -p - 1 - 1 = -p - 2 by ring] at h2
    have h3 : p * (1 - q) * q ^ (-p - 1) ≤ p * (1 - q) * (1 - (p + 1) * q ^ (-p - 2) * (q - 1)) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hp (by linarith))
    have h4 : p * (p + 1) * (q - 1) ^ 2 * q ^ (-p - 2) ≤ p * (p + 1) * (q - 1) ^ 2 * max 1 (q ^ (-p - 2)) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    linarith

/-! ## The potential near a distant shell -/

/-- The bound for all terms at the shell of radius `l`. -/
def shellEps (s l : ℝ) : ℝ := (2 / (l - 1 / 10)) ^ s

theorem shellEps_nonneg {s l : ℝ} (hl : 14 / 5 ≤ l) : 0 ≤ shellEps s l :=
  Real.rpow_nonneg (div_nonneg two_pos.le (by linarith)) _

theorem shellEps_le_one {s l : ℝ} (hs : 0 ≤ s) (hl : 14 / 5 ≤ l) : shellEps s l ≤ 1 := by
  refine Real.rpow_le_one (div_nonneg two_pos.le (by linarith)) ?_ hs
  rw [div_le_one (by linarith)]
  linarith

theorem pow_le_shellEps {s l r : ℝ} (hs : 0 ≤ s) (hl : 14 / 5 ≤ l) (hr : l - 1 / 10 ≤ r) : (2 / r) ^ s ≤ shellEps s l := by
  refine Real.rpow_le_rpow (div_nonneg two_pos.le (by linarith)) ?_ hs
  exact div_le_div_of_nonneg_left two_pos.le (by linarith) hr

/-- `s² l¹² ε_l ≤ s² (20/27)^{s-20} · 3^{20} l^{-8}`. -/
theorem shellEps_decay {s l : ℝ} (hs : 20 ≤ s) (hl : 14 / 5 ≤ l) :
    l ^ 12 * shellEps s l ≤ (20 / 27) ^ (s - 20) * 3 ^ 20 * (l ^ 8)⁻¹ := by
  have hl0 : 0 < l := by linarith
  have h1 : 2 / (l - 1 / 10) ≤ 56 / 27 / l := by
    rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have h2 : 2 / (l - 1 / 10) ≤ 20 / 27 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h0 : 0 < 2 / (l - 1 / 10) := div_pos two_pos (by linarith)
  have h3 := pow_split h0 h2 hs
  have h4 : (2 / (l - 1 / 10)) ^ 20 ≤ 3 ^ 20 * (l ^ 20)⁻¹ := by
    calc (2 / (l - 1 / 10)) ^ 20 ≤ (3 / l) ^ 20 := by
          refine pow_le_pow_left₀ h0.le (h1.trans ?_) 20
          gcongr
          norm_num
      _ = 3 ^ 20 * (l ^ 20)⁻¹ := by rw [div_pow]; rfl
  have h5 : (0 : ℝ) ≤ (20 / 27 : ℝ) ^ (s - 20) := by positivity
  calc l ^ 12 * shellEps s l ≤ l ^ 12 * ((20 / 27) ^ (s - 20) * (3 ^ 20 * (l ^ 20)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
        gcongr
    _ = (20 / 27) ^ (s - 20) * 3 ^ 20 * (l ^ 8)⁻¹ := by field_simp

theorem lj_bounds {s l : ℝ} (hs : 20 ≤ s) (hα0 : 0 ≤ ljAlpha s) (hα2 : ljAlpha s ≤ 2) (hl : 14 / 5 ≤ l) :
    |ljW s l| ≤ 8 * shellEps s l ∧ |l * deriv (ljW s) l| ≤ 12 * s * shellEps s l := by
  have hy0 : 0 ≤ (2 / l) ^ s := by positivity
  have hy := pow_le_shellEps (by linarith : 0 ≤ s) hl (by linarith : l - 1 / 10 ≤ l)
  have hy1 : (2 / l) ^ s ≤ 1 := hy.trans (shellEps_le_one (by linarith) hl)
  rw [lj_formula (by linarith) (by linarith), lj_virial (by linarith) (by linarith)]
  generalize (2 / l) ^ s = y at *
  generalize ljAlpha s = α at *
  generalize shellEps s l = e at *
  have h1 : 0 ≤ α * y := by positivity
  have h2 : α * y ≤ 2 * y := by gcongr
  have h3 : (α * y) ^ 2 ≤ 4 * y := by nlinarith
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (α * y)]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (α * y), mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ s), mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ s),
      mul_nonneg (by linarith : 0 ≤ s) h1, mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ s), mul_nonneg (by linarith : 0 ≤ s) (sq_nonneg (α * y))]

theorem lj_lower {s r : ℝ} (hs : 20 ≤ s) (hα2 : ljAlpha s ≤ 2) (hr : 0 < r) : -(4 * (2 / r) ^ s) ≤ ljW s r := by
  have hy0 : 0 ≤ (2 / r) ^ s := by positivity
  rw [lj_formula (by linarith) hr]
  nlinarith [sq_nonneg (ljAlpha s * (2 / r) ^ s)]

theorem lj_power {l d : ℝ} (hl0 : 0 < l) (hd0 : 0 < d) (p : ℝ) : (2 / d) ^ (2 * p) = (2 / l) ^ (2 * p) * (d ^ 2 / l ^ 2) ^ (-p) := by
  have h1 : d ^ 2 / l ^ 2 = (d / l) ^ (2 : ℝ) := by
    rw [← div_pow]
    exact_mod_cast (Real.rpow_natCast (d / l) 2).symm
  have h2 : 2 / d = 2 / l * (d / l)⁻¹ := by field_simp
  rw [h1, ← Real.rpow_mul (by positivity), h2, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 2
  ring

theorem lj_ratio {l d : ℝ} (hl : 14 / 5 ≤ l) (hd1 : l - 1 / 10 ≤ d) (hd2 : d ≤ l + 1 / 10) : (d ^ 2 / l ^ 2 - 1) ^ 2 ≤ (d - l) ^ 2 := by
  have hl0 : 0 < l := by linarith
  have h1 : d ^ 2 / l ^ 2 - 1 = (d - l) * ((d + l) / l ^ 2) := by field_simp; ring
  rw [h1, mul_pow]
  have h2 : (d + l) / l ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h3 : 0 ≤ (d + l) / l ^ 2 := div_nonneg (by linarith) (by positivity)
  have h4 : ((d + l) / l ^ 2) ^ 2 ≤ 1 := pow_le_one₀ h3 h2
  exact mul_le_of_le_one_right (sq_nonneg _) h4

/-- The coefficient of the quadratic term. -/
theorem lj_coefficient {s l d : ℝ} (hs : 20 ≤ s) (hl : 14 / 5 ≤ l) (hd1 : l - 1 / 10 ≤ d) :
    (2 / l) ^ s * max 1 ((d ^ 2 / l ^ 2) ^ (-(s / 2) - 2)) ≤ 2 * shellEps s l := by
  have hl0 : 0 < l := by linarith
  have hd0 : 0 < d := by linarith
  have hy0 : 0 ≤ (2 / l) ^ s := by positivity
  have hs2 := lj_power hl0 hd0 (s / 2)
  rw [show 2 * (s / 2) = s by ring] at hs2
  have hq0 : 0 < d ^ 2 / l ^ 2 := by positivity
  have hy := pow_le_shellEps (by linarith : 0 ≤ s) hl (by linarith : l - 1 / 10 ≤ l)
  have he := shellEps_nonneg (s := s) hl
  rw [mul_max_of_nonneg _ _ hy0, mul_one]
  refine max_le (by linarith) ?_
  have h4 : (27 / 28 : ℝ) ≤ d / l := by
    rw [div_le_div_iff₀ (by norm_num) hl0]
    linarith
  have h5 : (27 / 28 : ℝ) ^ 4 ≤ (d ^ 2 / l ^ 2) ^ 2 := by
    have h6 : (d ^ 2 / l ^ 2) ^ 2 = (d / l) ^ 4 := by rw [← div_pow, ← pow_mul]
    rw [h6]
    exact pow_le_pow_left₀ (by norm_num) h4 4
  generalize d ^ 2 / l ^ 2 = q at *
  have h1 : q ^ (-(s / 2) - 2) = q ^ (-(s / 2)) * (q ^ 2)⁻¹ := by
    rw [Real.rpow_sub hq0]
    have h6 : q ^ (2 : ℝ) = q ^ 2 := by exact_mod_cast Real.rpow_natCast q 2
    rw [h6]
    rfl
  rw [h1, ← mul_assoc, ← hs2]
  have h2 := pow_le_shellEps (by linarith : 0 ≤ s) hl hd1
  have h6 : (1 / 2 : ℝ) ≤ q ^ 2 := le_trans (by norm_num) h5
  have h3 : (q ^ 2)⁻¹ ≤ 2 := by
    calc (q ^ 2)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h6
      _ = 2 := by norm_num
  calc (2 / d) ^ s * (q ^ 2)⁻¹ ≤ shellEps s l * 2 := mul_le_mul h2 h3 (by positivity) he
    _ = 2 * shellEps s l := by ring

theorem lj_algebra {s q Q1 Q2 m y α e g : ℝ} (hs : 20 ≤ s) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (hy0 : 0 ≤ y) (hm1 : 1 ≤ m) (he : 0 ≤ e)
    (hcoef : y * m ≤ 2 * e) (hqd : (q - 1) ^ 2 ≤ g ^ 2) (hlow : 1 - s * (q - 1) ≤ Q2)
    (hup : Q1 ≤ 1 - s / 2 * (q - 1) + s / 2 * (s / 2 + 1) * m * (q - 1) ^ 2) :
    (α * y) ^ 2 - 2 * (α * y) + (-2 * s * (α * y) ^ 2 + 2 * s * (α * y)) / 2 * (q - 1) - 4 * s ^ 2 * e * g ^ 2 ≤
      α ^ 2 * (y ^ 2 * Q2) - 2 * (α * (y * Q1)) := by
  have e1 : α ^ 2 * y ^ 2 * (1 - s * (q - 1)) ≤ α ^ 2 * y ^ 2 * Q2 := mul_le_mul_of_nonneg_left hlow (by positivity)
  have e2 : α * y * Q1 ≤ α * y * (1 - s / 2 * (q - 1) + s / 2 * (s / 2 + 1) * m * (q - 1) ^ 2) := mul_le_mul_of_nonneg_left hup (by positivity)
  have e3 : α * y * (s / 2 * (s / 2 + 1) * m * (q - 1) ^ 2) ≤ 2 * s ^ 2 * e * g ^ 2 := by
    have h1 : s / 2 * (s / 2 + 1) ≤ s ^ 2 / 2 := by nlinarith
    have h2 : 0 ≤ s / 2 * (s / 2 + 1) := by nlinarith
    have h3 : 0 ≤ y * m := mul_nonneg hy0 (by linarith)
    calc α * y * (s / 2 * (s / 2 + 1) * m * (q - 1) ^ 2) = α * (s / 2 * (s / 2 + 1)) * (y * m) * (q - 1) ^ 2 := by ring
      _ ≤ 2 * (s ^ 2 / 2) * (2 * e) * g ^ 2 := by gcongr
      _ = 2 * s ^ 2 * e * g ^ 2 := by ring
  linarith

/-- The second order lower bound in the squared distance. -/
theorem lj_tangent {s l d : ℝ} (hs : 20 ≤ s) (hα0 : 0 ≤ ljAlpha s) (hα2 : ljAlpha s ≤ 2) (hl : 14 / 5 ≤ l) (hd : |d - l| ≤ 1 / 10) :
    ljW s l + deriv (ljW s) l / (2 * l) * (d ^ 2 - l ^ 2) - 4 * s ^ 2 * shellEps s l * (d - l) ^ 2 ≤ ljW s d := by
  have hl0 : 0 < l := by linarith
  rw [abs_le] at hd
  have hd0 : 0 < d := by linarith
  have hq0 : 0 < d ^ 2 / l ^ 2 := by positivity
  have hs2 := lj_power hl0 hd0 (s / 2)
  rw [show 2 * (s / 2) = s by ring] at hs2
  have hsq : ((2 / d) ^ s) ^ 2 = ((2 / l) ^ s) ^ 2 * (d ^ 2 / l ^ 2) ^ (-s) := by
    have h1 : ∀ x : ℝ, 0 < x → (x ^ s) ^ 2 = x ^ (2 * s) := by
      intro x hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      congr 1
      push_cast
      ring
    rw [h1 _ (by positivity), h1 _ (by positivity)]
    exact lj_power hl0 hd0 s
  have hder : deriv (ljW s) l / (2 * l) * (d ^ 2 - l ^ 2) = l * deriv (ljW s) l / 2 * (d ^ 2 / l ^ 2 - 1) := by field_simp
  have h := lj_algebra hs hα0 hα2 (by positivity : 0 ≤ (2 / l) ^ s) (le_max_left _ _) (shellEps_nonneg (s := s) hl)
    (lj_coefficient hs hl (by linarith : l - 1 / 10 ≤ d)) (lj_ratio hl (by linarith) (by linarith)) (rpow_tangent_lower hq0 (by linarith : 0 ≤ s))
    (rpow_tangent_upper hq0 (by linarith : 0 ≤ s / 2))
  rw [← hsq, ← hs2] at h
  rw [hder, lj_virial (by linarith : 4 < s) hl0, lj_formula (by linarith) hl0, lj_formula (by linarith) hd0, mul_pow (ljAlpha s) ((2 / d) ^ s)]
  exact h

end D4Crystallization
