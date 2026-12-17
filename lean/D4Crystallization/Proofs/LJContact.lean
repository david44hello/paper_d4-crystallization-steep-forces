-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.DefsStep2
public import D4Crystallization.Proofs.PruningLJ
public import D4Crystallization.Proofs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.LinearCombination

/-! # (7.2) and (7.3): the Lennard–Jones virial identity and the contact energy bound

With `α = A_s / A_{2s}` and `W(r) = U_s(λ_s r) = α² (2/r)^{2s} - 2α (2/r)^s`:

* (7.2) `r W'(r) = -2s α² (2/r)^{2s} + 2s α (2/r)^s`, so summing over `H ∖ 0` gives
  `2s(α A_s - α² A_{2s})`, which vanishes because `α A_{2s} = A_s`.
* (7.3) With `p = (2/(2+u))^s` and `q = p - 1` one has the exact identity
  `W(2+u) - W(2) - W'(2) u = α² q² + 2α(α - 1)(q + s u / 2)`.
  Bernoulli gives `q + s u / 2 ≥ 0`, the minimal norm `2` of `H` gives `α ≥ 1`, and for
  `s ≥ 5`, `|u| ≤ 1/10` one has `q² ≥ u²`; hence `c = 1` works for every `δ < 1/10`.
-/

public section
noncomputable section
namespace D4Crystallization

/-! ## Facts on `H ∖ 0` and on the scale `λ_s` -/

private lemma hnz_mem (v : Hnz) : (v : E4) ∈ H ∧ (v : E4) ≠ 0 := v.2

private lemma hnz_two_le (v : Hnz) : 2 ≤ ‖(v : E4)‖ :=
  sec1_1_H_norms_proof.1 _ (hnz_mem v).1 (hnz_mem v).2

private lemma hnz_norm_pos (v : Hnz) : 0 < ‖(v : E4)‖ := by
  linarith [hnz_two_le v]

/-- `λ_s > 0` and `(2 λ_s)^{-s} = A_s / A_{2s}`. -/
private lemma scale_facts {s : ℝ} (hs : 4 < s) :
    0 < ljScale s ∧ (2 * ljScale s) ^ (-s) = Asum s / Asum (2 * s) := by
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
  have h3 : 1 / s * -s = -1 := by
    field_simp
  rw [h3, Real.rpow_neg_one, inv_div]

/-- `α = A_s / A_{2s} ≥ 1`, since `2/|v| ≤ 1` on `H ∖ 0`. -/
private lemma alpha_ge_one {s : ℝ} (hs : 4 < s) : 1 ≤ Asum s / Asum (2 * s) := by
  obtain ⟨h1, -, hA2, -⟩ := sec7_lj_params_proof s hs
  obtain ⟨h2, -, -, -⟩ := sec7_lj_params_proof (2 * s) (by linarith)
  rw [le_div_iff₀ hA2, one_mul]
  unfold Asum
  refine Summable.tsum_le_tsum (fun v => ?_) h2 h1
  have hr := hnz_two_le v
  have hx0 : 0 < 2 / ‖(v : E4)‖ := div_pos two_pos (by linarith)
  have hx1 : 2 / ‖(v : E4)‖ ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hr
  exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)

/-! ## Power identities and the derivative of `W` -/

/-- `(λ r)^{-s} = (2λ)^{-s} (2/r)^s`. -/
private lemma rpow_split {s lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    (lam * r) ^ (-s) = (2 * lam) ^ (-s) * (2 / r) ^ s := by
  have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos two_pos s).ne'
  have hls : lam ^ s ≠ 0 := (Real.rpow_pos_of_pos hlam s).ne'
  have hrs : r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
  rw [Real.mul_rpow hlam.le hr.le, Real.mul_rpow (by norm_num) hlam.le,
    Real.div_rpow (by norm_num) hr.le, Real.rpow_neg hlam.le, Real.rpow_neg hr.le,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

private lemma rpow_two_mul_neg {s x : ℝ} (hx : 0 < x) : x ^ (-2 * s) = (x ^ (-s)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  push_cast
  ring

private lemma rpow_two_mul {s x : ℝ} (hx : 0 ≤ x) : x ^ (2 * s) = (x ^ s) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- `r W'(r) = -2s (λ r)^{-2s} + 2s (λ r)^{-s}` for `λ, r > 0`. -/
private lemma ljW_deriv_mul {s r : ℝ} (hlam : 0 < ljScale s) (hr : 0 < r) :
    r * deriv (ljW s) r =
      -2 * s * (ljScale s * r) ^ (-2 * s) + 2 * s * (ljScale s * r) ^ (-s) := by
  have hx : 0 < ljScale s * r := mul_pos hlam hr
  have hlin : HasDerivAt (fun y : ℝ => ljScale s * y) (ljScale s) r := by
    simpa using (hasDerivAt_id' r).const_mul (ljScale s)
  have h1 := hlin.rpow_const (p := -2 * s) (Or.inl hx.ne')
  have h2 := hlin.rpow_const (p := -s) (Or.inl hx.ne')
  have hd : HasDerivAt (ljW s) (ljScale s * (-2 * s) * (ljScale s * r) ^ (-2 * s - 1) -
      2 * (ljScale s * -s * (ljScale s * r) ^ (-s - 1))) r := h1.sub (h2.const_mul 2)
  have hne := hx.ne'
  have hlne := hlam.ne'
  have hrne := hr.ne'
  rw [hd.deriv, Real.rpow_sub_one hne, Real.rpow_sub_one hne]
  field_simp
  ring

/-- `W(r) = (α (2/r)^s)² - 2 α (2/r)^s` for `r > 0`. -/
private lemma ljW_eq {s r : ℝ} (hs : 4 < s) (hr : 0 < r) :
    ljW s r = (Asum s / Asum (2 * s) * (2 / r) ^ s) ^ 2 -
      2 * (Asum s / Asum (2 * s) * (2 / r) ^ s) := by
  obtain ⟨hlam, hα⟩ := scale_facts hs
  show ljPot s (ljScale s * r) = _
  unfold ljPot
  rw [rpow_two_mul_neg (mul_pos hlam hr), rpow_split hlam hr, hα]

/-! ## (7.2) -/

theorem eq_7_2_lj_virial_proof (s : ℝ) (hs : 4 < s) :
    ∑' v : Hnz, ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ =
        2 * s * (Asum s / Asum (2 * s) * Asum s - (Asum s / Asum (2 * s)) ^ 2 * Asum (2 * s)) ∧
      2 * s * (Asum s / Asum (2 * s) * Asum s - (Asum s / Asum (2 * s)) ^ 2 * Asum (2 * s)) = 0 := by
  obtain ⟨h1, -, hA2, -⟩ := sec7_lj_params_proof s hs
  obtain ⟨h2, -, -, -⟩ := sec7_lj_params_proof (2 * s) (by linarith)
  obtain ⟨hlam, hα⟩ := scale_facts hs
  have hterm : ∀ v : Hnz, ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ =
      (-2 * s * (Asum s / Asum (2 * s)) ^ 2) * (2 / ‖(v : E4)‖) ^ (2 * s) +
        (2 * s * (Asum s / Asum (2 * s))) * (2 / ‖(v : E4)‖) ^ s := by
    intro v
    have hr := hnz_norm_pos v
    rw [ljW_deriv_mul hlam hr, rpow_two_mul_neg (mul_pos hlam hr), rpow_split hlam hr, hα,
      rpow_two_mul (div_pos two_pos hr).le]
    ring
  have hkey : Asum s / Asum (2 * s) * Asum (2 * s) = Asum s := by
    field_simp
  have hkey2 : (Asum s / Asum (2 * s)) ^ 2 * Asum (2 * s) =
      Asum s / Asum (2 * s) * Asum s := by
    rw [sq, mul_assoc, hkey]
  refine ⟨?_, ?_⟩
  · rw [tsum_congr hterm, (h2.mul_left _).tsum_add (h1.mul_left _), tsum_mul_left,
      tsum_mul_left]
    unfold Asum
    ring
  · rw [hkey2]
    ring

/-- (7.2), convergence: the series `∑ |v| W'(|v|)` is a combination of the convergent series
`A_{2s}` and `A_s`. -/
theorem eq_7_2_lj_virial_summable_proof (s : ℝ) (hs : 4 < s) :
    Summable fun v : Hnz => ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ := by
  obtain ⟨h1, -, -, -⟩ := sec7_lj_params_proof s hs
  obtain ⟨h2, -, -, -⟩ := sec7_lj_params_proof (2 * s) (by linarith)
  obtain ⟨hlam, hα⟩ := scale_facts hs
  have hterm : ∀ v : Hnz, ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ =
      (-2 * s * (Asum s / Asum (2 * s)) ^ 2) * (2 / ‖(v : E4)‖) ^ (2 * s) +
        (2 * s * (Asum s / Asum (2 * s))) * (2 / ‖(v : E4)‖) ^ s := by
    intro v
    have hr := hnz_norm_pos v
    rw [ljW_deriv_mul hlam hr, rpow_two_mul_neg (mul_pos hlam hr), rpow_split hlam hr, hα,
      rpow_two_mul (div_pos two_pos hr).le]
    ring
  exact ((h2.mul_left _).add (h1.mul_left _)).congr fun v => (hterm v).symm

/-! ## (7.3) -/

/-- Bernoulli: `1 - s u / 2 ≤ (2/(2+u))^s` for `s ≥ 1`, `u > -2`. -/
private lemma bern_lower {s u : ℝ} (hs : 1 ≤ s) (h2u : 0 < 2 + u) :
    1 - s * u / 2 ≤ (2 / (2 + u)) ^ s := by
  have hy : -1 ≤ -u / (2 + u) := by
    rw [le_div_iff₀ h2u]
    linarith
  have hy2 : -u / 2 ≤ -u / (2 + u) := by
    rw [le_div_iff₀ h2u]
    nlinarith [sq_nonneg u]
  have hb := one_add_mul_self_le_rpow_one_add hy hs
  have heq : 1 + -u / (2 + u) = 2 / (2 + u) := by
    field_simp
    ring
  rw [heq] at hb
  have hm : s * (-u / 2) ≤ s * (-u / (2 + u)) :=
    mul_le_mul_of_nonneg_left hy2 (by linarith)
  linarith

/-- `u² ≤ ((2/(2+u))^s - 1)²` for `s ≥ 5`, `|u| ≤ 1/10`. -/
private lemma gap_sq {s u : ℝ} (hs : 5 ≤ s) (hu : |u| ≤ 1 / 10) :
    u ^ 2 ≤ ((2 / (2 + u)) ^ s - 1) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  have h2u : 0 < 2 + u := by linarith
  have hbern := bern_lower (show (1 : ℝ) ≤ s by linarith) h2u
  set p := (2 / (2 + u)) ^ s with hp
  rcases le_total u 0 with hu0 | hu0
  · have hA : -u ≤ p - 1 := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ p - 1 + u) (by linarith : 0 ≤ p - 1 - u)]
  · have hone : p * (1 + u / 2) ^ s = 1 := by
      rw [hp, ← Real.mul_rpow (by positivity) (by linarith)]
      rw [show 2 / (2 + u) * (1 + u / 2) = 1 by field_simp, Real.one_rpow]
    have hb2 : 1 + s * (u / 2) ≤ (1 + u / 2) ^ s :=
      one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
    have hp0 : 0 ≤ p := by
      rw [hp]
      positivity
    have hle : p * (1 + s * (u / 2)) ≤ 1 := by
      calc p * (1 + s * (u / 2)) ≤ p * (1 + u / 2) ^ s := mul_le_mul_of_nonneg_left hb2 hp0
        _ = 1 := hone
    have hs1 : (0 : ℝ) ≤ s * (1 - u) / 2 - 1 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) (by linarith : (0 : ℝ) ≤ 1 / 10 - u)]
    have hk : 1 ≤ (1 - u) * (1 + s * (u / 2)) := by
      nlinarith [mul_nonneg hu0 hs1]
    have hpos : 0 < 1 + s * (u / 2) := by positivity
    have hpu : p ≤ 1 - u := by
      by_contra hcon
      nlinarith [mul_lt_mul_of_pos_right (not_le.mp hcon) hpos]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - p - u) (by linarith : 0 ≤ 1 - p + u)]

theorem eq_7_3_lj_contact_proof (δ : ℝ) (hδ : 0 < δ ∧ δ < 1 / 10) :
    ∃ c : ℝ, 0 < c ∧ ∃ s1 : ℝ, ∀ s : ℝ, s1 ≤ s → ∀ u : ℝ, |u| ≤ δ →
      ljW s 2 + deriv (ljW s) 2 * u + c * u ^ 2 ≤ ljW s (2 + u) := by
  refine ⟨1, one_pos, 5, fun s hs u hu => ?_⟩
  have hs4 : 4 < s := by linarith
  have hu' : |u| ≤ 1 / 10 := by linarith [hδ.2]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu'
  have h2u : 0 < 2 + u := by linarith
  obtain ⟨hlam, hα⟩ := scale_facts hs4
  have hα1 := alpha_ge_one hs4
  have hsq := gap_sq hs hu'
  have hbern := bern_lower (show (1 : ℝ) ≤ s by linarith) h2u
  have hD : deriv (ljW s) 2 = s * (Asum s / Asum (2 * s)) - s * (Asum s / Asum (2 * s)) ^ 2 := by
    have h := ljW_deriv_mul hlam two_pos
    rw [rpow_two_mul_neg (mul_pos hlam two_pos), rpow_split hlam two_pos, hα,
      div_self two_ne_zero, Real.one_rpow] at h
    linear_combination h / 2
  have hW2 : ljW s 2 = (Asum s / Asum (2 * s)) ^ 2 - 2 * (Asum s / Asum (2 * s)) := by
    rw [ljW_eq hs4 two_pos, div_self two_ne_zero, Real.one_rpow]
    ring
  rw [hD, hW2, ljW_eq hs4 h2u]
  set α := Asum s / Asum (2 * s)
  set p := (2 / (2 + u)) ^ s
  have hT1 : 0 ≤ (α ^ 2 - 1) * (p - 1) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  have hT2 : 0 ≤ α * (α - 1) * (p - 1 + s * u / 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith [hT1, hT2, hsq]

end D4Crystallization
