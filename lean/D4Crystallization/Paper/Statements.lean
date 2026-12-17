-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.RieszLimit
public import D4Crystallization.Proofs.GaussianDensity
public import D4Crystallization.Proofs.LJContact
public import D4Crystallization.Proofs.Pressure
public import D4Crystallization.Proofs.Shells
public import D4Crystallization.Proofs.LJUpper
public import D4Crystallization.Proofs.AdmissionExtra
public import D4Crystallization.Proofs.Interface
public import D4Crystallization.Proofs.Homothety
public import D4Crystallization.Proofs.Thermo
public import D4Crystallization.Proofs.RieszLower
public import D4Crystallization.Proofs.Riesz
public import D4Crystallization.Proofs.PruningLJ
public import D4Crystallization.Proofs.LoomisWhitney
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Kernel
public import D4Crystallization.Proofs.Admission
public import D4Crystallization.DefsStep2

/-!
# Statements

One theorem per formalized claim or proof step of the paper *Four-dimensional crystallization holds
for steep forces*. Each docstring names the result or equation of the paper.

Theorem 1.2 (the finite-window coercive pressure inequality) rests on the computer-assisted
geometric inequalities of the four-dimensional sphere packing theorem and on Sections 2–5 of the
paper; it is not formalized here. The deductions of Section 6 from it are stated as implications
whose hypothesis `WeakPressure V` is the weak form of (1.10), which follows from Theorem 1.2 and is
the form that the deductions of §6.1 and §6.4 use (§§6.2–6.3 also use the coercive term; they are not
formalized here). `CLAIM_MAP.tsv`
records what is outside the formalization.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter

/-! ## Section 1.1: the lattice `H` -/

/-- (1.2) `Q₀ ∈ O(4)` and `Q₀(√2 D₄) = H`. -/
theorem eq_1_2_Q0_orthogonal_image :
    Q0 ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (fun x : E4 => Matrix.toEuclideanLin Q0 ((√2 : ℝ) • x)) '' D4 = H :=
  eq_1_2_Q0_orthogonal_image_proof

/-- §1.1: `H` is an additive subgroup of `ℝ⁴` containing `2ℤ⁴`, and the half-open cube `[0,2)⁴`,
a fundamental cell of `2ℤ⁴` of volume `16`, contains exactly two points of `H`. These are the facts from
which the paper's covolume `|H| = 8` follows; the type below asserts no volume. -/
theorem sec1_1_H_lattice_covolume :
    (0 : E4) ∈ H ∧ (∀ v ∈ H, ∀ w ∈ H, v - w ∈ H) ∧
      (∀ z : Fin 4 → ℤ, WithLp.toLp 2 (fun i => 2 * (z i : ℝ)) ∈ H) ∧
      (H ∩ {x : E4 | ∀ i, 0 ≤ x i ∧ x i < 2}).ncard = 2 :=
  sec1_1_H_lattice_covolume_proof

/-- §1.1: `H` has minimal nonzero vector length `2`, and its nonzero squared lengths form
`4ℤ_{≥1}`. -/
theorem sec1_1_H_norms :
    (∀ v ∈ H, v ≠ 0 → 2 ≤ ‖v‖) ∧ (∀ v ∈ H, ∃ k : ℕ, ‖v‖ ^ 2 = 4 * k) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ v ∈ H, ‖v‖ ^ 2 = 4 * k :=
  sec1_1_H_norms_proof

/-- §1.1: `H` has covering radius `√2`. -/
theorem sec1_1_H_covering_radius :
    (∀ x : E4, ∃ h ∈ H, dist x h ≤ √2) ∧ ∃ x : E4, ∀ h ∈ H, √2 ≤ dist x h :=
  sec1_1_H_covering_radius_proof

/-- (1.3) The root shell: `R = {±2eₖ} ∪ {(±1, ±1, ±1, ±1)}` and `|R| = 24`. -/
theorem eq_1_3_root_shell :
    R = {x : E4 | (∃ k : Fin 4, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          x = WithLp.toLp 2 (fun i => if i = k then 2 * σ else 0)) ∨
        ∀ i, x i = 1 ∨ x i = -1} ∧
      R.ncard = 24 :=
  eq_1_3_root_shell_proof

/-- Appendix A, Table 2: the first twelve shell multiplicities `n_{2√k}`, `k = 1, …, 12`, and the
formula `n_{2√k} = 24 ∑_{d ∣ k, d odd} d` for these `k`. -/
theorem app_A_shell_table :
    (List.range 12).map (fun i => shellCount (i + 1)) =
        [24, 24, 96, 24, 144, 96, 192, 24, 312, 144, 288, 96] ∧
      ∀ k ∈ Finset.Icc 1 12, shellCount k = 24 * ∑ d ∈ k.divisors with Odd d, d :=
  app_A_shell_table_proof

/-- §1.1: the shell multiplicities grow at most cubically in the radius: `n_l ≤ C'_H l³` with
`l = 2√k`. -/
theorem sec1_1_shell_growth :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (shellCount k : ℝ) ≤ C * (2 * √(k : ℝ)) ^ 3 :=
  sec1_1_shell_growth_proof

/-! ## Section 1.1: the steep repulsive class -/

/-- Lemma 1.1 (1) and (2): Gaussian potentials `e^{-a r²}` with `a ≥ a₀` and Riesz potentials
`r^{-s}` with `s ≥ s₀` belong to `𝒱(η, u₀, K, δ₀)` with `u₀ = (4K)⁻¹`. -/
theorem lemma_1_1_gaussian_riesz (η K δ0 : ℝ) (hη : 0 < η ∧ η < 1 / 10) (hK : 2 ≤ K)
    (hδ : 0 < δ0 ∧ δ0 < 1 / 10) :
    ∃ a0 s0 : ℝ,
      (∀ a : ℝ, a0 ≤ a → SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ 2)) ∧
        ∀ s : ℝ, s0 ≤ s → SteepClass η (1 / (4 * K)) K δ0 fun r => r ^ (-s) :=
  lemma_1_1_gaussian_riesz_proof η K δ0 hη hK hδ

/-- Lemma 1.1 (3): stretched exponentials `e^{-a r^β}` (`β ≥ 1`, `a ≥ a₀(β)`) and Yukawa potentials
`e^{-κ r}/r` (`κ ≥ κ₀`) belong to `𝒱(η, u₀, K, δ₀)` with `u₀ = (4K)⁻¹`. -/
theorem lemma_1_1_stretched_yukawa (η K δ0 : ℝ) (hη : 0 < η ∧ η < 1 / 10) (hK : 2 ≤ K)
    (hδ : 0 < δ0 ∧ δ0 < 1 / 10) :
    (∀ β : ℝ, 1 ≤ β → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
        SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ β)) ∧
      ∃ κ0 : ℝ, ∀ κ : ℝ, κ0 ≤ κ →
        SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-κ * r) / r :=
  lemma_1_1_stretched_yukawa_proof η K δ0 hη hK hδ

/-- §1.1, after (1.7): condition (1.7) gives `P/D ∈ [1, 2]`. -/
theorem sec1_1_P_div_D (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hδ : 0 < δ0 ∧ δ0 < 1 / 10)
    (hV : SteepClass η u0 K δ0 V) :
    0 < Dforce V ∧ Dforce V ≤ Ppress V ∧ Ppress V ≤ 2 * Dforce V :=
  sec1_1_P_div_D_proof η u0 K δ0 V hδ hV

/-- Lemma 4.3 (first-shell quadratic steepness): for `K ≥ 2` and `u₀(K) = (4K)⁻¹`, the Gaussian
`e^{-a r²}` with `a ≥ K + 1` and the Riesz potential `r^{-s}` with `s ≥ 12K` satisfy (4.11)
`V(2 + u) ≥ V(2) - D u + K D u²` for `|u| ≤ u₀(K)`, with `D = -V'(2) > 0`. -/
theorem lemma_4_3_quad_steep (K : ℝ) (hK : 2 ≤ K) :
    (∀ a : ℝ, K + 1 ≤ a →
        0 < Dforce (fun r => Real.exp (-a * r ^ 2)) ∧ ∀ u : ℝ, |u| ≤ 1 / (4 * K) →
          Real.exp (-a * 2 ^ 2) - Dforce (fun r => Real.exp (-a * r ^ 2)) * u +
              K * Dforce (fun r => Real.exp (-a * r ^ 2)) * u ^ 2 ≤
            Real.exp (-a * (2 + u) ^ 2)) ∧
      ∀ s : ℝ, 12 * K ≤ s →
        0 < Dforce (fun r => r ^ (-s)) ∧ ∀ u : ℝ, |u| ≤ 1 / (4 * K) →
          (2 : ℝ) ^ (-s) - Dforce (fun r => r ^ (-s)) * u + K * Dforce (fun r => r ^ (-s)) * u ^ 2 ≤
            (2 + u) ^ (-s) :=
  lemma_4_3_quad_steep_proof K hK

/-! ## Section 2 -/

/-- Lemma 2.1 (reduction to a separated configuration), (2.1): for `V ∈ 𝒱(η, u₀, K, δ₀)`, a finite
`X ⊂ ℝ⁴` and a maximal `2/(1+η)`-separated `Z ⊆ X` with `m = |X ∖ Z|`, the energy-plus-pressure
excess of `X` is at least that of `Z` plus `D m`. -/
theorem lemma_2_1_pruning (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hη : 0 < η)
    (hV : SteepClass η u0 K δ0 V) (X Z : Finset E4) (hZ : MaximalSeparated (2 / (1 + η)) X Z) :
    pressureLHS V Z - Z.card * Estar V + Dforce V * ((X.card : ℝ) - Z.card) ≤
      pressureLHS V X - X.card * Estar V :=
  lemma_2_1_pruning_proof η u0 K δ0 V hη hV X Z hZ

/-- Lemma 2.2 (covering cosine of the `D₄` root directions), (2.4): every unit vector `u ∈ S³` has
`u · r̂ ≥ 1/√2` for some `r̂ = r/2`, `r ∈ R`. -/
theorem lemma_2_2_covering_cosine (u : E4) (hu : ‖u‖ = 1) :
    ∃ r ∈ R, 1 / √2 ≤ inner ℝ u ((1 / 2 : ℝ) • r) :=
  lemma_2_2_covering_cosine_proof u hu

/-! ## Section 6: thermodynamic consequences and the 4D Riesz constant -/

/-- Theorem 1.3 (1), proof in §6.1 ((6.1)–(6.2)): for `V ∈ 𝒱(η, u₀, K, δ₀)` satisfying the weak form
of (1.10), every locally finite `Λ ⊂ ℝ⁴` with lower density at least `1/8` has `E̲_V(Λ) ≥ E_*`, and
with upper density at least `1/8` has `Ē_V(Λ) ≥ E_*`. Deduction step: the hypothesis
`WeakPressure V` follows from Theorem 1.2, which is not formalized here. -/
theorem theorem_1_3_1_of_weakPressure (η u0 K δ0 : ℝ) (V : ℝ → ℝ)
    (hV : SteepClass η u0 K δ0 V) (hP : WeakPressure V) (Λ : Set E4) (hΛ : LocallyFiniteSet Λ) :
    (1 / 8 ≤ lowerDensity Λ → ENNReal.ofReal (Estar V) ≤ lowerEnergy V Λ) ∧
      (1 / 8 ≤ upperDensity Λ → ENNReal.ofReal (Estar V) ≤ upperEnergy V Λ) :=
  theorem_1_3_1_of_weakPressure_proof η u0 K δ0 V hV hP Λ hΛ

/-- Theorem 1.3 (1), equality: every rigid motion of `H` has lower and upper limiting energy `E_*`
(§6.1). Deduction step for the lower bound: the hypothesis `WeakPressure V` follows from Theorem 1.2. -/
theorem theorem_1_3_1_H_attains (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hV : SteepClass η u0 K δ0 V)
    (hP : WeakPressure V) (f : E4 ≃ᵢ E4) :
    lowerEnergy V (f '' H) = ENNReal.ofReal (Estar V) ∧
      upperEnergy V (f '' H) = ENNReal.ofReal (Estar V) :=
  theorem_1_3_1_H_attains_proof η u0 K δ0 V hV hP f

/-- (6.12) For `s > 4` the Epstein zeta series of `D₄` converges, `E_* = ζ_H(s) = 2^{-s/2} ζ_{D₄}(s)`
for `V = r^{-s}`, and `8^{s/4} E_* = 2^{s/4} ζ_{D₄}(s)`. -/
theorem eq_6_12_zeta_scale (s : ℝ) (hs : 4 < s) :
    Summable (fun v : {v : E4 // v ∈ D4 ∧ v ≠ 0} => ‖(v : E4)‖ ^ (-s)) ∧
      Estar (fun r => r ^ (-s)) = 2 ^ (-s / 2) * zetaD4 s ∧
        (8 : ℝ) ^ (s / 4) * Estar (fun r => r ^ (-s)) = 2 ^ (s / 4) * zetaD4 s :=
  eq_6_12_zeta_scale_proof s hs

/-- Theorem 1.4 (1), upper half of (1.14), proved in §6.4 ((6.15)–(6.17)) by a lattice-cube
construction for every `s > 4`:
`ℰ_s([0,1]⁴; N) / N^{1+s/4} - 2^{s/4} ζ_{D₄}(s) ≤ -c_s N^{-1/4}` with `c_s = 2^{-(s+3)/4}`, `N ≥ 2`. -/
theorem theorem_1_4_1_upper (s : ℝ) (hs : 4 < s) (N : ℕ) (hN : 2 ≤ N) :
    minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ≤
      -(2 : ℝ) ^ (-(s + 3) / 4) * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
  theorem_1_4_1_upper_proof s hs N hN

/-- Theorem 1.4 (1), lower half of (1.14), proved in §6.4 ((6.13)–(6.14)) from (1.10): if the weak form
of (1.10) holds for `V = r^{-s}`, `s > 4`, then
`ℰ_s([0,1]⁴; N) / N^{1+s/4} - 2^{s/4} ζ_{D₄}(s) ≥ -C_s N^{-1/4}` for all `N ≥ 2`. Deduction step:
the hypothesis `WeakPressure` follows from Theorem 1.2, which is not formalized here. -/
theorem theorem_1_4_1_lower_of_weakPressure (s : ℝ) (hs : 4 < s)
    (hP : WeakPressure fun r => r ^ (-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      -C * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s :=
  theorem_1_4_1_lower_of_weakPressure_proof s hs hP

/-! ## Section 7: Lennard–Jones -/

/-- (1.17) and §7.1: for `s > 4` the lattice sums `A_s, A_{2s}` are positive and finite, and the
per-particle `U_s`-energy of `λH`, `∑_{v ∈ H ∖ 0} U_s(λ|v|)`, is at least `e_s` for every `λ > 0`,
with equality exactly at `λ = λ_s`. -/
theorem sec7_lj_params (s : ℝ) (hs : 4 < s) :
    Summable (fun v : Hnz => (2 / ‖(v : E4)‖) ^ s) ∧ 0 < Asum s ∧ 0 < Asum (2 * s) ∧
      ∀ lam : ℝ, 0 < lam →
        ljEnergy s ≤ ∑' v : Hnz, ljPot s (lam * ‖(v : E4)‖) ∧
          (∑' v : Hnz, ljPot s (lam * ‖(v : E4)‖) = ljEnergy s ↔ lam = ljScale s) :=
  sec7_lj_params_proof s hs

/-- Theorem 1.5 (1), upper half of (1.18), proved in §7.1 by a lattice-cube construction:
`inf_{|X| = N} ∑_{x ≠ y} U_s(|x - y|) ≤ N e_s + C_s N^{3/4}` for all `N ≥ 2`, for every `s > 5`. -/
theorem theorem_1_5_1_upper (s : ℝ) (hs : 5 < s) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ljMin s N ≤ N * ljEnergy s + C * (N : ℝ) ^ (3 / 4 : ℝ) :=
  theorem_1_5_1_upper_proof s hs

/-- §7.1, the sharp surface law: the four-dimensional Loomis–Whitney inequality
`|U| ≤ ∏ᵢ |πᵢ(U)|^{1/3}` for the coordinate-deletion projections `πᵢ : ℝ⁴ → ℝ³`, here for every
compact `U` (the paper applies it to a finite union of closed balls). -/
theorem sec7_loomis_whitney (U : Set E4) (hU : IsCompact U) :
    volume U ^ 3 ≤ ∏ i : Fin 4, volume (deleteCoord i '' U) :=
  sec7_loomis_whitney_proof U hU

/-! ## Further steps of the paper's own proofs -/

/-- The packing count used to derive (3.17) in the proof of Proposition 3.3: for a finite packing `Y` (distinct
points at distance at least `2`), every closed ball of radius `ρ ≥ 0` contains at most `(ρ + 1)⁴`
points of `Y`. -/
theorem prop_3_3_packing_count (Y : Finset E4)
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 ≤ ‖y - y'‖) (y : E4) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((Y.filter fun q => ‖q - y‖ ≤ ρ).card : ℝ) ≤ (ρ + 1) ^ 4 :=
  prop_3_3_packing_count_proof Y hY y ρ hρ

/-- The pigeonhole step in the proof of Proposition 3.3, supplying the quiet-layer inequality of (3.15): for `ε, τ, L > 0` there is
`J ≥ 2`, depending only on `(ε, L, τ)`, such that every nondecreasing sequence `W` with
`τ b ≤ W₁` and `W_j ≤ 24 (jL + 1)⁴ b` (`j ≥ 1`, (3.17)) has some `j ∈ [2, J]` with
`W_{j+1} - W_{j-1} ≤ ε W_{j-1}`. -/
theorem prop_3_3_pigeonhole (ε τ L : ℝ) (hε : 0 < ε) (hτ : 0 < τ) (hL : 0 < L) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ b : ℝ, 0 < b → ∀ W : ℕ → ℝ, Monotone W → τ * b ≤ W 1 →
      (∀ j : ℕ, 1 ≤ j → W j ≤ 24 * ((j : ℝ) * L + 1) ^ 4 * b) →
        ∃ j : ℕ, 2 ≤ j ∧ j ≤ J ∧ W (j + 1) - W (j - 1) ≤ ε * W (j - 1) :=
  prop_3_3_pigeonhole_proof ε τ L hε hτ hL

/-- (3.19), the homothety return to `Z` (its equality and its final lower bound): for `η > 0`, `Z = (1+η)⁻¹ Y` and `z_p = (1+η)⁻¹ p`,
`U_p(Z) = (1+η)⁻⁴ |Vor_Y(p) ∩ B_{(1+η)√2}(p)| ≥ U_p(Y) - 8π²η`. -/
theorem eq_3_19_homothety_return (Y : Set E4) (η : ℝ) (hη : 0 < η) (p : E4) :
    localVolume ((fun x => (1 + η)⁻¹ • x) '' Y) ((1 + η)⁻¹ • p) =
        (1 + η) ^ (-4 : ℤ) *
          (volume (voronoiCell Y p ∩ Metric.ball p ((1 + η) * √2))).toReal ∧
      localVolume Y p - 8 * π ^ 2 * η ≤
        localVolume ((fun x => (1 + η)⁻¹ • x) '' Y) ((1 + η)⁻¹ • p) :=
  eq_3_19_homothety_return_proof Y η hη p

/-- (5.9), the cancellation of the linear coefficient of `T` in the proof of Theorem 1.2:
`-D + ∑_{l ≥ √8} (n_l l / 48) V'(l) + (2/3) P = (1/48) ∑_{v ∈ H ∖ 0} |v| V'(|v|) + (2/3) P = 0`, with the
shell sum written over the vectors of `H` of length at least `√8`. -/
theorem eq_5_9_linear_cancel (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hV : SteepClass η u0 K δ0 V) :
    -Dforce V + (1 / 48) * ∑' v : Hfar, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ + (2 / 3) * Ppress V =
        (1 / 48) * ∑' v : Hnz, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ + (2 / 3) * Ppress V ∧
      (1 / 48) * ∑' v : Hnz, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ + (2 / 3) * Ppress V = 0 :=
  eq_5_9_linear_cancel_proof η u0 K δ0 V hV

/-- §5.2, proof of Theorem 1.2: `3/2 ≤ P/D ≤ 3/2 + Ξ(V)/32` for `V ∈ 𝒱(η, u₀, K, δ₀)`. -/
theorem sec5_2_P_div_D_sharp (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hV : SteepClass η u0 K δ0 V) :
    (3 / 2) * Dforce V ≤ Ppress V ∧ Ppress V ≤ (3 / 2 + Xi V / 32) * Dforce V :=
  sec5_2_P_div_D_sharp_proof η u0 K δ0 V hV

/-- (7.2), the equilibrium dilation condition: for `s > 4`, `W(r) = U_s(λ_s r)` and
`α = A_s / A_{2s}`, `∑_{v ∈ H ∖ 0} |v| W'(|v|) = 2s(α A_s - α² A_{2s}) = 0`. -/
theorem eq_7_2_lj_virial (s : ℝ) (hs : 4 < s) :
    ∑' v : Hnz, ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ =
        2 * s * (Asum s / Asum (2 * s) * Asum s - (Asum s / Asum (2 * s)) ^ 2 * Asum (2 * s)) ∧
      2 * s * (Asum s / Asum (2 * s) * Asum s - (Asum s / Asum (2 * s)) ^ 2 * Asum (2 * s)) = 0 :=
  eq_7_2_lj_virial_proof s hs

/-- (7.2), convergence: for `s > 4` the series `∑_{v ∈ H ∖ 0} |v| W'(|v|)` with `W(r) = U_s(λ_s r)`
converges, so the identity `eq_7_2_lj_virial` is an identity of convergent series. -/
theorem eq_7_2_lj_virial_summable (s : ℝ) (hs : 4 < s) :
    Summable fun v : Hnz => ‖(v : E4)‖ * deriv (ljW s) ‖(v : E4)‖ :=
  eq_7_2_lj_virial_summable_proof s hs

/-- (7.3), contact energy: for each `δ ∈ (0, 1/10)` there is `c > 0` such that for all large `s`,
`W(2 + u) ≥ W(2) + W'(2) u + c u²` for `|u| ≤ δ`, where `W(r) = U_s(λ_s r)`. -/
theorem eq_7_3_lj_contact (δ : ℝ) (hδ : 0 < δ ∧ δ < 1 / 10) :
    ∃ c : ℝ, 0 < c ∧ ∃ s1 : ℝ, ∀ s : ℝ, s1 ≤ s → ∀ u : ℝ, |u| ≤ δ →
      ljW s 2 + deriv (ljW s) 2 * u + c * u ^ 2 ≤ ljW s (2 + u) :=
  eq_7_3_lj_contact_proof δ hδ

/-! ## Further deduction steps of Section 6 -/

/-- Theorem 1.4 (1), "Thus `C_{s,4} = |D₄|^{s/4} ζ_{D₄}(s) = 2^{s/4} ζ_{D₄}(s)`": if the weak form of
(1.10) holds for `V = r^{-s}`, `s > 4`, then `ℰ_s([0,1]⁴; N) / N^{1+s/4} → 2^{s/4} ζ_{D₄}(s)`.
Deduction step: the hypothesis `WeakPressure` follows from Theorem 1.2, which is not formalized here. -/
theorem theorem_1_4_1_limit_of_weakPressure (s : ℝ) (hs : 4 < s)
    (hP : WeakPressure fun r => r ^ (-s)) :
    Tendsto (fun N : ℕ => minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4)) atTop
      (nhds (2 ^ (s / 4) * zetaD4 s)) :=
  theorem_1_4_1_limit_of_weakPressure_proof s hs hP

/-- Theorem 1.3 (1), the Gaussian case (§6.1, last sentence): suppose that for every `a ≥ a₀ > 0` the
Gaussian `e^{-a r²}` is in `𝒱(η, u₀, K, δ₀)` and satisfies the weak form of (1.10). Then for
`V(r) = e^{-π r²}`, every `ρ ∈ (0, ρ₀]` with `ρ₀ = (π/a₀)²/8`, and `t = (8ρ)^{-1/4}`, the scaled lattice
`tH` (of density `ρ`) has lower limiting energy `E_*` of `e^{-π t² r²}`, and every locally finite `Λ`
of lower density at least `ρ` has lower limiting energy at least that of `tH`. Deduction step: the
hypothesis `WeakPressure` follows from Theorem 1.2, which is not formalized here. -/
theorem theorem_1_3_1_gaussian_of_weakPressure (η u0 K δ0 a0 : ℝ) (ha0 : 0 < a0)
    (hV : ∀ a : ℝ, a0 ≤ a → SteepClass η u0 K δ0 (fun r => Real.exp (-a * r ^ 2)) ∧
      WeakPressure fun r => Real.exp (-a * r ^ 2))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ ≤ (π / a0) ^ 2 / 8) (Λ : Set E4) (hΛ : LocallyFiniteSet Λ)
    (hdens : ENNReal.ofReal ρ ≤ lowerDensity Λ) :
    lowerEnergy (fun r => Real.exp (-π * r ^ 2))
          ((fun x : E4 => (8 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' H) =
        ENNReal.ofReal
          (Estar fun r => Real.exp (-(π * ((8 * ρ) ^ (-(1 / 4 : ℝ))) ^ 2) * r ^ 2)) ∧
      lowerEnergy (fun r => Real.exp (-π * r ^ 2))
          ((fun x : E4 => (8 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' H) ≤
        lowerEnergy (fun r => Real.exp (-π * r ^ 2)) Λ :=
  theorem_1_3_1_gaussian_of_weakPressure_proof η u0 K δ0 a0 ha0 hV ρ hρ Λ hΛ hdens

end D4Crystallization
