-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Paper.Assembly

/-!
# Statements of the main theorems

`LiLocalCount` is Proposition 2.1 of Li's paper on the sphere packing problem in dimension 4.
`BorodachovHardinSaff` is used by Theorem 1.4 (2) only.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical

/-- **Theorems 1.2 and 1.3 and Corollary 1.6 (repulsive case)**, with one common choice of the constants.
Given `LiLocalCount`: there are absolute constants such that the coercive pressure inequality (1.10) holds for the class
`𝒱(η, (4K)⁻¹, K, δ₀)`, the class contains all Gaussians `e^{-a r²}` with `a ≥ a₀` and all Riesz potentials `r^{-s}` with
`s ≥ s₀`, and for every `V` of the class:
(1) every rigid motion of `H` has density `1/8` and energy `E_*`, the least lower (upper) energy among all locally finite sets of lower (upper)
density at least `1/8`;
(2) every periodic set of density `1/8` and energy `E_*` is a rigid motion of `H`;
(3) every translation-invariant simple point process of intensity `1/8` has Palm energy at least `E_*`, and with
equality it is almost surely a rigid motion of `H`;
and `H` is strictly stable under finite rearrangements with chemical potential `E_* + 8 P`. -/
theorem theorems_1_2_and_1_3 (hLi : LiLocalCount) :
    ∃ (L K τ : ℝ) (J : ℕ) (η δ0 c : ℝ), 0 < L ∧ 2 ≤ K ∧ 0 < τ ∧ 2 ≤ J ∧ (0 < η ∧ η < 1 / 10) ∧
      (0 < δ0 ∧ δ0 < 1 / 10) ∧ 0 < c ∧
      CoercivePressure L K τ J η δ0 c ∧
      (∃ a0 s0 : ℝ, (∀ a : ℝ, a0 ≤ a → SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ 2)) ∧
        ∀ s : ℝ, s0 ≤ s → SteepClass η (1 / (4 * K)) K δ0 fun r => r ^ (-s)) ∧
      ∀ V : ℝ → ℝ, SteepClass η (1 / (4 * K)) K δ0 V →
        IsGroundState V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
          IsPeriodicallyUnique V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
            IsStationaryRigid V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
              StrictlyStable V H (Estar V + 8 * Ppress V) :=
  theorems_1_2_and_1_3_proof hLi

/-- **Theorem 1.3 for the Gaussian core model at low density.** Given `LiLocalCount`: there is `ρ₀ > 0` such that for `V(r) = e^{-π r²}` and every
density `ρ ∈ (0, ρ₀]` the scaled root lattice `(2ρ)^{-1/4} D₄`, of density `ρ`, has the least lower (upper) energy among all
locally finite sets of lower (upper) density at least `ρ`. Up to rigid motions it is the only periodic set of density `ρ` with this energy, and
a stationary point process of intensity `ρ` with this energy is almost surely a rigid motion of it. -/
theorem theorem_1_3_gaussian (hLi : LiLocalCount) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∃ E : ℝ≥0∞, E < ⊤ ∧
      IsGroundState (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) ∧
        IsPeriodicallyUnique (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) ∧
        IsStationaryRigid (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) :=
  theorem_1_3_gaussian_proof hLi

/-- **Theorem 1.4 (1).** Given `LiLocalCount`: there is `s₀` such that for all `s ≥ s₀` the limit of `ℰ_s([0,1]⁴; N) / N^{1+s/4}` is
`2^{s/4} ζ_{D₄}(s)`, and there is `C_s` with
`-C_s N^{-1/4} ≤ ℰ_s([0,1]⁴; N) / N^{1+s/4} - 2^{s/4} ζ_{D₄}(s) ≤ -c_s N^{-1/4}` for all `N ≥ 2`, where
`c_s = 2^{-(s+3)/4}`. -/
theorem theorem_1_4_cube (hLi : LiLocalCount) :
    ∃ s0 : ℝ, 4 < s0 ∧ ∀ s : ℝ, s0 ≤ s →
      Tendsto (fun N : ℕ => minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4)) atTop (nhds (2 ^ (s / 4) * zetaD4 s)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      -C * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ∧
        minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ≤
          -(2 : ℝ) ^ (-(s + 3) / 4) * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
  theorem_1_4_cube_proof hLi

/-- **Theorem 1.4 (2).** Given `LiLocalCount` and `BorodachovHardinSaff`: there is `s₀` such that for all `s ≥ s₀`, every compact 4-rectifiable
set `A ⊂ ℝ^n`, `n ≥ 4`, and every CPD-weight `w`:
`ℰ_s^w(A; N) / N^{1+s/4} → 2^{s/4} ζ_{D₄}(s) / (∫_A w(x,x)^{-4/s} dℋ⁴)^{s/4}`. For `w = 1` the integral is `ℋ⁴(A)`. -/
theorem theorem_1_4_rectifiable (hLi : LiLocalCount) (hBHS : BorodachovHardinSaff) :
    ∃ s0 : ℝ, 4 < s0 ∧ ∀ s : ℝ, s0 ≤ s → ∀ n : ℕ, 4 ≤ n → ∀ A : Set (En n), IsCompactRectifiable A →
      Tendsto (fun N : ℕ => minWeightedRiesz s (fun _ _ => 1) A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
          (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) /
            Measure.euclideanHausdorffMeasure 4 A ^ (s / 4))) ∧
        ∀ w : En n → En n → ℝ≥0∞, IsCPDWeight A w →
          Tendsto (fun N : ℕ => minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
            (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) / weightedHausdorff s w A ^ (s / 4))) :=
  theorem_1_4_rectifiable_proof hLi hBHS

/-- **Theorem 1.5 (1), an energy law.** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁` there are `0 < c_s ≤ C_s` with
`N e_s + c_s N^{3/4} ≤ inf_{|X| = N} ∑_{x ≠ y} U_s(|x - y|) ≤ N e_s + C_s N^{3/4}` for all `N ≥ 2`. The first clause
says that the infimum is over a set of numbers that is bounded below. -/
theorem theorem_1_5_surface (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      (∀ X : Finset E4, X.card = N → ljMin s N ≤ pairEnergy (ljPot s) X) ∧
        N * ljEnergy s + c * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ljMin s N ∧
          ljMin s N ≤ N * ljEnergy s + C * (N : ℝ) ^ (3 / 4 : ℝ) :=
  theorem_1_5_surface_proof hLi

/-- **Theorem 1.5 (2).** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁`, among all nonempty periodic sets the least ordered `U_s`-energy per
particle is `e_s`, and it is attained exactly by the rigid motions of `λ_s H`. -/
theorem theorem_1_5_periodic (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s →
      IsPeriodicSet ((fun x : E4 => ljScale s • x) '' H) ∧
        ∀ (Λ : Set E4) (b : Module.Basis (Fin 4) ℝ E4) (F : Finset E4), IsPeriodicWith Λ b F →
          (∀ a ∈ F, Summable fun y : {y : E4 // y ∈ Λ ∧ y ≠ a} => |ljPot s ‖(y : E4) - a‖|) ∧
          ljEnergy s ≤ periodEnergy (ljPot s) Λ F ∧
            (periodEnergy (ljPot s) Λ F = ljEnergy s ↔
              ∃ f : E4 ≃ᵢ E4, Λ = f '' ((fun x : E4 => ljScale s • x) '' H)) :=
  theorem_1_5_periodic_proof hLi

/-- **Corollary 1.6, Lennard–Jones case.** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁` the lattice `λ_s H` is strictly stable
under finite rearrangements for `U_s`, with chemical potential `e_s`. -/
theorem corollary_1_6_lennard_jones (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s →
      StrictlyStable (ljPot s) ((fun x : E4 => ljScale s • x) '' H) (ljEnergy s) :=
  corollary_1_6_lennard_jones_proof hLi

end D4Crystallization
