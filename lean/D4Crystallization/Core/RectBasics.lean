-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Tactic

/-!
# Rectifiable sets: the notions for the proof of Theorem 1.4 (2)

For large `s` the limit for compact rectifiable sets and weights follows from the pressure inequality alone. These are the
notions that the pieces of that proof share: the weighted energy of a finite set, charts of small distortion, and the
decomposition of a rectifiable set into charts on which the weight is nearly constant.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Classical

/-- The weighted Riesz energy `∑_{x ≠ y ∈ ω} w(x, y) |x - y|^{-s}` of a finite set. -/
def weightedEnergy {n : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (ω : Finset (En n)) : ℝ≥0∞ :=
  ∑ x ∈ ω, ∑ y ∈ ω.erase x, w x y * ENNReal.ofReal (‖x - y‖ ^ (-s))

/-- The map `g` into `ℝ⁴` changes the distances of points of `C` by at most the factor `1 + ε`. -/
def IsChart {n : ℕ} (ε : ℝ) (C : Set (En n)) (g : En n → E4) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ (1 + ε) * ‖g x - g y‖ ∧ ‖g x - g y‖ ≤ (1 + ε) * ‖x - y‖

/-- Finitely many disjoint compact pieces `C i` of `A` with charts `g i`, on which `w(x, y)^{-4/s}` differs from the number
`b i` by at most `ε`. The lower bound for `w` holds for all points of `A` nearer than `ρ` to the piece. -/
structure ChartPieces {n : ℕ} (s ε : ℝ) (A : Set (En n)) (w : En n → En n → ℝ≥0∞) {m : ℕ} (C : Fin m → Set (En n))
    (g : Fin m → En n → E4) (b : Fin m → ℝ) (ρ : ℝ) : Prop where
  compact : ∀ i, IsCompact (C i)
  subset : ∀ i, C i ⊆ A
  disjoint : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  chart : ∀ i, IsChart ε (C i) (g i)
  b_nonneg : ∀ i, 0 ≤ b i
  rho_pos : 0 < ρ
  lower : ∀ i, ∀ x ∈ A, ∀ y ∈ A, (∃ c ∈ C i, ‖x - c‖ < ρ) → (∃ c ∈ C i, ‖y - c‖ < ρ) →
    ENNReal.ofReal ((b i + ε) ^ (-s / 4)) ≤ w x y
  upper : ∀ i, ε < b i → ∀ x ∈ C i, ∀ y ∈ C i, w x y ≤ ENNReal.ofReal ((b i - ε) ^ (-s / 4))

theorem minWeightedRiesz_eq {n : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (A : Set (En n)) (N : ℕ) :
    minWeightedRiesz s w A N = ⨅ (ω : Finset (En n)) (_ : (ω : Set (En n)) ⊆ A ∧ ω.card = N), weightedEnergy s w ω := rfl

theorem minWeightedRiesz_le {n : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (A : Set (En n)) (ω : Finset (En n))
    (h : (ω : Set (En n)) ⊆ A) : minWeightedRiesz s w A ω.card ≤ weightedEnergy s w ω :=
  iInf₂_le_of_le ω ⟨h, rfl⟩ le_rfl

theorem weightedEnergy_mono {n : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) {ω ω' : Finset (En n)} (h : ω ⊆ ω') :
    weightedEnergy s w ω ≤ weightedEnergy s w ω' := by
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase x h)).trans ?_
  exact Finset.sum_le_sum_of_subset h

end D4Crystallization
