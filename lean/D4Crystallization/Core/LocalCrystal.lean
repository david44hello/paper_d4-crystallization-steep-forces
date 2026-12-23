-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs

/-!
# Configurations that are locally close to the lattice H
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- The contact neighbors of `p` in `Z`: the other points at distance less than `12/5`. -/
def nbrs (Z : Set E4) (p : E4) : Set E4 := {q | q ∈ Z ∧ q ≠ p ∧ ‖q - p‖ < 12 / 5}

/-- All points of `Z` within distance `ρ` of `p` belong to `G`, and their contact lengths are within `h` of `2`. -/
def CalmBall (Z G : Set E4) (p : E4) (ρ h : ℝ) : Prop :=
  ∀ x ∈ Z, ‖x - p‖ ≤ ρ → x ∈ G ∧ ∀ q ∈ nbrs Z x, |‖q - x‖ - 2| ≤ h

/-- `O` is a frame of `Z` at `p` with error `ε`: every `p + O r`, `r ∈ R`, has a point of `Z` within `ε`. -/
def IsFrame (Z : Set E4) (p : E4) (O : E4 ≃ₗᵢ[ℝ] E4) (ε : ℝ) : Prop := ∀ r ∈ R, ∃ q ∈ Z, ‖q - p - O r‖ ≤ ε

/-- The local structure on which all estimates rest: `Z` is separated, every site of `G` has 24 contact neighbors, and
where the contact lengths are within `h ≤ h₀` of `2` there is a frame with error `C₀ h`. -/
structure LocalCrystal (h₀ C₀ : ℝ) (Z G : Set E4) : Prop where
  subset : G ⊆ Z
  sep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 9 / 5 ≤ ‖q - p‖
  card : ∀ p ∈ G, (nbrs Z p).ncard = 24
  frame : ∀ p ∈ G, ∀ h : ℝ, 0 ≤ h → h ≤ h₀ → CalmBall Z G p 3 h → ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsFrame Z p O (C₀ * h)

theorem LocalCrystal.mono {h₀ C₀ : ℝ} {Z G G' : Set E4} (hG : LocalCrystal h₀ C₀ Z G) (h : G' ⊆ G) :
    LocalCrystal h₀ C₀ Z G' where
  subset := h.trans hG.subset
  sep := hG.sep
  card := fun p hp => hG.card p (h hp)
  frame := fun p hp a ha ha' hc => hG.frame p (h hp) a ha ha' fun x hx hd => ⟨h (hc x hx hd).1, (hc x hx hd).2⟩

/-- The contact neighbors in a finite set. -/
def fnbrs (Z : Finset E4) (p : E4) : Finset E4 := Z.filter fun q => q ≠ p ∧ ‖q - p‖ < 12 / 5

/-- The sum of the contact strains `|q - p| - 2` over the directed contacts that start in `G`. -/
def strainSum (Z G : Finset E4) : ℝ := ∑ p ∈ G, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2)

/-- The sum of the squared contact strains over the directed contacts that start in `G`. -/
def strainSq (Z G : Finset E4) : ℝ := ∑ p ∈ G, ∑ q ∈ fnbrs Z p, (‖q - p‖ - 2) ^ 2

/-- The error quantity `F = |Z ∖ G| + Q`. -/
def errorF (Z G : Finset E4) : ℝ := (Z \ G).card + strainSq Z G

end D4Crystallization
