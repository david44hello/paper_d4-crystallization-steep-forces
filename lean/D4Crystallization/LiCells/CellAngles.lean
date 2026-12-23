-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellLabel
public import D4Crystallization.LiCells.PhysicalEdges
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# The physical full-cell score

We measure the vertex angle at a site and the edge angle at the midpoint of
the edge. Each angle is a fraction of the full four-dimensional unit ball
of directions. The weight on each unordered edge appears once.
Paper: the cell score `eq:score`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Metric
open scoped Classical

def tangent (S : Finset E) (p : E) : Set E :=
  {v | ∃ r : ℝ, 0 < r ∧ p + r • v ∈ full S}

def angle (S : Finset E) (p : E) : ℝ :=
  volume.real (tangent S p ∩ closedBall 0 1) / volume.real (closedBall (0:E) 1)

def mid (e : Finset E) : E := (1/2:ℝ) • ∑ v ∈ e, v

def fullScore (S : Finset E) : ℝ :=
  volume.real (full S) - 12 * (∑ p ∈ S, angle S p) +
    (1/3)*(∑ e ∈ Physical.edges S, Physical.edgeWeight e * angle S (mid e))

def FullSigns : Prop := ∀ S : Finset E,
    (S : Set E).Pairwise (fun p q => 2 ≤ dist p q) → legal S S → 0 ≤ fullScore S

lemma mid_pair {a b : E} (h : a ≠ b) : mid {a,b} = midpoint ℝ a b := by
  simp [mid, h, midpoint_eq_smul_add, invOf_eq_inv, one_div]

end D4.Cell
