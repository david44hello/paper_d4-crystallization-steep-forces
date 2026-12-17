-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs

/-!
# Further definitions

Voronoi cells and local volumes (Section 3.3) and the rescaled Lennard–Jones potential (Section 7.1).
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory

/-- The closed Voronoi cell `Vor_Y(p) = {x : |x - p| ≤ |x - q| for every q ∈ Y}`. -/
def voronoiCell (Y : Set E4) (p : E4) : Set E4 := {x | ∀ q ∈ Y, ‖x - p‖ ≤ ‖x - q‖}

/-- The local volume `U_p(Y) = |Vor_Y(p) ∩ B_{√2}(p)|` of Section 3.1. -/
def localVolume (Y : Set E4) (p : E4) : ℝ :=
  (volume (voronoiCell Y p ∩ Metric.ball p (√2))).toReal

/-- (7.1) The rescaled Lennard–Jones potential `W(r) = U_s(λ_s r)`. -/
def ljW (s : ℝ) (r : ℝ) : ℝ := ljPot s (ljScale s * r)

end D4Crystallization
