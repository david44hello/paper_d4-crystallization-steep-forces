-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.StandardVolume

@[expose] public section

/-! Coordinates for the cone integrals: points of the plane and of space, and
the standard triangle `T₂` and tetrahedron `T₃`.
Paper: the vertex and edge fractions of a flag simplex, `cells:flag`.
-/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Real Standard

abbrev Tri := ℝ × ℝ
abbrev Tet := ℝ × ℝ × ℝ
abbrev T₂ := triangle 1
abbrev T₃ := tetrahedron 1

end D4.Cell.Cone
