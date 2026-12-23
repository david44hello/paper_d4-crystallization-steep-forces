-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FiveSiteBound
public import D4Crystallization.LiCells.PyramidFlags

@[expose] public section

/-! The physical five-site sign from the scalar comparison, contact and
the two-site angle identity. Every deletion uses the original fan weights.
Paper: the proof for four and five sites, `signs:proof`.
-/
noncomputable section
namespace D4.Cell.Flag

theorem signs_five (cmp : Comparison) (ct : 0 ≤ contact) (angles : AnglePair) : signsOn 5 :=
  signs_from cmp ct (@pyramid_eq angles) (@face_volume)

end D4.Cell.Flag
