-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarAssembly
public import D4Crystallization.LiCells.ContactComparison
public import D4Crystallization.LiCells.StretchComparison

@[expose] public section

/-! The comparison for all admissible squared radii, including d = 2.
All sign and integration premises are discharged.
Paper: the comparison inequality, `signs:comparison`, proved in `cells:comparison`.
-/
namespace D4.Cell.Flag

theorem comparison : Comparison := comparison_of edge_comparison contact_comparison

end D4.Cell.Flag
