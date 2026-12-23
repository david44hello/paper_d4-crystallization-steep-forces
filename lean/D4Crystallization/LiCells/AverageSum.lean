-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AverageWeights
public import D4Crystallization.LiCells.FlagScalar
public import D4Crystallization.LiCells.FlagChain

@[expose] public section

/-! Average over the opposite triangles and their opposite edges.
Both endpoint flags of one edge have the same score.
Paper: averages over faces, `signs:averages`.
-/

noncomputable section
namespace D4.Cell.Flag
open scoped Classical

def nested {S : Finset E} (C : Flag.Chain S) (d : ℝ) : ℝ :=
  ∑ i ∈ S, bary S (C.c S) i *
    ∑ j ∈ S.erase i, bary (S.erase i) (C.c (S.erase i)) j *
      score (C.r ((S.erase i).erase j) ^ 2) (C.r (S.erase i) ^ 2) (C.r S ^ 2) d

end D4.Cell.Flag
