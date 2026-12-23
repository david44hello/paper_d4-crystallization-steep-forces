-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FlagScalar
public import D4Crystallization.LiCells.ConeCharts

@[expose] public section

/-! The two endpoint flags as one simplex, with exactly two charged sites.
Paper: the score of a flag simplex, `cells:flag` and `signs:flag`. -/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Deformation SphereGram

/-- Indices 0 to 3 denote p,q,t,u. The apex z has index none. -/
structure PairData (B : Cone.Frame) (a b c d : ℝ) : Prop where
  pq : squareData B (some 0) (some 1) = 4*a
  pt : squareData B (some 0) (some 2) = b
  pu : squareData B (some 0) (some 3) = c
  pz : squareData B (some 0) none = d
  qt : squareData B (some 1) (some 2) = b
  qu : squareData B (some 1) (some 3) = c
  qz : squareData B (some 1) none = d
  tu : squareData B (some 2) (some 3) = c-b
  tz : squareData B (some 2) none = d-b
  uz : squareData B (some 3) none = d-c

def AnglePair : Prop := ∀ (B : Cone.Frame) (a b c d : ℝ),
    PairData B a b c d → a < b → a ≤ 2 →
    volume.real (openSimplex B) -
      12 * (angleAt (openSimplex B) (B (some 0)) + angleAt (openSimplex B) (B (some 1))) +
      (1/3) * (Physical.weight (dist (B (some 0)) (B (some 1))) *
        angleAt (openSimplex B) (midpoint ℝ (B (some 0)) (B (some 1)))) =
    volume.real (openSimplex B) * score a b c d

end D4.Cell.Flag
