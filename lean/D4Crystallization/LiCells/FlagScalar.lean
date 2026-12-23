-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.StandardVolume

@[expose] public section

/-! Scalar interface for a chain of orthogonal increments.
All radii a,b,c,d are squared. The apex has squared distance d.
The edge cone uses one free direction, so the two endpoint flags
of the same chain each receive half of its contribution.
Paper: flags and the function phi, `signs:flags` (`signs:phi`).
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real

def q (b c d u v : ℝ) : ℝ := b - 1 + (c-b)*u^2 + (d-c)*u^2*v^2

def vertex (a b c d : ℝ) : ℝ :=
  12 / π^2 * ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
    u * ∫ z in (0:ℝ)..1, z^2 / (a + (q b c d u v + 1 - a)*z^2)^2

def edge (a b c d : ℝ) : ℝ :=
  6 / (π * √a) * ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
    u / (√(q b c d u v + 1 - a))^3

def weight (a : ℝ) : ℝ := (2 + √2 - (1 + √2)*√a)^3

def score (a b c d : ℝ) : ℝ :=
  1 - 12*vertex a b c d + weight a / 6 * edge a b c d

def contact : ℝ := score 1 (4/3) (3/2) 2

structure Fits (a b c d : ℝ) : Prop where
  alo : 1 ≤ a
  blo : 4/3 ≤ b
  clo : 3/2 ≤ c
  dlo : 8/5 ≤ d
  ab : a < b
  bc : b < c
  cd : c < d
  dhi : d ≤ 2
  gapA : a*b ≤ 4*b-4
  gapB : b*c ≤ 4*c-4
  gapC : c*d ≤ 4*d-4

def target (a b c d : ℝ) : ℝ :=
  -((2-d)*(5*d-8))/80 + (3*d-4)/120*((a-1)+(3*b/2-2)+(2*c-3))

def first (a b : ℝ) : ℝ :=
  (2*(2-b)+b*(a-1))*(a-1) - (2-b)*(3*b/2-2)

def second (a b c : ℝ) : ℝ :=
  (2*(2-c)+c*(3*b/2-2))*((a-1)+(3*b/2-2)) - 2*(2-c)*(2*c-3)

/-- The scalar assertion used in the geometric transfer. -/
def Comparison : Prop :=
  ∃ (L : ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ),
    (∀ b c d, 0 ≤ L b c d) ∧ (∀ c d, 0 ≤ U c d) ∧
    ∀ a b c d, Fits a b c d →
      contact + target a b c d + L b c d * first a b +
        U c d * second a b c ≤ score a b c d

end D4.Cell.Flag
