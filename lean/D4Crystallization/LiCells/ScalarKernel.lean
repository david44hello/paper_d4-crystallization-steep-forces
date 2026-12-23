-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FlagScalar
public import D4Crystallization.LiCells.PolyReal

@[expose] public section

/-! The scalar function in the two angular integrations.
Paper: the angular average, `cells:ranges`. -/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real

def P (x : ℝ) := value Poly.P9 x
def G (s q : ℝ) := g s q
def W (s : ℝ) := weight (1+s) / √(1+s)

def J (s q : ℝ) :=
  ∫ z in (0:ℝ)..1, z^2 / (1+q*z^2+s*(1-z^2))^2

def K (s q : ℝ) :=
  1 - (72/π^2) * J s q + W s / (2*π*(√(q-s))^3)

def EdgeComparison : Prop :=
  ∀ s q : ℝ, 0 ≤ s → s < q → 1/3 ≤ q → q ≤ 1 →
    K 0 q + s*G s q ≤ K s q

def ContactComparison : Prop :=
  ∀ q q₀ : ℝ, 1/3 ≤ q → q ≤ 1 → 1/3 ≤ q₀ → q₀ ≤ 1 →
    K 0 q₀ + P q - P q₀ - (1/1250)*|q-q₀| ≤ K 0 q

end D4.Cell.Flag
