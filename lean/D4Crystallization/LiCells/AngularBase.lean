-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.Marks
public import D4Crystallization.LiCells.Neighbors

@[expose] public section
/-! The angular definitions of the count: charges, excesses, the energy,
    the pairwise cap and the marked-row hypothesis. The proofs about them
    are in `Angular`. -/
noncomputable section
namespace D4
open Finset
variable {ι : Type*} [DecidableEq ι]

def charge (t : ι → ι → ℝ) (b : ι → ℝ) (i j : ι) :=
  if i ≠ j ∧ 1/2 < t i j then rad (b i)-2 else 0

def excess (t : ι → ι → ℝ) (i j : ι) :=
  if i ≠ j ∧ 1/2 < t i j then t i j-1/2 else 0

def energy (P : Finset ι) (t : ι → ι → ℝ) :=
  (∑ i ∈ P, ∑ j ∈ P, excess t i j)/2

def between (P : Finset ι) (t : ι → ι → ℝ) (c : ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → t i j ≤ c

/-- The precise implication used from each joint marked certificate.
    The last cap uses the actual amplitude, including zero and one. -/
def Row (P Q : Finset ι) (t : ι → ι → ℝ) (c b₀ b₁ L v : ℝ) : Prop :=
  ∀ a : ι → ℝ, P.card = 24 → Q.card ≤ 54 →
    (∀ j ∈ Q, 0 ≤ a j ∧ a j ≤ 1) → norm2 Q a ≤ 1 →
    (∑ j ∈ Q, a j) ≤ 7.34847 →
    (∑ j ∈ Q, a j)^2 - norm2 Q a ≤ 7.34847^2-1 →
    between P t c → between Q t (3/4) →
    (∀ i ∈ P, ∀ j ∈ Q, t i j ≤ (1-a j)*b₀ + a j*b₁) →
    L+(1-norm2 Q a)*v < energy P t

end D4
