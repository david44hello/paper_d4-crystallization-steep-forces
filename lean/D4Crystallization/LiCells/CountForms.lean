-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountMixedTotals
public import D4Crystallization.LiCells.PriceII

@[expose] public section

/-! Reduction of the exact mass certificates to their separate PSD
    kernels and pointwise sign inequalities. These premises do not
    include any aggregate nonnegativity or tuple counting. -/
noncomputable section
namespace D4
namespace Forms
open Finset
variable {ι : Type*} [DecidableEq ι]

structure MarkPrices (ι : Type*) where
  price : Finset ι → ℝ
  face : Finset ι → ℝ
  V : Finset ι → ℝ
  L : ℝ
  η : ℝ
  ζ : ℝ
  e₂ : ℝ
  e₃ : ℝ
  e₄ : ℝ
  eA : ℝ
  eB : ℝ

def marked (p : Mixed ι) (m : MarkPrices ι) (a : ι → ℝ) : Marked.Data ι where
  toPure := pureGrams p.toGrams m.price m.face
  V := m.V
  A := mixedA p a
  B := mixedB p
  L := m.L
  η := m.η
  ζ := m.ζ
  e₂ := m.e₂
  e₃ := m.e₃
  e₄ := m.e₄
  eA := m.eA
  eB := m.eB

structure MarkSigns (P Q : Finset ι) (t : ι → ι → ℝ) (a : ι → ℝ)
    (d : Marked.Data ι) (v : ℝ → ℝ) : Prop where
  pure : Angular.Signs P d.toPure d.e₃ d.e₄
  mark : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → d.V {i,j} = v (t i j)
  costA : 0 ≤ d.η+d.eA
  costB : 0 ≤ d.ζ+d.eB
  pair : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
    d.V {i,j} + (Marked.M*d.η + (Marked.M^2-1)*d.ζ/23 + d.L/276 - d.e₂) ≤
      d.price {i,j} + excess t i j
  mixedA : ∀ I ∈ P.powersetCard 2, ∀ j ∈ Q, d.A I j ≤ d.η+d.eA + a j*d.V I
  mixedB : ∀ i ∈ P, ∀ J ∈ Q.powersetCard 2, d.B i J ≤ d.ζ+d.eB

variable {P Q : Finset ι} {t : ι → ι → ℝ}

theorem toMarked {a : ι → ℝ} {p : Mixed ι} {m : MarkPrices ι} {v : ℝ → ℝ}
    (n : P.card = 24) (d : Disjoint P Q) (nn : ∀ e ∈ Q, 0 ≤ a e) (h : MixedGood P Q p)
    (r : MarkSigns P Q t a (marked p m a) v) :
    Marked.Signs P Q t a (marked p m a) v :=
  ⟨r.pure,mixedPositive n d nn h m.price m.face,r.mark,r.costA,r.costB,
    r.pair,r.mixedA,r.mixedB⟩

def MarkCert (P Q : Finset ι) (t : ι → ι → ℝ) (c b₀ b₁ lower fee : ℝ) (v : ℝ → ℝ) :=
  ∀ a : ι → ℝ, (∀ j ∈ Q, 0 ≤ a j ∧ a j ≤ 1) →
    between P t c → between Q t (3/4) →
    (∀ i ∈ P, ∀ j ∈ Q, t i j ≤ (1-a j)*b₀ + a j*b₁) →
    ∃ p m, MixedGood P Q p ∧ MarkSigns P Q t a (marked p m a) v ∧
      lower ≤ Marked.net (marked p m a) ∧ m.e₄ ≤ fee

end Forms
end D4
