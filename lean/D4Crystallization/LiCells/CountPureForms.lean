-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountFullForms

@[expose] public section

/-! Pure 24-site angular forms. F incorporates the pivot diagonals
    and the free harmonic diagonals with the 22 and 23 completions. -/
noncomputable section
namespace D4
namespace Forms
open Finset FullSupport
variable {ι : Type*} [DecidableEq ι]

def diag (G : ι → ι → ℝ) := edge (fun i _ => G i i/23)

def correction (p : Grams ι) (I : Finset ι) :=
  leg (fun _ => 1) p.H I + edge p.G I + diag p.G I

def pureF (p : Grams ι) (T : Finset ι) :=
  22 * off p.H T + ∑ I ∈ T.powersetCard 2, correction p I

def pureGrams (p : Grams ι) (price face : Finset ι → ℝ) : Angular.Pure ι where
  K₂ := overlap (fun _ => 1) p.K
  K₃ := overlap (fun _ => 1) p.K
  K₄ := overlap (fun _ => 1) p.K
  F := pureF p
  price := price
  face := face

variable {P : Finset ι} {p : Grams ι}

omit [DecidableEq ι] in
lemma ones (P : Finset ι) (n : ℕ) (f : Finset ι → ℝ) :
    pay P (fun _ => 1) n f = ∑ I ∈ P.powersetCard n, f I := by
  simp [pay]

lemma diagSum (n : P.card = 24) (G : ι → ι → ℝ) :
    (∑ I ∈ P.powersetCard 2, diag G I) = ∑ i ∈ P, G i i / 2 := by
  rw [← ones P 2,diag,edgeSum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,n]
  norm_num
  ring

lemma pureFSum (n : P.card = 24) (p : Grams ι) :
    (∑ T ∈ P.powersetCard 3, pureF p T)/22 =
      pivot P (fun _ => 1) p.H + quad P (fun _ => 1) p.G / 2 := by
  have z := Incidence.unweighted P 2 (correction p)
  rw [n] at z
  norm_num at z
  simp only [pureF,sum_add_distrib,← mul_sum,z]
  simp only [correction,sum_add_distrib,pivotSplit,quadSplit,ones,
    diagSum n,one_pow,one_mul]
  ring

def simple (P : Finset ι) (p : Grams ι) :=
  quad (P.powersetCard 2) (fun _ => 1) p.K +
    pivot P (fun _ => 1) p.H + quad P (fun _ => 1) p.G / 2

lemma pureEq (n : P.card = 24) (p : Grams ι) (price face : Finset ι → ℝ) :
    Angular.pureSum P (pureGrams p price face) = simple P p := by
  have a := pairSum P (fun _ => 1) p.K
  simp only [prod_const_one,ones] at a
  simp only [Angular.pureSum,pureGrams,pureFSum n,simple,quad]
  rw [a]
  ring

lemma purePositive (n : P.card = 24) (h : Good P p) (price face : Finset ι → ℝ) :
    0 ≤ Angular.pureSum P (pureGrams p price face) := by
  rw [pureEq n]
  exact add_nonneg (add_nonneg (h.pair _) (pivotPositive (fun _ _ => zero_le_one) h.pivot))
    (div_nonneg (h.free _) (by norm_num))

structure UpperSigns (P : Finset ι) (t : ι → ι → ℝ) (d : Angular.Pure ι) : Prop where
  pure : Angular.Signs P d 0.0000000000008370 0.00000000004369
  pair : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
    2*(Short.kernel (t i j)+Short.kernel 1/23) + (Angular.lower/276 - 0.000000000002072) ≤
      d.price {i,j} + excess t i j

theorem toUpper {t : ι → ι → ℝ} {price face : Finset ι → ℝ} (n : P.card = 24)
    (h : Good P p) (v : UpperSigns P t (pureGrams p price face)) :
    Angular.Upper P t (pureGrams p price face) :=
  ⟨purePositive n h price face,v.pure,v.pair⟩

end Forms
end D4
