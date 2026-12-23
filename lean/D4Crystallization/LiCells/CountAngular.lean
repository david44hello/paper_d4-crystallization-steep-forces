-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountIncidences
public import D4Crystallization.LiCells.CountBase
public import D4Crystallization.LiCells.CountGram
public import D4Crystallization.LiCells.CountInterval
public import D4Crystallization.LiCells.CountExpansion

@[expose] public section

/-! Common pure-tuple accounting in the angular and marked inequalities.
    The K's give the pair-by-pair sum split by union size. F is the
    diagonal-corrected pivot and global harmonic contribution. -/
noncomputable section
namespace D4
namespace Angular
open Finset
variable {ι : Type*}

structure Pure (ι : Type*) where
  K₂ : Finset ι → ℝ
  K₃ : Finset ι → ℝ
  K₄ : Finset ι → ℝ
  F : Finset ι → ℝ
  price : Finset ι → ℝ
  face : Finset ι → ℝ

def pureSum (P : Finset ι) (d : Pure ι) :=
  (∑ I ∈ P.powersetCard 2, d.K₂ I) + (∑ T ∈ P.powersetCard 3, d.K₃ T) +
  (∑ U ∈ P.powersetCard 4, d.K₄ U) + (∑ T ∈ P.powersetCard 3, d.F T)/22

structure Signs (P : Finset ι) (d : Pure ι) (e₃ e₄ : ℝ) : Prop where
  triple : ∀ T ∈ P.powersetCard 3,
    22*d.K₃ T + (∑ I ∈ T.powersetCard 2, (d.K₂ I + d.price I)) +
    462*d.face T + d.F T ≤ e₃
  quartet : ∀ U ∈ P.powersetCard 4, d.K₄ U - (∑ T ∈ U.powersetCard 3, d.face T) ≤ e₄

variable {P : Finset ι} {d : Pure ι} {e₃ e₄ : ℝ} {t : ι → ι → ℝ}

lemma card₂ (n : P.card = 24) : (P.powersetCard 2).card = 276 := by
  rw [card_powersetCard,n]; decide +kernel

lemma card₃ (n : P.card = 24) : (P.powersetCard 3).card = 2024 := by
  rw [card_powersetCard,n]; decide +kernel

lemma card₄ (n : P.card = 24) : (P.powersetCard 4).card = 10626 := by
  rw [card_powersetCard,n]; decide +kernel

variable [DecidableEq ι]

lemma pureCost (n : P.card = 24) (h : Signs P d e₃ e₄) :
    pureSum P d + (∑ I ∈ P.powersetCard 2, d.price I) ≤ 92*e₃ + 10626*e₄ := by
  have a := sum_le_sum h.triple
  have b := sum_le_sum h.quartet
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,nsmul_eq_mul,
    Incidence.unweighted P 2, Incidence.unweighted P 3, card₃ n,card₄ n,n] at a b
  norm_num at a b
  unfold pureSum
  linarith only [a,b]

lemma offExcess (P : Finset ι) (t : ι → ι → ℝ) :
    (∑ i ∈ P, ∑ j ∈ P.erase i, excess t i j) = 2 * energy P t := by
  rw [energy,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine sum_congr rfl fun i hi => ?_
  have z := sum_erase_add P (excess t i) hi
  simpa [excess] using z

lemma offHarm (n : P.card = 24) (diag : ∀ i ∈ P, t i i = 1) (f : ℝ → ℝ) :
    (∑ i ∈ P, ∑ j ∈ P.erase i, (f (t i j) + f 1/23)) = harm P t f := by
  refine sum_congr rfl fun i hi => ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hi,n]
  have z := sum_erase_add P (fun j => f (t i j)) hi
  rw [diag i hi] at z
  norm_num
  linarith only [z]

lemma pairCost (n : P.card = 24) (price : Finset ι → ℝ) (charge : ι → ι → ℝ) (v : ℝ)
    (h : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → charge i j + v ≤ price {i,j} + excess t i j) :
    (∑ i ∈ P, ∑ j ∈ P.erase i, charge i j)/2 + 276*v ≤
      (∑ I ∈ P.powersetCard 2, price I) + energy P t := by
  have a := sum_le_sum (s:=P) (fun i hi =>
    sum_le_sum (s:=P.erase i) fun j hj => h i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  have z : (∑ i ∈ P, ∑ _j ∈ P.erase i, v) = 552*v := by
    calc
      _ = ∑ _i ∈ P, 23*v := sum_congr rfl fun i hi => by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,n]
        norm_num
      _ = _ := by rw [sum_const,nsmul_eq_mul,n]; norm_num; ring
  simp only [sum_add_distrib,Incidence.sumPairs,offExcess,z] at a
  linarith only [a]

def lower := (-732165177347338023:ℝ)/1801439850948198400000

structure Upper (P : Finset ι) (t : ι → ι → ℝ) (d : Pure ι) : Prop where
  positive : 0 ≤ pureSum P d
  signs : Signs P d 0.0000000000008370 0.00000000004369
  pair : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
    2*(Short.kernel (t i j)+Short.kernel 1/23) + (lower/276 - 0.000000000002072) ≤
      d.price {i,j} + excess t i j

theorem upper (n : P.card = 24) (diag : ∀ i ∈ P, t i i = 1) (h : Upper P t d) :
    harm P t Short.kernel ≤ energy P t + 0.000407 := by
  have p := pairCost n _ _ _ h.pair
  simp only [← mul_sum,offHarm n diag] at p
  unfold lower at p
  linarith only [pureCost n h.signs,h.positive,p]


end Angular
end D4
