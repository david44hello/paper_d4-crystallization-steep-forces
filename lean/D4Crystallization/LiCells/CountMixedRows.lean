-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountJoinForms

@[expose] public section

/-! Allocation of the mixed Gram terms. The expressions are deliberately
    written before using symmetry. In particular one off-diagonal is
    truncated only after adding both orders with the indicated weights. -/
noncomputable section
namespace D4
namespace Forms
open Finset FullSupport
variable {ι : Type*} [DecidableEq ι]

def fromPair (p : Mixed ι) (e : ι) (I : Finset ι) :=
  p.K I {e} + p.K {e} I
def pivotCross (p : Mixed ι) (e : ι) (i j : ι) :=
  p.H i j e + p.H i e j
def innerCharge (p : Mixed ι) (z : ℝ) (e i : ι) :=
  p.G i e + p.G e i + z * p.H i e e + p.Hq e i i
def omittedCharge (p : Mixed ι) (z : ℝ) (e : ι) :=
  z * spinFree p.toGrams e e / 276 + z * p.G e e / 552

def mixedA (p : Mixed ι) (a : ι → ℝ) (I : Finset ι) (e : ι) :=
  fromPair p e I + edge (pivotCross p e) I + edge (p.Hq e) I +
    (∑ i ∈ I, innerCharge p (a e) e i / 46) + omittedCharge p (a e) e

def mixedB (p : Mixed ι) (i : ι) (J : Finset ι) :=
  edge (p.H i) J + edge p.G J / 24 + edge (spinFree p.toGrams) J / 12

variable {P : Finset ι}

lemma siteCharge (n : P.card = 24) (T : ι → ℝ) :
    (∑ I ∈ P.powersetCard 2, ∑ i ∈ I, T i / 46) =
    ∑ i ∈ P, T i / 2 := by
  have x := Incidence.unweighted P 1 (fun I => ∑ i ∈ I, T i / 46)
  simp only [Incidence.sumOne,sum_singleton,n] at x
  norm_num at x
  rw [x,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma innerChargeSum (n : P.card = 24) (p : Mixed ι) (z : ℝ) (e : ι) :
    (∑ I ∈ P.powersetCard 2, ∑ i ∈ I, innerCharge p z e i / 46) =
    (∑ i ∈ P, (p.G i e + p.G e i))/2 +
    (∑ i ∈ P, z*p.H i e e/2) + (∑ i ∈ P, p.Hq e i i/2) := by
  rw [siteCharge n,div_eq_mul_inv,sum_mul,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold innerCharge; ring

def collectA (P : Finset ι) (p : Mixed ι) (a : ι → ℝ) (e : ι) :=
  spinCross P p.toGrams e + a e * spinFree p.toGrams e e +
    (∑ i ∈ P, (p.G i e + p.G e i))/2 + a e * p.G e e/2 +
    (∑ i ∈ P, ((∑ j ∈ P.erase i, pivotCross p e i j)/2 + a e*p.H i e e/2)) +
    quad P (fun _ => 1) (p.Hq e)/2

lemma sumA (n : P.card = 24) (p : Mixed ι) (a : ι → ℝ) (e : ι) :
    (∑ I ∈ P.powersetCard 2, mixedA p a I e) = collectA P p a e := by
  have t : (∑ I ∈ P.powersetCard 2, edge (pivotCross p e) I) =
      ∑ i ∈ P, (∑ j ∈ P.erase i, pivotCross p e i j)/2 := by
    rw [← ones P 2,edgeSum]
    simp only [one_mul,div_eq_mul_inv,sum_mul]
  have u : (∑ I ∈ P.powersetCard 2, fromPair p e I) = spinCross P p.toGrams e := rfl
  simp only [mixedA,sum_add_distrib,innerChargeSum n,sum_const,nsmul_eq_mul,Angular.card₂ n,t,u]
  unfold collectA omittedCharge
  rw [quadSplit,ones]
  simp only [sum_add_distrib,one_pow,one_mul]
  push_cast
  ring

lemma sumB (n : P.card = 24) (p : Mixed ι) (J : Finset ι) :
    (∑ i ∈ P, mixedB p i J) =
      (∑ i ∈ P, edge (p.H i) J) + edge p.G J + 2*edge (spinFree p.toGrams) J := by
  simp only [mixedB,sum_add_distrib,sum_const,nsmul_eq_mul,n]
  push_cast
  ring

lemma twoA (p : Mixed ι) (a : ι → ℝ) (e : ι) {i j : ι} (ne : i ≠ j) :
    mixedA p a {i,j} e = p.K {i,j} {e} + p.K {e} {i,j} +
      (p.H i j e + p.H i e j + (p.H j i e + p.H j e i))/2 +
      (p.Hq e i j + p.Hq e j i)/2 +
      (p.G i e + p.G e i + a e * p.H i e e + p.Hq e i i)/46 +
      (p.G j e + p.G e j + a e * p.H j e e + p.Hq e j j)/46 +
      a e * p.K {e} {e}/276 + a e * p.G e e/552 := by
  simp only [mixedA,fromPair,edgeEq _ ne,pivotCross,innerCharge,omittedCharge,spinFree,
    sum_insert (show i ∉ ({j} : Finset ι) by simp [ne]),sum_singleton]
  ring

lemma twoB (p : Mixed ι) (i : ι) {e f : ι} (ne : e ≠ f) :
    mixedB p i {e,f} = (p.H i e f+p.H i f e)/2 +
      (p.G e f+p.G f e)/48 + (p.K {e} {f}+p.K {f} {e})/24 := by
  simp only [mixedB,edgeEq _ ne,spinFree]
  ring

end Forms
end D4
