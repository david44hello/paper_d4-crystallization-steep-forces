-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountMixedRows

@[expose] public section

/-! Summing the mixed rows restores the complete three Gram sums,
    including all augmented singleton diagonals. -/
noncomputable section
namespace D4
namespace Forms
open Finset FullSupport
variable {ι : Type*} [DecidableEq ι]

def crossPart (P : Finset ι) (a : ι → ℝ) (G : ι → ι → ℝ) (e : ι) :=
  (∑ i ∈ P, (G i e + G e i))/2 + a e*G e e/2

lemma restore (P Q : Finset ι) (a : ι → ℝ) (G : ι → ι → ℝ) :
    joinValue P Q a G/2 =
      quad P (fun _ => 1) G/2 + (∑ e ∈ Q, a e * crossPart P a G e) +
      pay Q a 2 (edge G) := by
  have z : (∑ e ∈ Q, a e * crossPart P a G e) =
      (∑ e ∈ Q, a e * ∑ i ∈ P, (G i e + G e i))/2 +
      (∑ e ∈ Q, (a e)^2*G e e/2) := by
    rw [div_eq_mul_inv,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by unfold crossPart; ring
  unfold joinValue
  linarith only [z,quadSplit Q a G]

lemma restoreSpin (P Q : Finset ι) (a : ι → ℝ) (p : Grams ι) :
    spinValue P Q a p =
      quad (P.powersetCard 2) (fun _ => 1) p.K +
      (∑ e ∈ Q, a e * (spinCross P p e + a e * spinFree p e e)) +
      2*pay Q a 2 (edge (spinFree p)) := by
  have z : (∑ e ∈ Q, a e * (spinCross P p e + a e * spinFree p e e)) =
      (∑ e ∈ Q, a e * spinCross P p e) +
      2*(∑ e ∈ Q, (a e)^2 * spinFree p e e/2) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  unfold spinValue
  linarith only [z,quadSplit Q a (spinFree p)]

lemma restorePivot (P Q : Finset ι) (a : ι → ℝ) (p : Grams ι) :
    (∑ i ∈ P, joinValue (P.erase i) Q a (p.H i)/2) =
      pivot P (fun _ => 1) p.H +
      (∑ e ∈ Q, a e * ∑ i ∈ P, crossPart (P.erase i) a (p.H i) e) +
      pay Q a 2 (fun J => ∑ i ∈ P, edge (p.H i) J) := by
  simp only [restore,pivot,one_mul,sum_add_distrib,pay,mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · exact sum_comm
  · exact sum_comm

def chargeA (P Q : Finset ι) (a : ι → ℝ) (p : Mixed ι) :=
  ∑ I ∈ P.powersetCard 2, ∑ e ∈ Q, a e * mixedA p a I e

def chargeB (P Q : Finset ι) (a : ι → ℝ) (p : Mixed ι) :=
  ∑ i ∈ P, ∑ J ∈ Q.powersetCard 2, (∏ e ∈ J, a e) * mixedB p i J

variable {P : Finset ι}

lemma chargeAEq (n : P.card = 24) (Q : Finset ι) (a : ι → ℝ) (p : Mixed ι) :
    chargeA P Q a p =
      (∑ e ∈ Q, a e * (spinCross P p.toGrams e + a e * spinFree p.toGrams e e)) +
      (∑ e ∈ Q, a e * crossPart P a p.G e) +
      (∑ e ∈ Q, a e * ∑ i ∈ P, crossPart (P.erase i) a (p.H i) e) +
      (∑ e ∈ Q, a e * (quad P (fun _ => 1) (p.Hq e)/2)) := by
  rw [chargeA,sum_comm,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum,sumA n]
  unfold collectA pivotCross crossPart
  ring

lemma chargeBEq (n : P.card = 24) (Q : Finset ι) (a : ι → ℝ) (p : Mixed ι) :
    chargeB P Q a p =
      pay Q a 2 (fun J => ∑ i ∈ P, edge (p.H i) J) +
      pay Q a 2 (edge p.G) + 2*pay Q a 2 (edge (spinFree p.toGrams)) := by
  unfold chargeB pay
  rw [sum_comm,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum,sumB n]
  ring

lemma jointEq (n : P.card = 24) (Q : Finset ι) (a : ι → ℝ) (p : Mixed ι) :
    jointValue P Q a p = simple P p.toGrams + chargeA P Q a p + chargeB P Q a p := by
  rw [jointValue,restoreSpin,restore,restorePivot P Q a p.toGrams,chargeAEq n,chargeBEq n,simple]
  ring

lemma mixedPositive {Q : Finset ι} {a : ι → ℝ} {p : Mixed ι} (n : P.card = 24)
    (d : Disjoint P Q) (nn : ∀ e ∈ Q, 0 ≤ a e) (h : MixedGood P Q p)
    (price face : Finset ι → ℝ) :
    0 ≤ Angular.pureSum P (pureGrams p.toGrams price face) + chargeA P Q a p + chargeB P Q a p := by
  rw [pureEq n,← jointEq n]
  exact jointPositive h d nn

end Forms
end D4
