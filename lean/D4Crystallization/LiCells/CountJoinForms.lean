-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountPureForms

@[expose] public section

/-! How each Gram splits across the inner and omitted populations.
    No symmetry of the scalar kernels is used. Both orders are retained. -/
noncomputable section
namespace D4
namespace Forms
open Finset FullSupport
variable {ι : Type*}

def joinValue (P Q : Finset ι) (z : ι → ℝ) (G : ι → ι → ℝ) :=
  quad P (fun _ => 1) G +
    (∑ e ∈ Q, z e * ∑ i ∈ P, (G i e + G e i)) + quad Q z G

variable [DecidableEq ι]

lemma joinPositive {P Q : Finset ι} {G : ι → ι → ℝ} (z : ι → ℝ)
    (d : Disjoint P Q) (p : Zonal.PSD (P ∪ Q) G) :
    0 ≤ joinValue P Q z G := by
  let w := fun i => if i ∈ P then (1:ℝ) else z i
  have wp (i) (hi : i ∈ P) : w i = 1 := if_pos hi
  have wq (i) (hi : i ∈ Q) : w i = z i := if_neg (disjoint_left.mp d · hi)
  have x := p w
  simp only [sum_union d,sum_add_distrib] at x
  have a : (∑ i ∈ P, ∑ j ∈ P, w i*w j*G i j) = quad P (fun _ => 1) G :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [wp i hi,wp j hj]
  have b : (∑ i ∈ Q, ∑ j ∈ Q, w i*w j*G i j) = quad Q z G :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [wq i hi,wq j hj]
  have c : (∑ i ∈ P, ∑ j ∈ Q, w i*w j*G i j) +
      (∑ i ∈ Q, ∑ j ∈ P, w i*w j*G i j) = ∑ e ∈ Q, z e * ∑ i ∈ P, (G i e + G e i) := by
    rw [sum_comm,← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i hi => by rw [wp i hi,wq e he]; ring
  unfold joinValue
  linarith only [a,b,c,x]

omit [DecidableEq ι] in
lemma disjSizes (P Q : Finset ι) {a b : ℕ} (d : a ≠ b) :
    Disjoint (P.powersetCard a) (Q.powersetCard b) := by
  exact disjoint_left.mpr fun _ hI hJ =>
    d ((mem_powersetCard.mp hI).2.symm.trans (mem_powersetCard.mp hJ).2)

def spinFree (p : Grams ι) (e f : ι) := p.K {e} {f}

def spinCross (P : Finset ι) (p : Grams ι) (e : ι) :=
  ∑ I ∈ P.powersetCard 2, (p.K I {e} + p.K {e} I)

def spinValue (P Q : Finset ι) (a : ι → ℝ) (p : Grams ι) :=
  quad (P.powersetCard 2) (fun _ => 1) p.K +
    (∑ e ∈ Q, a e*spinCross P p e) + quad Q a (spinFree p)

lemma spinPositive {P Q : Finset ι} {p : Grams ι} (a : ι → ℝ)
    (h : Zonal.PSD (P.powersetCard 2 ∪ Q.powersetCard 1) p.K) :
    0 ≤ spinValue P Q a p := by
  have z := joinPositive (fun I => ∑ i ∈ I, a i) (disjSizes P Q (by decide)) h
  simpa only [joinValue,quad,Incidence.sumOne,sum_singleton,spinValue,spinFree,spinCross] using z

structure Mixed (ι : Type*) extends Grams ι where
  Hq : ι → ι → ι → ℝ

structure MixedGood (P Q : Finset ι) (p : Mixed ι) : Prop where
  spin : Zonal.PSD (P.powersetCard 2 ∪ Q.powersetCard 1) p.K
  free : Zonal.PSD (P ∪ Q) p.G
  inner : ∀ i ∈ P, Zonal.PSD (P.erase i ∪ Q) (p.H i)
  outer : ∀ e ∈ Q, Zonal.PSD P (p.Hq e)

def jointValue (P Q : Finset ι) (a : ι → ℝ) (p : Mixed ι) :=
  spinValue P Q a p.toGrams + joinValue P Q a p.G/2 +
    (∑ i ∈ P, joinValue (P.erase i) Q a (p.H i)/2) +
    (∑ e ∈ Q, a e * (quad P (fun _ => 1) (p.Hq e)/2))

lemma jointPositive {P Q : Finset ι} {p : Mixed ι} {a : ι → ℝ}
    (h : MixedGood P Q p) (d : Disjoint P Q) (nn : ∀ e ∈ Q, 0 ≤ a e) :
    0 ≤ jointValue P Q a p := by
  exact add_nonneg (add_nonneg (add_nonneg (spinPositive a h.spin)
    (div_nonneg (joinPositive a d h.free) (by norm_num)))
    (sum_nonneg fun i hi => div_nonneg
      (joinPositive a (disjoint_of_subset_left (erase_subset i P) d) (h.inner i hi)) (by norm_num)))
    (sum_nonneg fun e he => mul_nonneg (nn e he)
      (div_nonneg (h.outer e he _) (by norm_num)))

end Forms
end D4
