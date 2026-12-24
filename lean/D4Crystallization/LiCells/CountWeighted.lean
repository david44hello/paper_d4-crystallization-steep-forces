-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountIncidences

@[expose] public section

/-! The weighted summation at exact mass 24 in step2/Direct.md. Each
    tuple occurs once. Sign hypotheses include the price slacks after
    taking the expectation over endpoint bits. -/
noncomputable section
namespace D4
namespace FullSupport
open Finset
variable {ι : Type*}

def pay (S : Finset ι) (w : ι → ℝ) (n : ℕ) (f : Finset ι → ℝ) :=
  ∑ I ∈ S.powersetCard n, (∏ i ∈ I, w i) * f I

def free (w : ι → ℝ) (I : Finset ι) := 24 - ∑ i ∈ I, w i

lemma add (S : Finset ι) (w : ι → ℝ) (n : ℕ) (f g : Finset ι → ℝ) :
    pay S w n (fun I => f I + g I) = pay S w n f + pay S w n g := by
  simp only [pay,mul_add,sum_add_distrib]

lemma quotient (S : Finset ι) (w : ι → ℝ) (n : ℕ) (f : Finset ι → ℝ) (c : ℝ) :
    pay S w n (fun I => f I/c) = pay S w n f/c := by
  simp only [pay,div_eq_mul_inv,← mul_assoc, ← Finset.sum_mul]

lemma const (S : Finset ι) (w : ι → ℝ) (n : ℕ) (c : ℝ) :
    pay S w n (fun _ => c) = (∑ I ∈ S.powersetCard n, ∏ i ∈ I, w i) * c := by
  simp only [pay,sum_mul]

lemma mono {S : Finset ι} {w : ι → ℝ} {n : ℕ} (wp : ∀ i ∈ S, 0 ≤ w i)
    {f g : Finset ι → ℝ} (h : ∀ I ∈ S.powersetCard n, f I ≤ g I) :
    pay S w n f ≤ pay S w n g := by
  apply sum_le_sum
  intro I hI
  exact mul_le_mul_of_nonneg_left (h I hI)
    (prod_nonneg fun i hi => wp i ((mem_powersetCard.mp hI).1 hi))

lemma transfer [DecidableEq ι] {S : Finset ι} {w : ι → ℝ}
    (a : (∑ i ∈ S, w i) = 24) (n : ℕ) (f : Finset ι → ℝ) :
    pay S w (n+1) (fun T => ∑ I ∈ T.powersetCard n, f I) =
      pay S w n (fun I => free w I * f I) := by
  unfold pay free
  rw [Incidence.weighted,a]

lemma firstTransfer [DecidableEq ι] {S : Finset ι} {w : ι → ℝ}
    (a : (∑ i ∈ S, w i) = 24) (A : ι → ℝ) :
    pay S w 2 (fun T => ∑ i ∈ T, A i) =
      ∑ i ∈ S, w i * ((24-w i) * A i) := by
  have f := transfer a 1 (fun I => ∑ i ∈ I, A i)
  have k (T : Finset ι) : (∑ I ∈ T.powersetCard 1, ∑ i ∈ I, A i) = ∑ i ∈ T, A i := by
    rw [Incidence.sumOne]
    simp
  simp_rw [k] at f
  rw [f,pay,Incidence.sumOne]
  simp [free]

/-- All three positive forms are grouped by the size of their union.
    g₁ is the undivided diagonal weight wᵢ²G(i,i)/2. Higher g's are
    divided by the product of distinct-site weights. -/
structure Data (ι : Type*) where
  g₁ : ι → ℝ
  g₂ : Finset ι → ℝ
  g₃ : Finset ι → ℝ
  g₄ : Finset ι → ℝ
  A : ι → ℝ
  price : Finset ι → ℝ
  face : Finset ι → ℝ
  γ : ℝ

structure Signs (S : Finset ι) (w : ι → ℝ) (d : Data ι) : Prop where
  count : 0 ≤ d.γ
  positive : 0 ≤ (∑ i ∈ S, d.g₁ i) + pay S w 2 d.g₂ + pay S w 3 d.g₃ + pay S w 4 d.g₄
  single : ∀ i ∈ S,
    d.g₁ i + w i*(1-w i) + d.γ*(78*w i/24 - 1) ≤
      w i*((24-w i)*d.A i) + w i*(0.252156263/24) + 0.00000000000000223
  pair : ∀ I ∈ S.powersetCard 2,
    d.g₂ I + (∑ i ∈ I, d.A i) ≤ (free w I * d.price I)/22 + 0.0000000002646
  triple : ∀ T ∈ S.powersetCard 3,
    d.g₃ T + free w T*d.face T + (∑ I ∈ T.powersetCard 2, d.price I)/22 ≤
      0.00000690061/22
  quartet : ∀ U ∈ S.powersetCard 4,
    d.g₄ U ≤ (∑ T ∈ U.powersetCard 3, d.face T) + 0.000000129904

variable {S : Finset ι} {w : ι → ℝ} {d : Data ι}

lemma singletonCost (h : Signs S w d) (cnt : S.card ≤ 78)
    (mass : (∑ i ∈ S, w i) = 24) :
    (∑ i ∈ S, d.g₁ i) + (∑ i ∈ S, w i*(1-w i)) ≤
      (∑ i ∈ S, w i*((24-w i)*d.A i)) + 0.252156263 + 78*0.00000000000000223 := by
  have t := sum_le_sum h.single
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    div_eq_mul_inv, sum_const,nsmul_eq_mul,mass] at t
  have u : (S.card:ℝ) ≤ 78 := by exact_mod_cast cnt
  have v := mul_nonneg h.count (sub_nonneg.mpr u)
  linarith only [t,u,v]

theorem budget [DecidableEq ι] (h : Signs S w d) (cnt : S.card ≤ 78)
    (wp : ∀ i ∈ S, 0 ≤ w i) (mass : (∑ i ∈ S, w i) = 24) :
    (∑ i ∈ S, w i*(1-w i)) < 0.255 := by
  have a := singletonCost h cnt mass
  have b := mono wp h.pair
  have c := mono wp h.triple
  have e := mono wp h.quartet
  rw [add,firstTransfer mass,add,quotient,const] at b
  rw [add,add,quotient,transfer mass 2,const] at c
  rw [add,transfer mass 3,const] at e
  obtain ⟨b₂,b₃,b₄⟩ := Incidence.weightCosts wp mass
  linarith only [a,b,c,e,b₂,b₃,b₄,h.positive]

theorem dispersion [DecidableEq ι] {b : ι → ℝ} {t : ι → ι → ℝ} (f : Feasible S t b)
    (cnt : S.card ≤ 78) (hm : mass S b = 24)
    (rows : ∃ d, Signs S (fun i => (b i)^3) d) : spread S b < 0.255 := by
  obtain ⟨_,h⟩ := rows
  exact budget h cnt (fun i hi => pow_nonneg (f.pos i hi).le _) hm


end FullSupport
end D4
