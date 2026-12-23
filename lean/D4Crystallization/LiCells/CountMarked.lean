-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountAngular

@[expose] public section

/-! Signed edge-price cancellation for both joint marked rows. The same
    proof applies to arbitrary finite disjoint supports and any amplitudes
    satisfying the three prescribed sum bounds. -/
noncomputable section
namespace D4
namespace Marked
open Finset
variable {ι : Type*}

def M : ℝ := 7.34847

structure Data (ι : Type*) extends Angular.Pure ι where
  V : Finset ι → ℝ
  A : Finset ι → ι → ℝ
  B : ι → Finset ι → ℝ
  L : ℝ
  η : ℝ
  ζ : ℝ
  e₂ : ℝ
  e₃ : ℝ
  e₄ : ℝ
  eA : ℝ
  eB : ℝ

def net (d : Data ι) := d.L-276*d.e₂-92*d.e₃-276*M*d.eA-12*(M^2-1)*d.eB

def weightedA (P Q : Finset ι) (a : ι → ℝ) (d : Data ι) :=
  ∑ I ∈ P.powersetCard 2, ∑ j ∈ Q, a j * d.A I j

def weightedB (P Q : Finset ι) (a : ι → ℝ) (d : Data ι) :=
  ∑ i ∈ P, ∑ J ∈ Q.powersetCard 2, (∏ j ∈ J, a j) * d.B i J

variable [DecidableEq ι]

structure Signs (P Q : Finset ι) (t : ι → ι → ℝ) (a : ι → ℝ)
    (d : Data ι) (v : ℝ → ℝ) : Prop where
  pure : Angular.Signs P d.toPure d.e₃ d.e₄
  positive : 0 ≤ Angular.pureSum P d.toPure + weightedA P Q a d + weightedB P Q a d
  mark : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → d.V {i,j} = v (t i j)
  costA : 0 ≤ d.η+d.eA
  costB : 0 ≤ d.ζ+d.eB
  pair : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
    d.V {i,j} + (M*d.η + (M^2-1)*d.ζ/23 + d.L/276 - d.e₂) ≤
      d.price {i,j} + excess t i j
  mixedA : ∀ I ∈ P.powersetCard 2, ∀ j ∈ Q, d.A I j ≤ d.η+d.eA + a j*d.V I
  mixedB : ∀ i ∈ P, ∀ J ∈ Q.powersetCard 2, d.B i J ≤ d.ζ+d.eB

variable {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} {d : Data ι} {v : ℝ → ℝ}

lemma sumA (n : P.card = 24) (pos : ∀ j ∈ Q, 0 ≤ a j)
    (ma : (∑ j ∈ Q, a j) ≤ M) (h : Signs P Q t a d v) :
    weightedA P Q a d ≤ 276*M*(d.η+d.eA) + norm2 Q a*(∑ I ∈ P.powersetCard 2, d.V I) := by
  have single (I) (hi : I ∈ P.powersetCard 2) :
      (∑ j ∈ Q, a j*d.A I j) ≤ M*(d.η+d.eA) + norm2 Q a*d.V I := by
    calc
      _ ≤ ∑ j ∈ Q, (a j*(d.η+d.eA) + (a j)^2*d.V I) := by
        refine sum_le_sum fun j hj => ?_
        have r := mul_le_mul_of_nonneg_left (h.mixedA I hi j hj) (pos j hj)
        linarith only [r]
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul,← sum_mul,norm2]
        exact add_le_add_left (mul_le_mul_of_nonneg_right ma h.costA) _
  have g := sum_le_sum single
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Angular.card₂ n,← mul_sum] at g
  push_cast at g
  unfold weightedA
  linarith only [g]

lemma sumB (n : P.card = 24) (pos : ∀ j ∈ Q, 0 ≤ a j)
    (mb : (∑ j ∈ Q, a j)^2 - norm2 Q a ≤ M^2-1)
    (h : Signs P Q t a d v) :
    weightedB P Q a d ≤ 12*(M^2-1)*(d.ζ+d.eB) := by
  rw [← Incidence.pairWeight] at mb
  have single (i) (hi : i ∈ P) :
      (∑ J ∈ Q.powersetCard 2, (∏ j ∈ J, a j) * d.B i J) ≤ (M^2-1)/2*(d.ζ+d.eB) := by
    calc
      _ ≤ ∑ J ∈ Q.powersetCard 2, (∏ j ∈ J, a j) * (d.ζ+d.eB) := by
        refine sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (h.mixedB i hi J hJ) ?_
        exact prod_nonneg fun j hj => pos j ((mem_powersetCard.mp hJ).1 hj)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [mb]) h.costB
  have g := sum_le_sum single
  rw [sum_const,nsmul_eq_mul,n] at g
  push_cast at g
  unfold weightedB
  linarith only [g]

def Floor (P : Finset ι) (t : ι → ι → ℝ) (v : ℝ → ℝ) (v₀ : ℝ) :=
  2*v₀ ≤ ∑ i ∈ P, ∑ j ∈ P.erase i, v (t i j)

lemma budget {v₀ L₀ : ℝ} (n : P.card = 24) (pos : ∀ j ∈ Q, 0 ≤ a j)
    (nm : norm2 Q a ≤ 1) (ma : (∑ j ∈ Q, a j) ≤ M)
    (mb : (∑ j ∈ Q, a j)^2 - norm2 Q a ≤ M^2-1)
    (h : Signs P Q t a d v) (price : Floor P t v v₀) (gain : L₀ < net d - 10626*d.e₄) :
    L₀ + (1-norm2 Q a)*v₀ < energy P t := by
  have g := Angular.pairCost n d.price (fun i j => d.V {i,j}) _ h.pair
  rw [Incidence.sumPairs] at g
  have fd : v₀ ≤ ∑ I ∈ P.powersetCard 2, d.V I := by
    have f : (∑ i ∈ P, ∑ j ∈ P.erase i, d.V {i,j}) =
        ∑ i ∈ P, ∑ j ∈ P.erase i, v (t i j) :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
        h.mark i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    rw [Incidence.sumPairs] at f
    unfold Floor at price
    linarith only [f,price]
  have l := mul_le_mul_of_nonneg_left fd (sub_nonneg.mpr nm)
  unfold net at gain
  linarith only [l,g,gain,h.positive,Angular.pureCost n h.pure,sumA n pos ma h,sumB n pos mb h]

def Rows (P Q : Finset ι) (t : ι → ι → ℝ) (c b₀ b₁ L₀ : ℝ) (v : ℝ → ℝ) :=
  ∀ a : ι → ℝ, (∀ j ∈ Q, 0 ≤ a j ∧ a j ≤ 1) →
    between P t c → between Q t (3/4) →
    (∀ i ∈ P, ∀ j ∈ Q, t i j ≤ (1-a j)*b₀ + a j*b₁) →
    ∃ d, Signs P Q t a d v ∧ L₀ < net d - 10626*d.e₄

theorem row {c b₀ b₁ L₀ v₀ : ℝ}
    (rows : Rows P Q t c b₀ b₁ L₀ v)
    (price : between P t c → Floor P t v v₀) : Row P Q t c b₀ b₁ L₀ v₀ := by
  intro a n _ pos nm ma mb cp cq mix
  obtain ⟨d,h,g⟩ := rows a pos cp cq mix
  exact budget n (fun j hj => (pos j hj).1) nm ma mb h (price cp) g

end Marked
end D4
