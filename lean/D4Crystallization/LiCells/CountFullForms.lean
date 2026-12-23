-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountPivotForms
public import D4Crystallization.LiCells.CountCosts

@[expose] public section

/-! All positive forms in the exact-mass dispersion bound. The pair,
    pivot and global PSD statements are kept separate. -/
noncomputable section
namespace D4
namespace Forms
open Finset FullSupport
variable {ι : Type*}

structure Grams (ι : Type*) where
  K : Finset ι → Finset ι → ℝ
  H : ι → ι → ι → ℝ
  G : ι → ι → ℝ

structure Prices (ι : Type*) where
  allowance : ι → ℝ
  price : Finset ι → ℝ
  face : Finset ι → ℝ
  γ : ℝ

variable [DecidableEq ι]

structure Good (S : Finset ι) (p : Grams ι) : Prop where
  pair : Zonal.PSD (S.powersetCard 2) p.K
  pivot : ∀ i ∈ S, Zonal.PSD (S.erase i) (p.H i)
  free : Zonal.PSD S p.G

def full (p : Grams ι) (w : ι → ℝ) (m : Prices ι) : Data ι where
  g₁ i := (w i)^2 * p.G i i / 2
  g₂ I := overlap w p.K I + leg w p.H I + edge p.G I
  g₃ T := overlap w p.K T + off p.H T
  g₄ := overlap w p.K
  A := m.allowance
  price := m.price
  face := m.face
  γ := m.γ

def amount (S : Finset ι) (w : ι → ℝ) (d : Data ι) :=
  (∑ i ∈ S, d.g₁ i) + pay S w 2 d.g₂ + pay S w 3 d.g₃ + pay S w 4 d.g₄

variable {S : Finset ι} {p : Grams ι} {w : ι → ℝ} {m : Prices ι} {d : Data ι}

lemma fullEq (S : Finset ι) (p : Grams ι) (w : ι → ℝ) (m : Prices ι) :
    amount S w (full p w m) = quad (S.powersetCard 2) (fun I => ∏ i ∈ I, w i) p.K +
    pivot S w p.H + quad S w p.G / 2 := by
  rw [pivotSplit,quadSplit]
  simp only [amount,full,FullSupport.add,quad,pairSum]
  ring

lemma fullPositive (h : Good S p) (wp : ∀ i ∈ S, 0 ≤ w i) (m : Prices ι) :
    0 ≤ amount S w (full p w m) := by
  rw [fullEq]
  exact add_nonneg (add_nonneg (h.pair _) (pivotPositive wp h.pivot))
    (div_nonneg (h.free w) (by norm_num))

/-- These individual sign inequalities use the exact costs exported by the
    production checker, with all slack signs already included. -/
structure FullSigns (S : Finset ι) (w : ι → ℝ) (d : Data ι) : Prop where
  count : 0 ≤ d.γ
  single : ∀ i ∈ S,
    d.g₁ i + w i*(1-w i) + d.γ*(78*w i/24 - 1) ≤
      w i*((24-w i)*d.A i) + w i*(Costs.m0/24) + Costs.m1
  pair : ∀ I ∈ S.powersetCard 2,
    d.g₂ I + (∑ i ∈ I, d.A i) ≤ (free w I * d.price I)/22 + Costs.m2
  triple : ∀ T ∈ S.powersetCard 3,
    d.g₃ T + free w T*d.face T + (∑ I ∈ T.powersetCard 2, d.price I)/22 ≤ Costs.m4/22
  quartet : ∀ U ∈ S.powersetCard 4,
    d.g₄ U ≤ (∑ T ∈ U.powersetCard 3, d.face T) + Costs.m6

theorem toSigns (wp : ∀ i ∈ S, 0 ≤ w i) (h : Good S p)
    (v : FullSigns S w (full p w m)) : Signs S w (full p w m) where
  count := v.count
  positive := fullPositive h wp m
  single i hi := by
    have bound := mul_le_mul_of_nonneg_left Costs.mass0.le (wp i hi)
    linarith only [v.single i hi,bound,Costs.mass1]
  pair I hI := by linarith only [v.pair I hI,Costs.mass2]
  triple T hT := by linarith only [v.triple T hT,Costs.mass4]
  quartet U hU := by linarith only [v.quartet U hU,Costs.mass6]

end Forms
end D4
