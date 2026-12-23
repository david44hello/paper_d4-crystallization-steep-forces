-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountBlock
public import D4Crystallization.LiCells.CountForms
public import D4Crystallization.LiCells.PhysicalMinors

@[expose] public section

/-! Marked kernel banks for both angular rows. At a P-pivot the leg label
    selects one half of the matrix. At a Q-pivot its amplitude chooses the
    convex combination of the two matrices. -/
noncomputable section
namespace D4
namespace Block
open Finset

def unitVector (a : Bool) (k : ℕ) : ℝ := if k = a.toNat then 1 else 0

def pairForm (m : Array ℤ) (a b : Bool) := form 2 m (unitVector a) (unitVector b)

def global (G : Bank) (a b : Bool) (x : ℝ) :=
  ∑ k ∈ range 16, Short.zonal (k+1) x * pairForm (G k) a b

lemma pairFormEq (m : Array ℤ) (a b : Bool) :
    pairForm m a b = Table.value den m a.toNat b.toNat := by
  have i : a.toNat ∈ range 2 := by cases a <;> decide
  have j : b.toNat ∈ range 2 := by cases b <;> decide
  simp only [pairForm,form,unitVector,ite_mul,one_mul,zero_mul]
  simp [i,j]

lemma globalSymm (G : Bank) (a b : Bool) (x : ℝ) : global G a b x = global G b a x := by
  refine sum_congr rfl fun k _ => ?_
  rw [pairForm,pairForm,symmetric]

structure Draw where
  c : ℝ
  b₀ : ℝ
  b₁ : ℝ
  inner : Bank
  outer₀ : Bank
  outer₁ : Bank
  free : Bank
  innerGood : valid 9 double inner
  outer₀Good : valid 9 single outer₀
  outer₁Good : valid 9 single outer₁
  freeGood : valid 16 (fun _ => 2) free
  order : b₁ ≤ b₀

def Draw.bound (u : Draw) (a : ℝ) := (1-a)*u.b₀ + a*u.b₁

lemma Draw.bound_le (u : Draw) {a : ℝ} (p : 0 ≤ a) : u.bound a ≤ u.b₀ := by
  unfold Draw.bound
  linarith only [mul_le_mul_of_nonneg_left u.order p]

def Draw.which (u : Draw) (a : Bool) := if a then u.b₀ else u.c

def Draw.pivot (u : Draw) (a b : Bool) :=
  transverse double u.inner (u.which a) (u.which b) a b

def Draw.aux (u : Draw) (A : Bank) :=
  transverse single A u.b₀ u.b₀ false false

def Draw.blend (u : Draw) (z x y t : ℝ) :=
  (1-z)*u.aux u.outer₀ x y t + z*u.aux u.outer₁ x y t

variable {ι : Type*} {P Q S : Finset ι} {t : ι → ι → ℝ}

theorem Draw.globalPSD (u : Draw) (phys : Physical.Realized S t) (a : ι → Bool) :
    Zonal.PSD S (fun i j => global u.free (a i) (a j) (t i j)) := by
  refine Zonal.PSD.sum (f:=fun k i j => Short.zonal (k+1)
    (t i j) * pairForm (u.free k) (a i) (a j)) ?_
  intro k hk
  obtain ⟨v,g,rfl⟩ := phys
  exact Physical.free_product g ((u.freeGood k hk).bilinear S
    (fun i => unitVector (a i))) (k+1)

variable [DecidableEq ι]

def label (Q : Finset ι) (i : ι) := decide (i ∈ Q)

lemma innerLabel {i : ι} (d : Disjoint P Q) (hi : i ∈ P) : label Q i = false :=
  decide_eq_false (disjoint_left.mp d hi)

lemma outerLabel {i : ι} (hi : i ∈ Q) : label Q i = true := decide_eq_true hi

def Draw.instantiate (u : Draw) (K : Finset ι → Finset ι → ℝ) (Q : Finset ι)
    (t : ι → ι → ℝ) (a : ι → ℝ) : Forms.Mixed ι where
  K := K
  H i j k := u.pivot (label Q j) (label Q k) (t i j) (t i k) (t j k)
  Hq e i j := u.blend (a e) (t e i) (t e j) (t i j)
  G i j := global u.free (label Q i) (label Q j) (t i j)

theorem Draw.good (u : Draw) {K : Finset ι → Finset ι → ℝ} {a : ι → ℝ}
    (phys : Physical.Realized (P ∪ Q) t)
    (h : Zonal.PSD (P.powersetCard 2 ∪ Q.powersetCard 1) K)
    (p : ∀ e ∈ Q, 0 ≤ a e ∧ a e ≤ 1) :
    Forms.MixedGood P Q (u.instantiate K Q t a) where
  spin := h
  free := u.globalPSD phys (label Q)
  inner i hi := transversePSD phys (mem_union_left _ hi)
    (union_subset_union (erase_subset i P) (Subset.refl Q))
    u.innerGood (fun j => u.which (label Q j)) (label Q)
  outer e he := by
    have g (F : Bank) (v : valid 9 single F) :
        Zonal.PSD P (fun i j => u.aux F (t e i) (t e j) (t i j)) :=
      transversePSD phys (mem_union_right _ he) subset_union_left
        v (fun _ => u.b₀) (fun _ => false)
    exact (g _ u.outer₀Good).blend (g _ u.outer₁Good) (p e he).1 (p e he).2

end Block
end D4
