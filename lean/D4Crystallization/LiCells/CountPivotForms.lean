-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountPairForms

@[expose] public section

/-! Distinct-set expansion of pivot and free Gram forms. The formula
    includes every repeated leg before division by two. -/
noncomputable section
namespace D4
namespace Forms
open Finset FullSupport
variable {ι : Type*} [DecidableEq ι]

lemma pointed (S : Finset ι) (n : ℕ) (w : ι → ℝ) (f : ι → Finset ι → ℝ) :
    pay S w (n+1) (fun T => ∑ i ∈ T, f i (T.erase i)) =
      ∑ i ∈ S, w i * pay (S.erase i) w n (f i) := by
  unfold pay
  simp only [mul_sum]
  rw [sum_sigma' (σ:=fun _ => ι),sum_sigma' (σ:=fun _ => Finset ι)]
  refine sum_bij' (fun x _ => ⟨x.2,x.1.erase x.2⟩)
    (fun x _ => ⟨insert x.1 x.2,x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,i⟩ h
    obtain ⟨m,z⟩ := mem_sigma.mp h
    obtain ⟨a,b⟩ := mem_powersetCard.mp m
    refine mem_sigma.mpr ⟨a z,mem_powersetCard.mpr ⟨erase_subset_erase i a,?_⟩⟩
    change (T.erase i).card = n
    rw [card_erase_of_mem z,b]; omega
  · rintro ⟨i,T⟩ h
    obtain ⟨m,z⟩ := mem_sigma.mp h
    obtain ⟨a,b⟩ := mem_powersetCard.mp z
    have c : i ∉ T := fun e => notMem_erase i S (a e)
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset m
      (a.trans (erase_subset _ _)),by simpa [card_insert_of_notMem c] using b⟩,mem_insert_self _ _⟩
  · rintro ⟨T,i⟩ h
    change (⟨insert i (T.erase i),i⟩ : Sigma (fun _ : Finset ι => ι)) = _
    rw [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨i,T⟩ h
    have c : i ∉ T := fun e => notMem_erase i S ((mem_powersetCard.mp (mem_sigma.mp h).2).1 e)
    change (⟨i,(insert i T).erase i⟩ : Sigma (fun _ : ι => Finset ι)) = _
    rw [erase_insert c]
  · rintro ⟨T,i⟩ h
    change (∏ j ∈ T, w j)*f i (T.erase i) = w i * ((∏ j ∈ T.erase i, w j) * f i (T.erase i))
    rw [← mul_assoc,mul_prod_erase T w (mem_sigma.mp h).2]

def edge (G : ι → ι → ℝ) (I : Finset ι) :=
  ∑ i ∈ I, ∑ j ∈ I.erase i, G i j / 2

def off (H : ι → ι → ι → ℝ) (T : Finset ι) :=
  ∑ i ∈ T, edge (H i) (T.erase i)

def leg (w : ι → ℝ) (H : ι → ι → ι → ℝ) (I : Finset ι) :=
  edge (fun i j => w j*H i j j) I

def quad (S : Finset ι) (w : ι → ℝ) (G : ι → ι → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, w i*w j*G i j

lemma edgeSum (S : Finset ι) (w : ι → ℝ) (G : ι → ι → ℝ) :
    pay S w 2 (edge G) =
      ∑ i ∈ S, w i * ∑ j ∈ S.erase i, w j * (G i j / 2) := by
  have x := pointed S 1 w (fun i I => ∑ j ∈ I, G i j / 2)
  rw [show pay S w 2 (edge G) = _ from x]
  exact sum_congr rfl fun i _ => by rw [pay,Incidence.sumOne]; simp

lemma quadSplit (S : Finset ι) (w : ι → ℝ) (G : ι → ι → ℝ) :
    quad S w G / 2 = (∑ i ∈ S, (w i)^2 * G i i / 2) + pay S w 2 (edge G) := by
  rw [quad,edgeSum,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_erase_add S (fun j => w i*w j*G i j) hi,add_mul,add_comm]
  congr 1
  · ring
  · rw [sum_mul,mul_sum]
    exact sum_congr rfl fun j _ => by ring

def pivot (S : Finset ι) (w : ι → ℝ) (H : ι → ι → ι → ℝ) :=
  ∑ i ∈ S, w i * (quad (S.erase i) w (H i) / 2)

lemma pivotSplit (S : Finset ι) (w : ι → ℝ) (H : ι → ι → ι → ℝ) :
    pivot S w H = pay S w 2 (leg w H) + pay S w 3 (off H) := by
  have e := pointed S 2 w (fun i => edge (H i))
  unfold pivot leg off
  rw [e,edgeSum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [quadSplit,mul_add]
  congr 2
  exact sum_congr rfl fun j _ => by ring

lemma pivotPositive {S : Finset ι} {w : ι → ℝ} {H : ι → ι → ι → ℝ}
    (p : ∀ i ∈ S, 0 ≤ w i) (g : ∀ i ∈ S, Zonal.PSD (S.erase i) (H i)) :
    0 ≤ pivot S w H :=
  sum_nonneg fun i hi => mul_nonneg (p i hi) (div_nonneg (g i hi w) (by norm_num))

lemma edgeEq (G : ι → ι → ℝ) {i j : ι} (n : i ≠ j) :
    edge G {i,j} = (G i j + G j i)/2 := by
  simp [edge,n,n.symm]
  ring

end Forms
end D4
