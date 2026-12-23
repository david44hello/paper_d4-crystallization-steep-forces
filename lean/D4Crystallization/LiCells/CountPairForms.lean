-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountWeighted
public import D4Crystallization.LiCells.PivotKernel

@[expose] public section

/-! Group an ordered Gram sum on two-element subsets by its union.
    No symmetry, sign or nonvanishing assumptions enter the identity.
    A repeated label contributes one extra factor of its weight. -/
noncomputable section
namespace D4
namespace Forms
open Finset FullSupport
variable {ι : Type*} [DecidableEq ι]

def overlap (w : ι → ℝ) (K : Finset ι → Finset ι → ℝ) (U : Finset ι) :=
  ∑ I ∈ U.powersetCard 2, ∑ J ∈ U.powersetCard 2,
    if I ∪ J = U then (∏ k ∈ I ∩ J, w k) * K I J else 0

def layer (S : Finset ι) := (S.powersetCard 2 ∪ S.powersetCard 3) ∪ S.powersetCard 4

omit [DecidableEq ι] in
lemma disj (S : Finset ι) {a b : ℕ} (d : a ≠ b) :
    Disjoint (S.powersetCard a) (S.powersetCard b) := by
  exact disjoint_left.mpr fun _ hI hJ =>
    d ((mem_powersetCard.mp hI).2.symm.trans (mem_powersetCard.mp hJ).2)

lemma two_union (S : Finset ι) (I : Finset ι × Finset ι)
    (h : I ∈ S.powersetCard 2 ×ˢ S.powersetCard 2) :
    I.1 ∪ I.2 ∈ layer S := by
  obtain ⟨m,n⟩ := mem_product.mp h
  obtain ⟨a,x⟩ := mem_powersetCard.mp m
  obtain ⟨b,y⟩ := mem_powersetCard.mp n
  have c := union_subset a b
  have lower := card_le_card (subset_union_left (s₁:=I.1) (s₂:=I.2))
  have upper := card_union_le I.1 I.2
  simp only [layer,mem_union,mem_powersetCard,c,true_and]
  omega

lemma layer_subset {S U : Finset ι} (h : U ∈ layer S) : U ⊆ S := by
  simp only [layer,mem_union,mem_powersetCard] at h
  rcases h with (a|b)|c
  · exact a.1
  · exact b.1
  · exact c.1

lemma restrict_pairs {U S : Finset ι} (s : U ⊆ S) :
    ((S.powersetCard 2 ×ˢ S.powersetCard 2).filter fun x => x.1 ∪ x.2 = U) =
    ((U.powersetCard 2 ×ˢ U.powersetCard 2).filter fun x => x.1 ∪ x.2 = U) := by
  ext ⟨I,J⟩
  simp only [mem_filter,mem_product,mem_powersetCard]
  refine ⟨fun g => ⟨⟨⟨?_,g.1.1.2⟩,⟨?_,g.1.2.2⟩⟩,g.2⟩,
    fun g => ⟨⟨⟨g.1.1.1.trans s,g.1.1.2⟩,⟨g.1.2.1.trans s,g.1.2.2⟩⟩,g.2⟩⟩
  · rw [← g.2]; exact subset_union_left
  · rw [← g.2]; exact subset_union_right

lemma one_union {U S : Finset ι} (s : U ⊆ S) (w : ι → ℝ)
    (K : Finset ι → Finset ι → ℝ) :
    (∑ x ∈ (S.powersetCard 2 ×ˢ S.powersetCard 2).filter (fun x => x.1 ∪ x.2 = U),
      (∏ i ∈ x.1, w i)*(∏ j ∈ x.2, w j)*K x.1 x.2) = (∏ k ∈ U, w k) * overlap w K U := by
  rw [restrict_pairs s,overlap,← sum_product',← sum_filter,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← prod_union_inter,(mem_filter.mp hx).2,mul_assoc]

lemma pairSum (S : Finset ι) (w : ι → ℝ) (K : Finset ι → Finset ι → ℝ) :
    (∑ I ∈ S.powersetCard 2, ∑ J ∈ S.powersetCard 2,
      (∏ i ∈ I, w i)*(∏ j ∈ J, w j)*K I J) =
    pay S w 2 (overlap w K) + pay S w 3 (overlap w K) + pay S w 4 (overlap w K) := by
  have total : (∑ U ∈ layer S, (∏ k ∈ U, w k) * overlap w K U) =
      pay S w 2 (overlap w K) + pay S w 3 (overlap w K) + pay S w 4 (overlap w K) := by
    have p : Disjoint (S.powersetCard 2 ∪ S.powersetCard 3) (S.powersetCard 4) :=
      disjoint_union_left.mpr ⟨disj S (by decide),disj S (by decide)⟩
    rw [layer,sum_union p,sum_union (disj S (show 2 ≠ (3:ℕ) by decide))]; rfl
  rw [← total, ← sum_product']
  refine (sum_fiberwise_of_maps_to (two_union S)
    (fun x => (∏ i ∈ x.1, w i)*(∏ j ∈ x.2, w j)*K x.1 x.2)).symm.trans ?_
  exact sum_congr rfl fun U h => one_union (layer_subset h) w K

end Forms
end D4
