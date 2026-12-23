-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.GramAverage

@[expose] public section

/-!
# Angle sums of a nondegenerate Euclidean 4-simplex

For any three facets the angle of their edge is half the sum of their
three pair fractions minus a quarter. The sum over all five vertex
fractions is half the sum of the ten pair fractions minus one.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/
noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Set Filter Deformation
open scoped Classical
variable {I : Type*} [Fintype I] (B : AffineBasis I ℝ E)
    (n : Fintype.card I = 5)
include n

theorem outside_three {i j : I} (ne : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = 3 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,n]

theorem sum_four :
    (∑ i, angleAt (openSimplex B) (B i)) = total B Finset.univ 4 := by
  simp_rw [vertex,total]
  apply Finset.sum_bij (fun i _ => Finset.univ.erase i)
  · intro i hi
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,?_⟩
    rw [Finset.card_erase_of_mem hi,Finset.card_univ,n]
  · intro i hi j hj e
    by_contra ne
    have m := Finset.mem_erase.mpr ⟨ne,hi⟩
    rw [← e] at m
    exact Finset.notMem_erase _ _ m
  · intro K hK
    obtain ⟨sub,count⟩ := Finset.mem_powersetCard.mp hK
    have u : (Finset.univ \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset sub,count,Finset.card_univ,n]
    obtain ⟨i,h⟩ := Finset.card_eq_one.mp u
    obtain ⟨hi,out⟩ := Finset.mem_sdiff.mp (h.symm ▸ Finset.mem_singleton_self i :
      i ∈ Finset.univ \ K)
    refine ⟨i, hi, Eq.symm (Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨sub,out⟩) ?_)⟩
    rw [Finset.card_erase_of_mem hi,count,Finset.card_univ,n]
  · intros; rfl

theorem vertex_sum :
    (∑ i, angleAt (openSimplex B) (B i)) = total B Finset.univ 2 / 2 - 1 := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [sum_four B n,transfer B Finset.univ 4 4 (fun _ h => five B h n)]
  norm_num

theorem edge_sum {i j : I} (ne : i ≠ j) :
    angleAt (openSimplex B) (midpoint ℝ (B i) (B j)) =
      total B ((Finset.univ.erase i).erase j) 2 / 2 - 1 / 4 := by
  have : Nontrivial I := ⟨⟨i,j,ne⟩⟩
  let J := (Finset.univ.erase i).erase j
  have size : J.card = 3 := outside_three n ne
  have e : J.powersetCard 3 = {J} := size ▸ Finset.powersetCard_self J
  rw [edge, ← transfer B J 3 1 (fun _ h => three B J h size), total, e, Finset.sum_singleton]

end D4.Cell.Gram
