-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SplitAngle
public import D4Crystallization.LiCells.SectorAccount
public import D4Crystallization.LiCells.LabelledScore

@[expose] public section

/-! Exact transfer of every charged site and every charged pair.
No angle contribution survives at an omitted endpoint.
Paper: cells as unions of simplices, `signs:split` and `signs:double`.
-/
noncomputable section
namespace D4.Cell.Flag.Split
open MeasureTheory Deformation Finset
open scoped Classical

variable {A S e : Finset E} {c p : E} {r : ℝ}
  (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r) (sz : 2 < S.card)
include fr sub ctr sz

lemma vertex_angles (hp : p ∈ S) :
    angleAt (stalled A) p =
      ∑ i ∈ S, if p ∈ S.erase i then angleAt (stalled (replaceAt A i c)) p else 0 := by
  simpa only [midpoint_self,and_self] using midpoint_angles fr sub ctr sz hp hp

lemma edge_angles (he : e ∈ Physical.edges S) :
    angleAt (stalled A) (mid e) =
      ∑ i ∈ S, if e ∈ Physical.edges (S.erase i)
        then angleAt (stalled (replaceAt A i c)) (mid e) else 0 := by
  obtain ⟨p,hp,q,hq,ne,rfl,_⟩ := Physical.edge_parts he
  have hs := Physical.mem_edges.mp he
  have pair (i : E) : ({p,q} : Finset E) ∈ Physical.edges (S.erase i) ↔
      p ∈ S.erase i ∧ q ∈ S.erase i := by
    rw [Physical.mem_edges]
    simp only [hs.2.1,hs.2.2,and_true,insert_subset_iff,singleton_subset_iff]
  simp_rw [mid_pair ne,pair]
  exact midpoint_angles fr sub ctr sz hp hq

lemma vertex_sum :
    (∑ p ∈ S, angleAt (stalled A) p) =
      ∑ i ∈ S, ∑ p ∈ S.erase i, angleAt (stalled (replaceAt A i c)) p := by
  rw [sum_congr rfl (fun p hp => vertex_angles fr sub ctr sz hp),sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (erase_subset _ _)]

lemma edge_sum :
    (∑ e ∈ Physical.edges S, Physical.edgeWeight e * angleAt (stalled A) (mid e)) =
      ∑ i ∈ S, ∑ e ∈ Physical.edges (S.erase i),
        Physical.edgeWeight e * angleAt (stalled (replaceAt A i c)) (mid e) := by
  rw [sum_congr rfl (fun e he => congrArg (Physical.edgeWeight e * ·)
    (edge_angles fr sub ctr sz he))]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (edges_mono (erase_subset _ _))]

theorem labelled_children :
    labelled S (stalled A) =
      ∑ i ∈ S, labelled (S.erase i) (stalled (replaceAt A i c)) := by
  simp only [labelled,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [children_volume fr sub ctr,vertex_sum fr sub ctr sz,edge_sum fr sub ctr sz]

omit fr sub ctr sz in
theorem labelled_pair {p q : E} (ne : p ≠ q) (K : Set E) :
    labelled {p,q} K =
      volume.real K - 12 * (angleAt K p + angleAt K q) +
      (1/3) * (Physical.weight (dist p q) * angleAt K (midpoint ℝ p q)) := by
  have k : ({p,q} : Finset E).powersetCard 2 = {{p,q}} := by
    rw [← card_pair ne,powersetCard_self]
  rw [labelled,sum_insert (by simpa using ne),sum_singleton,all_pairs,k,sum_singleton,
    Physical.edgeWeight_pair ne,mid_pair ne]

end D4.Cell.Flag.Split
