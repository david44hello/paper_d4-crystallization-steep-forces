-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FourDouble
public import D4Crystallization.LiCells.OpenSimplex

@[expose] public section

/-! The score of a labelled cell over any region. `labelled S K` uses the
volume of `K` and the angles of `K` at the sites of `S` and at the
midpoints of the physical edges. Summing over all pairs instead of the
physical edges changes nothing, since the edge weight vanishes beyond the
cutoff.
Paper: the cell score `eq:score`.
-/

noncomputable section
namespace D4.Cell.Deformation
open MeasureTheory Filter Set
open scoped Topology Classical

def labelled (S : Finset E) (K : Set E) : ℝ :=
  volume.real K - 12 * (∑ p ∈ S, angleAt K p) +
    (1/3)*(∑ e ∈ Physical.edges S, Physical.edgeWeight e * angleAt K (mid e))

lemma labelled_pyramid (S : Finset E) (z : E) :
    labelled S (positive S {z}) = pyramid S z := rfl

lemma all_pairs (S : Finset E) (K : Set E) :
    (∑ e ∈ Physical.edges S, Physical.edgeWeight e * angleAt K (mid e)) =
    ∑ e ∈ S.powersetCard 2, Physical.edgeWeight e * angleAt K (mid e) := by
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro e he hn
  obtain ⟨h,c⟩ := Finset.mem_powersetCard.mp he
  have le : Physical.edgeWeight e ≤ 0 :=
    le_of_not_gt fun pos => hn (Physical.mem_edges.mpr ⟨h,c,pos⟩)
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp c
  rw [Physical.edgeWeight_pair ne] at le ⊢
  rw [Physical.weight_zero (le_of_not_gt fun lt =>
    (Physical.weight_pos lt).not_ge le),zero_mul]

variable {I : Type*} [Fintype I] {α : Type*} {l : Filter α}
    {v : I → E} {V : α → I → E} {k : Set E} {K : α → Set E}

def pairTerm (v : I → E) (K : Set E) (d : Finset I) :=
  Physical.edgeWeight (d.image v) * angleAt K (mid (d.image v))

lemma pairTerm_pair (hv : Function.Injective v) (K : Set E) {i j : I} (ne : i ≠ j) :
    pairTerm v K {i,j} = Physical.weight (dist (v i) (v j)) *
      angleAt K (midpoint ℝ (v i) (v j)) := by
  rw [pairTerm,Finset.image_insert,Finset.image_singleton,
    Physical.edgeWeight_pair (hv.ne ne), mid_pair (hv.ne ne)]

lemma labelled_index (hv : Function.Injective v) (k : Set E) :
    labelled (points v) k =
      volume.real k - 12 * (∑ i, angleAt k (v i)) +
        (1/3) * ∑ d ∈ (Finset.univ : Finset I).powersetCard 2, pairTerm v k d := by
  rw [labelled,points_sum hv,all_pairs]
  let f : I ↪ E := ⟨v,hv⟩
  have p : points v = Finset.univ.map f := (Finset.map_eq_image f Finset.univ).symm
  rw [p, Finset.powersetCard_map, Finset.sum_map]
  congr 2
  apply Finset.sum_congr rfl
  intro d _
  change Physical.edgeWeight (d.map f) * angleAt k (mid (d.map f)) = _
  rw [Finset.map_eq_image]
  rfl

end D4.Cell.Deformation
