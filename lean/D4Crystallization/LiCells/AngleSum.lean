-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AngleScale
public import D4Crystallization.LiCells.CellPartition

@[expose] public section

/-!
# Incidence laws for disjoint strict sectors

The solid-angle sum at a vertex is one by local coverage. For the positive
edge term it suffices to bound the sum by one. We do not need coverage at
an edge midpoint by the labels containing that edge.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Filter Metric Set
open scoped Classical Topology ENNReal

section Families
variable {ι : Type*} {I : Finset ι} {K : ι → Set E} {p : E}

theorem aperture_sum (hd : PairwiseDisjoint (I : Set ι) K)
    (hm : ∀ i ∈ I, MeasurableSet (K i)) (p : E) (r : ℝ) :
    (∑ i ∈ I, aperture (K i) p r) = aperture (⋃ i ∈ I, K i) p r := by
  have hp : PairwiseDisjoint (I : Set ι) (fun i => K i ∩ closedBall p r) :=
    fun i hi j hj ne => (hd hi hj ne).mono inter_subset_left inter_subset_left
  have h := measureReal_biUnion_finset (μ := volume) hp
    (fun i hi => (hm i hi).inter measurableSet_closedBall)
    (fun _ _ => measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)
  simp only [aperture, iUnion_inter, h, Finset.sum_div]

theorem angle_union_limit (hd : PairwiseDisjoint (I : Set ι) K)
    (hm : ∀ i ∈ I, MeasurableSet (K i)) (hp : ∀ i ∈ I, Contracts (K i) p) :
    Tendsto (fun n => aperture (⋃ i ∈ I, K i) p (sampleRadius n)) atTop
      (𝓝 (∑ i ∈ I, angleAt (K i) p)) := by
  simp_rw [← aperture_sum hd hm]
  exact tendsto_finsetSum _ (fun i hi => aperture_limit (hp i hi))

theorem angle_sum_le (hd : PairwiseDisjoint (I : Set ι) K)
    (hm : ∀ i ∈ I, MeasurableSet (K i)) (hp : ∀ i ∈ I, Contracts (K i) p) :
    (∑ i ∈ I, angleAt (K i) p) ≤ 1 := by
  apply le_of_tendsto' (angle_union_limit hd hm hp)
  intro n
  exact (div_le_one (ball_volume_pos p (sample_pos n))).mpr
    (measureReal_mono inter_subset_right measure_closedBall_lt_top.ne)

theorem angle_sum_eq (hd : PairwiseDisjoint (I : Set ι) K)
    (hm : ∀ i ∈ I, MeasurableSet (K i)) (hp : ∀ i ∈ I, Contracts (K i) p)
    (hc : ball p 1 ⊆ ⋃ i ∈ I, K i) :
    (∑ i ∈ I, angleAt (K i) p) = 1 := by
  apply tendsto_nhds_unique (angle_union_limit hd hm hp)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have sub : closedBall p (sampleRadius n) ⊆ ⋃ i ∈ I, K i :=
    (closedBall_subset_ball (sample_lt n)).trans hc
  simp only [aperture, inter_eq_self_of_subset_right sub, div_self (ball_volume_pos p (sample_pos n)).ne']

end Families

def charge (X S : Finset E) (p : E) : ℝ :=
  if p ∈ S then angleAt (sector X S) p else 0

def credit (X S e : Finset E) : ℝ :=
  if e ∈ Physical.edges S then angleAt (sector X S) (mid e) else 0

variable {S X e : Finset E} {p : E}

theorem charge_sum (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (hp : p ∈ X) :
    (∑ S ∈ labels X, charge X S p) = 1 := by
  unfold charge
  rw [← Finset.sum_filter]
  refine angle_sum_eq ?_ (fun S _ => sector_measurable X S)
    (fun S hs => (base_site (Finset.mem_filter.mp hs).2).contracts _) ?_
  · exact (sectors_pairwise hX).subset (Finset.filter_subset _ _)
  · intro x hx
    obtain ⟨S,hS,h⟩ := mem_iUnion₂.mp (vertex_cover hX hp hx)
    obtain ⟨hs,hx⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,hs⟩,hx⟩

theorem credit_sum (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (e : Finset E) :
    (∑ S ∈ labels X, credit X S e) ≤ 1 := by
  unfold credit
  rw [← Finset.sum_filter]
  refine angle_sum_le ?_ (fun S _ => sector_measurable X S)
    (fun S hs => (base_mid (Finset.mem_filter.mp hs).2).contracts _)
  exact (sectors_pairwise hX).subset (Finset.filter_subset _ _)

end D4.Cell
