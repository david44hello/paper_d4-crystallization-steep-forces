-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FanFrame

@[expose] public section

/-!
Ties in the smallest scaled barycentric coordinate produce cones
over at most three sites. Those have zero four-dimensional volume
(`wedge_null`).
Paper: the split of a strict cell at its circumcenter, `signs:high` (`signs:split`, `signs:minimal`).
-/
noncomputable section
namespace D4.Cell
open MeasureTheory Filter Metric
open scoped Classical ENNReal Topology

variable {T : Finset E}

theorem wedge_null (c : E) (k : T.card ≤ 3) : volume (positive T {c}) = 0 := by
  let v := T.image (fun p => p-c)
  let L := Submodule.span ℝ (v : Set E)
  have rank : Module.finrank ℝ L ≤ 3 :=
    (finrank_span_finset_le_card (R := ℝ) v).trans (Finset.card_image_le.trans k)
  have small : L ≠ ⊤ := by
    intro h
    rw [h] at rank
    norm_num [E] at rank
  have null : volume ((fun x : E => -c+x) ⁻¹' (L : Set E)) = 0 := by
    rw [measure_preimage_add]
    exact Measure.addHaar_submodule volume L small
  refine measure_mono_null ?_ null
  rintro x ⟨b,t,z,hb,ht,hs,hz,val⟩
  obtain rfl : z = c := hz
  have mix : Mix T x b t z := ⟨hb,le_of_lt ht,hs,val⟩
  change -z + x ∈ L
  rw [add_comm,← sub_eq_add_neg,← mix.translated]
  refine L.sum_mem fun p hp => L.smul_mem _ (Submodule.subset_span ?_)
  exact Finset.mem_image.mpr ⟨p,hp,rfl⟩

end D4.Cell

namespace D4.Cell.Flag
open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology

variable {S T U : Finset E} {x c : E} {r : ℝ} {w : E → ℝ} (h : Fan S c r w)
include h

theorem Fan.pieces (hx : x ∈ full S) :
    ∃ T ⊆ S, x ∈ positive T {c} ∧ (T.card ≤ 3 ∨ T ∈ S.powersetCard 4) := by
  obtain ⟨v,q,y,hv,hq,hs,hy,val⟩ := hx
  have z : q = 0 := by
    by_contra ne
    have n := hy (lt_of_le_of_ne hq (Ne.symm ne))
    rw [h.legal.normal_empty h.pack h.size] at n
    exact n
  rw [z,add_zero] at hs
  rw [z,zero_smul,add_zero] at val
  obtain ⟨i,hi,m⟩ := S.exists_min_image (fun p => v p/w p) h.legal.2.1
  let t := v i/w i
  have ht : 0 < t := div_pos (hv i hi) (h.pos i hi)
  let f (p : E) := v p - t*w p
  let T := S.filter fun p => 0 < f p
  have sub : T ⊆ S := filter_subset _ _
  have out (p : E) (hp : p ∈ S) (hn : p ∉ T) : f p = 0 := by
    have no : f p ≤ 0 := le_of_not_gt (fun e => hn (mem_filter.mpr ⟨hp,e⟩))
    exact no.antisymm (sub_nonneg.mpr ((le_div_iff₀ (h.pos _ hp)).mp (m _ hp)))
  have ei : i ∉ T := by
    intro n
    have : 0 < f i := (mem_filter.mp n).2
    simp [f,t,(h.pos i hi).ne'] at this
  have k : T.card < 5 := by
    rw [← h.size]
    exact card_lt_card ⟨sub,fun g => ei (g hi)⟩
  refine ⟨T,sub,⟨f,t,c,fun _ hp => (mem_filter.mp hp).2,ht,?_,rfl,?_⟩,?_⟩
  · rw [sum_subset sub out]
    simp only [f,sum_sub_distrib,← mul_sum,hs,h.mass,mul_one,sub_add_cancel]
  · rw [sum_subset sub (show ∀ p ∈ S, p ∉ T → f p • p = 0 from
      fun p hp hn => by rw [out p hp hn,zero_smul])]
    simp only [f,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,h.value,sub_add_cancel,val]
  · exact or_iff_not_imp_left.mpr (fun a => mem_powersetCard.mpr ⟨sub,by omega⟩)

theorem Fan.ae_faces :
    full S =ᵐ[volume] ⋃ T ∈ S.powersetCard 4, positive T {c} := by
  have avoid : ∀ᵐ x ∂volume, ∀ T ∈ S.powerset, T.card ≤ 3 → x ∉ positive T {c} := by
    apply (Filter.eventually_all_finite (p := fun T x => T.card ≤ 3 → x ∉ positive T {c})
      S.powerset.finite_toSet).mpr
    intro T _
    by_cases k : T.card ≤ 3
    · simp only [k,true_implies,ae_iff,not_not,Set.ofPred_mem_eq]
      exact wedge_null c k
    exact Eventually.of_forall fun _ a => (k a).elim
  filter_upwards [avoid] with x hx
  apply propext
  constructor
  · intro m
    obtain ⟨T,sub,u,k|member⟩ := h.pieces m
    · exact (hx T (mem_powerset.mpr sub) k u).elim
    exact Set.mem_iUnion₂.mpr ⟨T,member,u⟩
  · intro mem
    obtain ⟨T,k,u⟩ := Set.mem_iUnion₂.mp mem
    exact h.subset (mem_powersetCard.mp k).1 u

theorem Fan.measure {W : Set E} (m : MeasurableSet W) :
    volume.real (full S ∩ W) =
      ∑ T ∈ S.powersetCard 4, volume.real (positive T {c} ∩ W) := by
  let f (T : Finset E) := positive T {c} ∩ W
  have hd : (S.powersetCard 4 : Set (Finset E)).PairwiseDisjoint f := by
    intro T ht U hu ne
    exact (h.disjoint ht hu ne).mono Set.inter_subset_left Set.inter_subset_left
  have hm (T) (_ : T ∈ S.powersetCard 4) : MeasurableSet (f T) :=
    (positive_measurable _ isClosed_singleton).inter m
  have fin (T) (ht : T ∈ S.powersetCard 4) : volume (f T) ≠ ∞ :=
    measure_ne_top_of_subset
      (Set.inter_subset_left.trans (h.subset (mem_powersetCard.mp ht).1))
      (full_finite h.legal h.pack)
  rw [← measureReal_biUnion_finset hd hm fin]
  apply measureReal_congr
  filter_upwards [h.ae_faces] with x hx
  change (x ∈ full S ∩ W) = (x ∈ ⋃ T ∈ S.powersetCard 4, f T)
  simp only [f,← Set.iUnion_inter]
  exact congrArg (fun p : Prop => p ∧ x ∈ W) hx

theorem Fan.volume_eq :
    volume.real (full S) = ∑ T ∈ S.powersetCard 4, volume.real (positive T {c}) := by
  simpa only [Set.inter_univ] using h.measure MeasurableSet.univ

end D4.Cell.Flag
