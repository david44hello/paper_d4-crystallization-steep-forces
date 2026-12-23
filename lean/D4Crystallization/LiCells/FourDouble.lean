-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FourNormals
public import D4Crystallization.LiCells.AngleScale

@[expose] public section

/-!
# Doubling the labelled score of one four-dimensional pyramid

The two open pyramids are disjoint. Their missing base is null. Each
window invariant under the reflection through the base sees equal masses.
In particular this works at every labelled vertex and edge midpoint.
The extra endpoint receives no vertex or edge charges.
Paper: the doubled pyramid, `signs:double`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Filter Set Metric
open scoped Classical Topology ENNReal

variable {X S : Finset E} {z y p : E} {W Y : Set E}

lemma Base.positive_contracts (hp : Base S p) (Y : Set E) :
    Contracts (positive S Y) p := by
  obtain ⟨a,ha,hsa,hpa⟩ := hp
  rintro x ⟨w,t,z,hw,ht,hs,hz,hx⟩ u hu hi
  refine ⟨fun s => (1-u)*a s + u*w s,u*t,z,?_,mul_pos hu (mem_Ioi.mp ht),?_,hz,?_⟩
  · intro s hm
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hi) (ha s hm))
      (mul_pos hu (hw s hm))
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hsa]
    linarith only [congrArg (u*·) hs]
  · rw [hpa,hx,smul_add,Finset.smul_sum,Finset.smul_sum]
    simp only [add_smul, ← smul_smul, Finset.sum_add_distrib, add_assoc]

lemma pair_slice (pair : normal S = {z,y}) (ne : z ≠ y) :
    normal S ∩ ball z (dist z y) = {z} := by
  ext a
  rw [pair]
  simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,mem_ball]
  constructor
  · rintro ⟨eq|eq,h⟩
    · exact eq
    · rw [eq,dist_comm y] at h
      exact False.elim (lt_irrefl _ h)
  · rintro rfl
    exact ⟨Or.inl rfl,by rw [dist_self]; exact dist_pos.mpr ne⟩

lemma positive_disjoint (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hz : z ∈ normal S) (hy : y ∈ normal S) (ne : z ≠ y) :
    Disjoint (positive S {z}) (positive S {y}) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨a,ha,ea⟩ := (positive_iff (singleton_subset_iff.mpr hz)).mp hx
  obtain ⟨b,hb,eb⟩ := (positive_iff (singleton_subset_iff.mpr hy)).mp hx'
  obtain rfl := mem_singleton_iff.mp ha
  obtain rfl := mem_singleton_iff.mp hb
  exact ne ((ea.tip_eq hS hX).symm.trans (eb.tip_eq hS hX))

lemma pair_positive (pair : normal S = {z,y}) :
    positive S (normal S) = positive S {z} ∪ positive S {y} := by
  rw [pair]
  ext x
  constructor
  · rintro ⟨w,t,a,hp,ht,hs,ha,hx⟩
    rcases mem_insert_iff.mp ha with h|h
    · exact Or.inl ⟨w,t,a,hp,ht,hs,h,hx⟩
    · exact Or.inr ⟨w,t,a,hp,ht,hs,h,hx⟩
  · rintro (h|h)
    · exact positive_mono (singleton_subset_iff.mpr (mem_insert z _)) h
    · exact positive_mono (subset_insert _ _) h

def pyramid (S : Finset E) (z : E) : ℝ :=
  volume.real (positive S {z}) - 12 * (∑ p ∈ S, angleAt (positive S {z}) p) +
    (1/3)*(∑ e ∈ Physical.edges S, Physical.edgeWeight e * angleAt (positive S {z}) (mid e))

variable (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
  (h4 : S.card = 4) (hz : z ∈ normal S)
include hS hX h4 hz

theorem four_window_double (hW : Invariant S W) (mW : MeasurableSet W) :
    volume.real (full S ∩ W) = 2 * volume.real (positive S {z} ∩ W) := by
  obtain ⟨y,ne,pair⟩ := four_normal_pair hS hX h4 hz
  have other : normal S = {y,z} := pair.trans (Set.pair_comm _ _)
  have hy : y ∈ normal S := by rw [other]; simp
  have eql := slice_volume hS hX hW mW hz hy (dist z y)
  rw [pair_slice pair ne,dist_comm, pair_slice other ne.symm] at eql
  have d : Disjoint (positive S {z} ∩ W) (positive S {y} ∩ W) :=
    (positive_disjoint hS hX hz hy ne).mono inter_subset_left inter_subset_left
  have f (a : E) (ha : a ∈ normal S) : volume (positive S {a} ∩ W) ≠ ∞ := by
    refine measure_ne_top_of_subset ?_ (full_finite hS hX)
    rw [full,mixed_eq]
    exact inter_subset_left.trans
      ((positive_mono (singleton_subset_iff.mpr ha)).trans subset_union_right)
  have ae : (full S ∩ W : Set E) =ᵐ[volume] (positive S (normal S) ∩ W : Set E) :=
    ae_eq_set_inter (mixed_ae_positive hS hX ⟨z,hz⟩ _) (ae_eq_refl W)
  rw [measureReal_congr ae, pair_positive pair,union_inter_distrib_right,
    measureReal_union d ((positive_measurable _ isClosed_singleton).inter mW)
      (f z hz) (f y hy), two_mul]
  exact congrArg (_ + ·) (congrArg ENNReal.toReal eql.symm)

theorem four_volume_double :
    volume.real (full S) = 2 * volume.real (positive S {z}) := by
  simpa using four_window_double hS hX h4 hz (invariant_univ _) MeasurableSet.univ

theorem four_angle_double (hp : Base S p) :
    angle S p = 2 * angleAt (positive S {z}) p := by
  apply tendsto_nhds_unique hp.full_limit
  refine ((aperture_limit (hp.positive_contracts {z})).const_mul 2).congr'
    (Eventually.of_forall fun n => ?_)
  simp only [aperture]
  rw [four_window_double hS hX h4 hz (invariant_at hp.fixed _) measurableSet_closedBall,
    mul_div_assoc]

theorem four_double : fullScore S = 2 * pyramid S z := by
  have v : (∑ p ∈ S, angle S p) = 2 * ∑ p ∈ S, angleAt (positive S {z}) p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hp => four_angle_double hS hX h4 hz (base_site hp)
  have e : (∑ d ∈ Physical.edges S, Physical.edgeWeight d * angle S (mid d)) =
      2 * ∑ d ∈ Physical.edges S, Physical.edgeWeight d * angleAt (positive S {z}) (mid d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [four_angle_double hS hX h4 hz (base_mid hd),mul_left_comm]
  rw [fullScore,pyramid,four_volume_double hS hX h4 hz,v,e]
  ring

end D4.Cell
