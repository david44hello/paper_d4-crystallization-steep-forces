-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AngleLimit
public import D4Crystallization.LiCells.SectorScale

@[expose] public section

/-!
# Full-cell angle transfer at every barycentre

Strict sectors contract about arbitrary nonnegative barycentres of the label.
These include boundary points, in particular each vertex and each edge midpoint.
Thus all angular conclusions follow from the same invariant-volume identity.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Filter Metric Set
open scoped Classical Topology ENNReal
variable {S X e : Finset E} {p : E} {Y : Set E}

def Base (S : Finset E) (p : E) : Prop :=
  ∃ a : E → ℝ, (∀ s ∈ S, 0 ≤ a s) ∧ (∑ s ∈ S, a s) = 1 ∧ p = ∑ s ∈ S, a s • s

theorem base_site (hp : p ∈ S) : Base S p := by
  refine ⟨fun s => if s = p then 1 else 0,fun s hs => by dsimp only; split <;> simp,?_,?_⟩
  · simp [hp]
  · simp [ite_smul,hp]

theorem base_mid (he : e ∈ Physical.edges S) : Base S (mid e) := by
  obtain ⟨hs,hc,_⟩ := Physical.mem_edges.mp he
  have hf : S.filter (fun x => x ∈ e) = e :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hs)
  refine ⟨fun s => if s ∈ e then 1/2 else 0,fun s _ => by dsimp only; split <;> norm_num,?_,?_⟩
  · rw [← Finset.sum_filter, hf]
    norm_num [hc]
  · simp only [ite_smul,zero_smul,← Finset.sum_filter,hf,Finset.smul_sum,mid]

theorem Base.fixed (hp : Base S p) (f : E ≃ᵃⁱ[ℝ] E) (hf : ∀ s ∈ S, f s = s) :
    f p = p := by
  obtain ⟨a,_,hs,hp⟩ := hp
  have e := congrArg f.linearIsometryEquiv (balanced hs hp)
  have es (s : E) : f.linearIsometryEquiv (s-p) = f s - f p := f.map_vsub _ _
  rw [_root_.map_sum, map_zero] at e
  simp_rw [_root_.map_smul, es] at e
  rw [Finset.sum_congr rfl (fun s hm => congrArg (fun u => a s • (u-f p)) (hf s hm))] at e
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul, ← hp] at e
  exact (sub_eq_zero.mp e).symm

theorem Base.contracts (hp : Base S p) (Y : Set E) : Contracts (mixed S Y) p := by
  obtain ⟨a,ha,hsa,hpa⟩ := hp
  rintro x ⟨w,t,z,hw,ht,hs,hz,hx⟩ u hu hi
  refine ⟨fun s => (1-u)*a s + u*w s,u*t,z,?_,mul_nonneg hu.le ht,?_,?_,?_⟩
  · intro s hm
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hi) (ha s hm))
      (mul_pos hu (hw s hm))
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hsa]
    linarith only [congrArg (u*·) hs]
  · intro ht'
    exact hz (pos_of_mul_pos_right ht' hu.le)
  · rw [hpa,hx,smul_add,Finset.smul_sum,Finset.smul_sum]
    simp only [add_smul, ← smul_smul, Finset.sum_add_distrib, add_assoc]

theorem Base.full_limit (hp : Base S p) :
    Tendsto (fun n => aperture (full S) p (sampleRadius n)) atTop (𝓝 (angle S p)) :=
  aperture_limit (hp.contracts (normal S))

variable (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
include hS hX

theorem mixed_angle (hY : Y ⊆ normal S) (mY : IsClosed Y) (hp : Base S p) :
    angleAt (mixed S Y) p = share S Y * angle S p := by
  apply tendsto_nhds_unique (aperture_limit (hp.contracts Y))
  refine (hp.full_limit.const_mul (share S Y)).congr' (Eventually.of_forall fun n => ?_)
  simp only [aperture]
  rw [mixed_scale hS hX hY mY (invariant_at hp.fixed _)
    measurableSet_closedBall,mul_div_assoc]

theorem sector_angle (hp : Base S p) :
    angleAt (sector X S) p = share S (visible X S) * angle S p :=
  mixed_angle hS hX (fun _ h => h.1) (visible_closed X S) hp

end D4.Cell
