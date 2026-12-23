-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FanPartition
public import D4Crystallization.LiCells.SectorAccount

@[expose] public section

/-!
The wedge opposite a site is separated from that site by at least
the circumradius. This gives exact vertex transfer without a limit
across the omitted facet.
Paper: the split of a strict cell at its circumcenter, `signs:high` (`signs:split`, `signs:minimal`).
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Filter Metric Real
open scoped Classical RealInnerProductSpace Topology

variable {S T e : Finset E} {x p c : E} {r : ℝ} {w : E → ℝ} (h : Fan S c r w)
include h

theorem Fan.radius : 8/5 ≤ r^2 ∧ r^2 < 2 := by
  have row (p) (hp : p ∈ S) : (∑ q ∈ S, ⟪p-c,q-c⟫) ≤ 5*r^2-8 := by
    have bd : (∑ q ∈ S.erase p, ⟪p-c,q-c⟫) ≤ ∑ _q ∈ S.erase p, (r^2 - 2) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨n,m⟩ := Finset.mem_erase.mp hq
      have t := dist_inner c p q
      rw [h.centre.eqdist _ hp,h.centre.eqdist _ m] at t
      nlinarith [h.pack hp m n.symm]
    rw [Finset.sum_const,Finset.card_erase_of_mem hp,h.size,nsmul_eq_mul] at bd
    rw [← Finset.sum_erase_add _ (fun q => ⟪p-c,q-c⟫) hp,real_inner_self_eq_norm_sq,
      ← dist_eq_norm,dist_comm p c,h.centre.eqdist _ hp]
    norm_num at bd
    linarith
  constructor
  · have a := Finset.sum_le_sum row
    rw [Finset.sum_const,h.size,nsmul_eq_mul] at a
    simp only [← inner_sum,← sum_inner,real_inner_self_eq_norm_sq] at a
    norm_num at a
    nlinarith [sq_nonneg ‖∑ p ∈ S, (p-c)‖]
  have k := pow_lt_pow_left₀ h.centre.small h.centre.nonneg (by decide : 2 ≠ 0)
  rwa [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at k

theorem Fan.avoid (sub : T ⊆ S) (hp : p ∈ S) (out : p ∉ T)
    (hx : x ∈ positive T {c}) : r ≤ dist x p := by
  obtain ⟨u,t,z,hu,ht,hs,hz,v⟩ := hx
  have ez : z = c := hz
  subst z
  have e : Mix T x u t c := ⟨hu,le_of_lt ht,hs,v⟩
  have a : ⟪x-c,p-c⟫ ≤ 0 := by
    rw [← e.translated,sum_inner]
    apply Finset.sum_nonpos
    intro q hq
    rw [real_inner_smul_left]
    have n : q ≠ p := fun eq => out (eq ▸ hq)
    exact mul_nonpos_of_nonneg_of_nonpos (hu _ hq).le
      (obtuse ((h.centre.eqdist q (sub hq)).trans_lt h.centre.small)
        ((h.centre.eqdist p hp).trans_lt h.centre.small) (h.pack (sub hq) hp n)).le
  have b := dist_inner c x p
  rw [h.centre.eqdist p hp] at b
  nlinarith [sq_nonneg (dist c x),dist_nonneg (x := x) (y := p)]

theorem Fan.apertures (p : E) (a : ℝ) :
    aperture (full S) p a = ∑ T ∈ S.powersetCard 4, aperture (positive T {c}) p a := by
  simp only [aperture,← Finset.sum_div,h.measure measurableSet_closedBall]

theorem Fan.vertex (hp : p ∈ S) :
    angle S p = ∑ T ∈ S.powersetCard 4, if p ∈ T then angleAt (positive T {c}) p else 0 := by
  apply tendsto_nhds_unique (base_site hp).full_limit
  simp_rw [h.apertures]
  apply tendsto_finsetSum
  intro T ht
  by_cases m : p ∈ T
  · rw [if_pos m]
    exact aperture_limit ((base_site m).positive_contracts _)
  rw [if_neg m]
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun n => ?_
  have dis : positive T {c} ∩ closedBall p (sampleRadius n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,hb⟩
    have a := h.avoid (Finset.mem_powersetCard.mp ht).1 hp m hx
    have b : 1 ≤ r := by nlinarith [h.radius.1,h.centre.nonneg]
    exact (sample_lt n).not_ge (b.trans (a.trans (mem_closedBall.mp hb)))
  simp [aperture,dis]

theorem Fan.edge (he : e ∈ Physical.edges S) :
    (∑ T ∈ S.powersetCard 4,
      if e ∈ Physical.edges T then angleAt (positive T {c}) (mid e) else 0)
      ≤ angle S (mid e) := by
  let I := (S.powersetCard 4).filter fun T => e ∈ Physical.edges T
  rw [← Finset.sum_filter]
  have lim : Tendsto (fun n => ∑ T ∈ I, aperture (positive T {c}) (mid e) (sampleRadius n))
      atTop (𝓝 (∑ T ∈ I, angleAt (positive T {c}) (mid e))) := by
    apply tendsto_finsetSum
    intro T ht
    exact aperture_limit ((base_mid (Finset.mem_filter.mp ht).2).positive_contracts _)
  refine le_of_tendsto_of_tendsto lim (base_mid he).full_limit (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [h.apertures]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun T _ _ => aperture_nonneg _ _ _)

end D4.Cell.Flag
