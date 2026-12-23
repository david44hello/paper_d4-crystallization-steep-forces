-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerEdges
public import D4Crystallization.LiCells.CellAngles
public import D4Crystallization.LiCells.PackingWindow
public import Mathlib.Tactic.Module

@[expose] public section

/-! Single-site physical score and the common tangent-ball estimate.
Paper: one and two sites, `cells:pair` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set
open scoped Classical

theorem angleLE (S : Finset E) (p : E) :
    angle S p ≤ 1 := by
  have h : volume.real (closedBall (0:E) 1) = π^2/2 := by
    rw [Window4.ballVolume 0 zero_le_one, one_pow, mul_one]
  apply (div_le_iff₀ (h.symm ▸ (show 0 < π^2/2 by positivity))).mpr
  rw [one_mul]
  exact measureReal_mono inter_subset_right (measure_closedBall_lt_top.ne)

theorem lowerSingleMem (p : E) :
    ball p (√2) ⊆ full {p} := by
  intro x hx
  have a : 0 < √(2:ℝ) := by positivity
  by_cases h : x=p
  · subst x
    exact ⟨fun _ => 1,0,p,by simp,le_rfl,by simp,by simp,by simp⟩
  let t := dist x p / √2
  have ht : 0 < t := div_pos (dist_pos.mpr h) a
  have ht' : t < 1 := (div_lt_one a).mpr (mem_ball.mp hx)
  let z := t⁻¹ • (x-p) + p
  refine ⟨fun _ => 1-t,t,z,fun _ _ => sub_pos.mpr ht',ht.le,by simp,?_,?_⟩
  · intro _ s hs
    obtain rfl := Finset.mem_singleton.mp hs
    rw [dist_eq_norm]
    unfold z
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      ← dist_eq_norm, inv_mul_eq_div, div_eq_iff ht.ne']
    dsimp [t]
    field_simp
  · simp only [Finset.sum_singleton, z, smul_add, smul_inv_smul₀ ht.ne']
    module

theorem lowerSingleBound (p : E) :
    volume (full {p}) ≠ ⊤ := by
  refine measure_ne_top_of_subset ?_ (show volume (closedBall p (√2)) ≠ ⊤ from measure_closedBall_lt_top.ne)
  rintro x ⟨w,t,z,hw,ht,hs,hz,hx⟩
  simp only [Finset.sum_singleton] at hs hx
  rcases ht.eq_or_lt with e|e
  · subst t
    simp at hs
    simp [hx,hs]
  · have ht' : t < 1 := by linarith [hw p (by simp)]
    have d := hz e p (by simp)
    have eq : x-p = t • (z-p) := by
      rw [hx, show w p = 1-t by linarith]
      module
    rw [mem_closedBall, dist_eq_norm, eq, norm_smul, Real.norm_of_nonneg ht,
      ← dist_eq_norm, d]
    exact mul_le_of_le_one_left (by positivity) ht'.le

theorem singleSitePositive (p : E) : 0 < fullScore {p} := by
  have vol : 2*π^2 ≤ volume.real (full {p}) := by
    have lo := measureReal_mono (lowerSingleMem p) (lowerSingleBound p)
    have h : volume.real (ball p (√2)) = 2*π^2 := by
      rw [measureReal_def, ← Measure.addHaar_closedBall_eq_addHaar_ball,
        ← measureReal_def, Window4.ballVolume p (sqrt_nonneg _)]
      rw [show (√(2:ℝ))^4 = 4 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt (by norm_num)]; norm_num]
      ring
    exact h ▸ lo
  have he : Physical.edges {p} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨sub,hc,_⟩ := Physical.mem_edges.mp he
    have h := Finset.card_le_card sub
    simp [hc] at h
  unfold fullScore
  rw [he, Finset.sum_empty, Finset.sum_singleton]
  linarith only [vol, angleLE {p} p, Lower.singlePositive]

end D4.Cell
