-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FanApertures

@[expose] public section

/-!
Strict Level 5 decomposition for the physical score. Volume and vertex
charges are equalities. The edge term retains incident pieces only.
Paper: the split of a strict cell at its circumcenter, `signs:high` (`signs:split`, `signs:minimal`).
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory
open scoped Classical

variable {S T : Finset E} {c : E} {r : ℝ} {w : E → ℝ} (h : Fan S c r w)

include h in
theorem Fan.charges :
    (∑ p ∈ S, angle S p) =
    ∑ T ∈ S.powersetCard 4, ∑ p ∈ T, angleAt (positive T {c}) p := by
  rw [Finset.sum_congr rfl (fun _ hp => h.vertex hp),Finset.sum_comm]
  refine Finset.sum_congr rfl fun T ht => ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp ht).1]

include h in
theorem Fan.credits :
    (∑ T ∈ S.powersetCard 4, ∑ e ∈ Physical.edges T,
      Physical.edgeWeight e * angleAt (positive T {c}) (mid e)) ≤
    ∑ e ∈ Physical.edges S, Physical.edgeWeight e * angle S (mid e) := by
  let f (e T : Finset E) := if e ∈ Physical.edges T then angleAt (positive T {c}) (mid e) else 0
  calc
    _ = ∑ e ∈ Physical.edges S, Physical.edgeWeight e * ∑ T ∈ S.powersetCard 4, f e T := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := Physical.edges S)]
      refine Finset.sum_congr rfl fun T ht => ?_
      have sub := edges_mono (Finset.mem_powersetCard.mp ht).1
      simp only [f,mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr sub]
    _ ≤ _ := Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left
      (h.edge he) (Physical.posWeight _ _ he).le

include h in
theorem Fan.score :
    (∑ T ∈ S.powersetCard 4, pyramid T c) ≤ fullScore S := by
  simp only [pyramid,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [← h.volume_eq,← h.charges,fullScore]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.credits (by norm_num))

include h in
theorem Fan.face (ht : T ∈ S.powersetCard 4) :
    T.card = 4 ∧ (T : Set E).Pairwise (fun i j => 2 ≤ dist i j) ∧ Cell.legal T T ∧
    (∀ p ∈ T, dist c p = r) ∧ (∀ d t, Centre T d t → t < r) := by
  obtain ⟨sub,n⟩ := Finset.mem_powersetCard.mp ht
  have a : T.Nonempty := Finset.card_pos.mp (by omega)
  have b : ∀ p ∈ T, dist c p = r := fun p hp => h.centre.eqdist p (sub hp)
  refine ⟨n,h.pack.mono sub,⟨Finset.Subset.refl _,a,c,r,h.centre.small,b⟩,b,?_⟩
  intro d t m
  have z := pyth m.mem m.eqdist b
  have e : 0 < dist d c := by
    apply dist_pos.mpr
    intro eq
    obtain ⟨p,hp,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show T.card < S.card by rw [h.size,n]; decide)
    have j := m.outside sub h.pack hp out
    obtain ⟨q,hq⟩ := a
    rw [eq,h.centre.eqdist _ hp] at j
    have k := m.eqdist q hq
    rw [eq,b _ hq] at k
    exact j.ne k.symm
  nlinarith [sq_pos_of_pos e,h.centre.nonneg]

end D4.Cell.Flag
