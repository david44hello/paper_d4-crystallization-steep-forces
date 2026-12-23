-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellPartition
public import D4Crystallization.LiCells.FourDouble

@[expose] public section

/-!
Strict five-site cells split at their interior circumcentre. A point
in a strict pyramid has a positive barycentric coordinate at every
site. The sites attaining the smallest scaled coordinate are exactly
the omitted ones.
Paper: the split of a strict cell at its circumcenter, `signs:high` (`signs:split`, `signs:minimal`).
-/
noncomputable section
namespace D4.Cell.Flag
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace

structure Fan (S : Finset E) (c : E) (r : ℝ) (w : E → ℝ) : Prop where
  size : S.card = 5
  pack : (S : Set E).Pairwise fun i j => 2 ≤ dist i j
  centre : Centre S c r
  pos : ∀ p ∈ S, 0 < w p
  mass : ∑ p ∈ S, w p = 1
  value : ∑ p ∈ S, w p • p = c

variable {S T U : Finset E} {x c : E} {r : ℝ} {w : E → ℝ}

theorem fan_of (n : S.card = 5) (pack : (S : Set E).Pairwise fun i j => 2 ≤ dist i j)
    (h : Centre S c r) : ∃ w, Fan S c r w := by
  obtain ⟨w,p,m,v⟩ := h.interior
  exact ⟨w,n,pack,h,p,m,v.symm⟩

variable (h : Fan S c r w)

include h in
theorem Fan.legal : Cell.legal S S :=
  ⟨Finset.Subset.refl _,card_pos.mp (by rw [h.size]; decide),c,r,h.centre.small,h.centre.eqdist⟩

include h in
theorem Fan.representation (sub : T ⊆ S) (hx : x ∈ positive T {c}) :
    ∃ (a : E → ℝ) (t : ℝ), 0 < t ∧ ∑ p ∈ S, a p = 1 ∧ ∑ p ∈ S, a p • p = x ∧
      ∀ p ∈ S, t*w p ≤ a p ∧ (p ∈ T ↔ t*w p < a p) := by
  obtain ⟨v,t,z,hv,ht,hs,hz,eq⟩ := hx
  have ez : z = c := hz
  subst z
  let f (p : E) := if p ∈ T then v p else 0
  have a : ∑ p ∈ S, f p = ∑ p ∈ T, v p := by
    rw [← sum_subset sub (show ∀ p ∈ S, p ∉ T → f p = 0 from by
      intro p _ hp; simp [f,hp])]
    exact sum_congr rfl fun _ hp => if_pos hp
  have b : ∑ p ∈ S, f p • p = ∑ p ∈ T, v p • p := by
    rw [← sum_subset sub (show ∀ p ∈ S, p ∉ T → f p • p = 0 from by
      intro p _ hp; simp [f,hp])]
    exact sum_congr rfl fun p hp => by simp [f,hp]
  refine ⟨fun p => f p + t*w p,t,ht,?_,?_,?_⟩
  · simpa only [sum_add_distrib,← mul_sum,h.mass,mul_one,a] using hs
  · simp only [add_smul,mul_smul,sum_add_distrib,← smul_sum,h.value,b,eq]
  · intro p _
    by_cases hp : p ∈ T
    · simp [f,hp,(hv p hp).le,hv p hp]
    simp [f,hp]

include h in
theorem Fan.subset (sub : T ⊆ S) : positive T {c} ⊆ full S := by
  intro x hx
  obtain ⟨a,t,ht,m,v,b⟩ := h.representation sub hx
  exact ⟨a,0,c,fun p hp => (mul_pos ht (h.pos p hp)).trans_le (b p hp).1,
    le_rfl,by rw [m,add_zero],by simp,by rw [zero_smul,add_zero,v]⟩

include h in
theorem Fan.disjoint (t : T ∈ S.powersetCard 4) (u : U ∈ S.powersetCard 4)
    (ne : T ≠ U) : Disjoint (positive T {c}) (positive U {c}) := by
  obtain ⟨st,nt⟩ := mem_powersetCard.mp t
  obtain ⟨su,nu⟩ := mem_powersetCard.mp u
  apply Set.disjoint_left.mpr
  intro x xt xu
  obtain ⟨a,y,_,am,av,ah⟩ := h.representation st xt
  obtain ⟨b,z,_,bm,bv,bh⟩ := h.representation su xu
  have eq := (h.legal.indep h.pack).eq_of_sum_eq_sum_subtype (am.trans bm.symm) (av.trans bv.symm)
  apply ne
  rcases le_total y z with yz|zy
  · apply Eq.symm
    apply eq_of_subset_of_card_le _ (by rw [nt,nu])
    intro p hp
    have m := su hp
    apply (ah p m).2.mpr
    rw [eq p m]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right yz (h.pos p m).le) ((bh p m).2.mp hp)
  apply eq_of_subset_of_card_le _ (by rw [nt,nu])
  intro p hp
  have m := st hp
  apply (bh p m).2.mpr
  rw [← eq p m]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right zy (h.pos p m).le) ((ah p m).2.mp hp)

end D4.Cell.Flag
