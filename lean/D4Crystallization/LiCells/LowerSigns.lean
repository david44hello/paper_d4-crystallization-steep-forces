-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerVertex
public import D4Crystallization.LiCells.LowerMiddle

@[expose] public section

/-!
Unconditional lower physical signs. All volume and angle terms use the strict
mixed cells, with each unordered credit counted once.
Paper: the signs for one to three sites, `signs:low`.
-/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower
open scoped Classical

variable {S : Finset E} {p q u c : E} {h r : ℝ}
namespace Triangle
variable (T : Triangle S p q u c r)
include T

theorem edge : ({p,q} : Finset E) ∈ Physical.edges S := by
  obtain ⟨f⟩ := T.sideFrame (show dist p q = 2*(dist p q/2) by ring)
  exact Physical.pair_edge T.left T.right T.pq f.short

theorem different : ({p,q} : Finset E) ≠ {q,u} := by
  intro h
  have k : p ∈ ({q,u} : Finset E) := by rw [← h]; simp
  simp [T.pq,T.pu] at k

theorem allEdges : Physical.edges S = {{p,q},{q,u},{u,p}} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact T.edge
    · exact T.next.edge
    exact T.next.next.edge
  · have e : S.card = 3 := Finset.card_eq_three.mpr ⟨p,q,u,T.pq,T.pu,T.qu,T.sites⟩
    have d : ({{p,q},{q,u},{u,p}} : Finset (Finset E)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_,_,_,T.different,T.next.next.different.symm,
        T.next.different,rfl⟩
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_powersetCard,e,d]
    decide

theorem sumEdge (w : Finset E → ℝ) :
    ∑ e ∈ Physical.edges S, w e = w {p,q} + (w {q,u} + w {u,p}) := by
  rw [T.allEdges,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
  · simpa using T.next.different
  simp [T.different,T.next.next.different.symm]

end Triangle

namespace WedgeFrame
variable (f : WedgeFrame S p q u c h r)
include f

theorem payBound : credit h * (wedgeMiddle (tilt h r) / (π^2/2)) ≤
    Physical.edgeWeight {p,q} * angle S (mid {p,q}) := by
  rw [← f.e.pay]
  exact mul_le_mul_of_nonneg_left f.midBound (Physical.posWeight S _ f.T.edge).le

theorem scorePart :
    0 < wedgeVolume h (footHeight h r) r -
      12*(2*(wedgeVertex (tilt h r) (slope h r) / (π^2/2))) +
      credit h*(wedgeMiddle (tilt h r)/(π^2/2))/3 := by
  have e := wedgePositive f.e.lo f.gap f.T.centre.small
  rw [← wedgeIdentity f.e.lo f.gap f.T.centre.small] at e
  exact e

theorem positive {i j : ℝ} (g : WedgeFrame S q u p c i r) (k : WedgeFrame S u p q c j r)
    (finit : volume (full S) ≠ ⊤) : 0 < fullScore S := by
  rw [fullScore,f.T.sum,f.T.sumEdge]
  linarith only [f.bodyBound g k finit, f.vertexBound k,g.vertexBound f,k.vertexBound g,
    f.payBound,g.payBound,k.payBound,f.scorePart,g.scorePart,k.scorePart]

end WedgeFrame

theorem threeSitePositive (hp : (S : Set E).Pairwise (fun p q => 2 ≤ dist p q))
    (hl : legal S S) (hc : S.card = 3) : 0 < fullScore S := by
  obtain ⟨p,q,u,pq,pu,qu,h⟩ := Finset.card_eq_three.mp hc
  obtain ⟨c,r,hr⟩ := hl.centre hp
  have T : Triangle S p q u c r := ⟨h,pq,pu,qu,hp,hr⟩
  obtain ⟨f⟩ := WedgeFrame.make T (show dist p q = 2*(dist p q/2) by ring)
  obtain ⟨g⟩ := WedgeFrame.make T.next (show dist q u = 2*(dist q u/2) by ring)
  obtain ⟨k⟩ := WedgeFrame.make T.next.next (show dist u p = 2*(dist u p/2) by ring)
  exact f.positive g k (full_finite hl hp)

theorem lowerPositive (hp : (S : Set E).Pairwise (fun p q => 2 ≤ dist p q))
    (hl : legal S S) (hc : S.card ≤ 3) : 0 < fullScore S := by
  have pos := Finset.card_pos.mpr hl.2.1
  rcases show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega with a|a|a
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp a
    exact singleSitePositive p
  · obtain ⟨p,q,ne,rfl⟩ := Finset.card_eq_two.mp a
    exact twoSitePositive ne hp hl
  exact threeSitePositive hp hl a

theorem lowerSigns (hp : (S : Set E).Pairwise (fun p q => 2 ≤ dist p q))
    (hl : legal S S) (hc : S.card ≤ 3) : 0 ≤ fullScore S :=
  (lowerPositive hp hl hc).le

/-- The two obligations for the higher levels in the original score convention. -/
def signsOn (n : ℕ) : Prop := ∀ S : Finset E,
  (S : Set E).Pairwise (fun p q => 2 ≤ dist p q) → legal S S → S.card = n → 0 ≤ fullScore S

theorem fullSignsOfFourFive (four : signsOn 4) (five : signsOn 5) : FullSigns := by
  intro S hp hl
  have b := hl.card_le hp
  rcases show S.card ≤ 3 ∨ S.card = 4 ∨ S.card = 5 by omega with l|f|g
  · exact lowerSigns hp hl l
  · exact four S hp hl f
  exact five S hp hl g

end D4.Cell
