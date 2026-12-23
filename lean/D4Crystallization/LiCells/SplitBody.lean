-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SplitMove
public import D4Crystallization.LiCells.AverageWeights

@[expose] public section

/-! Barycentric coordinates in the ambient frame. The charged face may
have fewer sites than the ambient simplex.
Paper: cells as unions of simplices, `signs:split` and `signs:double`.
-/
noncomputable section
namespace D4.Cell.Flag.Split
open MeasureTheory Deformation Finset
open scoped Classical

abbrev Idx := Option (Fin 4)
abbrev Basis4 := AffineBasis Idx ℝ E

def Spans (A : Finset E) := ∃ B : Basis4, points B = A

def replaceAt (A : Finset E) (p c : E) := insert c (A.erase p)

def coord (B : Basis4) (p : E) := B.coord (Function.invFun B p)

variable {B : Basis4} {A S : Finset E} {c p q x : E} {r : ℝ}

lemma coord_at (B : Basis4) (i : Idx) : coord B (B i) = B.coord i := by
  rw [coord,Function.leftInverse_invFun B.ind.injective i]

lemma coord_site (fr : points B = A) (hp : p ∈ A) (hq : q ∈ A) :
    coord B p q = if p = q then 1 else 0 := by
  subst A
  obtain ⟨i,rfl⟩ := mem_points.mp hp
  obtain ⟨j,rfl⟩ := mem_points.mp hq
  simp only [coord_at,AffineBasis.coord_apply,B.ind.injective.eq_iff]

lemma coord_centre (fr : points B = A) (sub : S ⊆ A) (ctr : Centre S c r)
    (hp : p ∈ A) :
    coord B p c = if p ∈ S then bary S c p else 0 := by
  obtain ⟨_,hm,hc⟩ := bary_spec ctr
  let f := coord B p
  have a : S.affineCombination ℝ id (bary S c) = c := by
    rw [affineCombination_eq_linear_combination _ _ _ hm]
    exact hc.symm
  have e := S.map_affineCombination id _ hm f
  rw [a,affineCombination_eq_linear_combination _ _ _ hm] at e
  rw [show coord B p c = _ from e]
  refine Eq.trans (sum_congr rfl (g:=fun i => if p = i then bary S c i else 0) ?_) ?_
  · intro i hi
    simp only [Function.comp_apply,id_eq,f,coord_site fr hp (sub hi),smul_eq_mul,mul_ite,
      mul_one,mul_zero]
  · rw [Finset.sum_ite_eq]

lemma mem_body (fr : points B = A) :
    x ∈ stalled A ↔ ∀ p ∈ A, 0 < coord B p x := by
  subst A
  rw [stalled_eq B.ind.injective,Gram.simplex_iff]
  constructor
  · exact fun h _ _ => h _
  · exact fun h i => coord_at B i ▸ h (B i) (mem_points.mpr ⟨i,rfl⟩)

lemma points_move (fr : points B = A) (hp : p ∈ A) (c : E) :
    points (move (coord B p) (c-p) ∘ B) = replaceAt A p c := by
  let g := move (coord B p) (c-p)
  have atp : g p = c := by
    change p + coord B p p • (c-p) = c
    rw [coord_site fr hp hp,if_pos rfl,one_smul,add_sub_cancel]
  have atq {q : E} (hq : q ∈ A) (ne : q ≠ p) : g q = q := by
    change q + coord B p q • (c-p) = q
    rw [coord_site fr hp hq,if_neg ne.symm,zero_smul,add_zero]
  subst A
  ext y
  rw [mem_points,replaceAt,mem_insert,mem_erase]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases e : B i = p
    · exact Or.inl (show g (B i) = c by rw [e,atp])
    have m : B i ∈ points B := mem_points.mpr ⟨i,rfl⟩
    right
    rw [Function.comp_apply,show move _ _ (B i) = B i from atq m e]
    exact ⟨e,m⟩
  · rintro (rfl | ⟨ne,m⟩)
    · obtain ⟨i,h⟩ := mem_points.mp hp
      exact ⟨i,(congrArg g h).trans atp⟩
    · obtain ⟨i,h⟩ := mem_points.mp m
      exact ⟨i,(congrArg g h).trans (atq m ne)⟩

lemma body_move (fr : points B = A) (sub : S ⊆ A) (ctr : Centre S c r)
    (hp : p ∈ S) :
    Spans (replaceAt A p c) ∧
    move (coord B p) (c-p) '' stalled A = stalled (replaceAt A p c) := by
  have hp' := sub hp
  have e : coord B p p = 1 := (coord_site fr hp' hp').trans (if_pos rfl)
  have v : 0 < coord B p c := by
    rw [coord_centre fr sub ctr hp',if_pos hp]
    exact (bary_spec ctr).1 p hp
  let g := move (coord B p) (c-p)
  have inj := B.ind.map' g (move_inj e v)
  have pts := points_move fr hp' c
  refine ⟨⟨frame (by simp [Idx]) inj,pts⟩,?_⟩
  rw [← pts,stalled_eq inj.injective,← fr,stalled_eq B.ind.injective]
  change g '' openSimplex B = openSimplex (g ∘ B)
  let L := g.linear.toContinuousLinearMap
  have t : ⇑g = shift (g 0) L := by
    funext x
    have h := g.linearMap_vsub x 0
    simp only [vsub_eq_sub,sub_zero] at h
    change g x = g 0 + g.linear x
    rw [h,add_sub_cancel]
  rw [t,image_simplex]

lemma Spans.volume (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r) (hp : p ∈ S) :
    volume.real (stalled (replaceAt A p c)) = bary S c p * volume.real (stalled A) := by
  obtain ⟨B,hB⟩ := fr
  rw [← (body_move hB sub ctr hp).2,move_image]
  have h := (coord B p).linearMap_vsub c p
  simp only [vsub_eq_sub,coord_site hB (sub hp) (sub hp),if_true,
    coord_centre hB sub ctr (sub hp),if_pos hp] at h
  rw [h,add_sub_cancel,abs_of_pos ((bary_spec ctr).1 p hp)]

end D4.Cell.Flag.Split
