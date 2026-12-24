-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SplitBody
public import D4Crystallization.LiCells.AverageSum
public import D4Crystallization.LiCells.FanScore

@[expose] public section

/-! Passing between labelled point sets and ordered affine frames.
The first split of a full five-site cell uses the same volume lemma.
Paper: cells as unions of simplices, `signs:split` and `signs:double`.
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Deformation Finset
open scoped Classical

namespace Split
variable {A S : Finset E} {i c Z : E} {R r : ℝ}

theorem spans_of {I : Type*} [Fintype I] (n : Fintype.card I = 5) {v : I → E}
    (h : AffineIndependent ℝ v) : Spans (points v) := by
  let e := Fintype.equivOfCardEq (show Fintype.card I = Fintype.card Idx by simp [Idx,n])
  refine ⟨(frame n h).reindex e,?_⟩
  ext p
  rw [mem_points,mem_points]
  exact ⟨fun ⟨j,hj⟩ => ⟨e.symm j,hj⟩,fun ⟨j,hj⟩ =>
    ⟨e j,show v (e.symm (e j)) = p by rw [e.symm_apply_apply,hj]⟩⟩

theorem subtype_points (A : Finset E) : points (fun i : A => (i : E)) = A := by
  ext p
  rw [mem_points]
  exact ⟨fun ⟨i,e⟩ => e ▸ i.property,fun m => ⟨⟨p,m⟩,rfl⟩⟩

theorem Spans.card (fr : Spans A) : A.card = 5 := by
  obtain ⟨B,rfl⟩ := fr
  rw [points,card_image_of_injective _ B.ind.injective,card_univ]
  simp [Idx]

theorem Spans.ind (fr : Spans A) {v : Idx → E} (hv : points v = A) :
    AffineIndependent ℝ v := by
  have inj : Function.Injective v := by
    have e : (univ.image v).card = (univ : Finset Idx).card := by
      change (points v).card = _
      rw [hv,fr.card]
      simp [Idx]
    exact fun _ _ hab => card_image_iff.mp e (mem_univ _) (mem_univ _) hab
  obtain ⟨B,hB⟩ := fr
  have ex (i : Idx) : ∃ j, B j = v i := by
    rw [← mem_points,hB,← hv]
    exact mem_points.mpr ⟨i,rfl⟩
  choose f hf using ex
  have hf' : Function.Injective f := fun a b e =>
    inj ((hf a).symm.trans ((congrArg B e).trans (hf b)))
  have k : B ∘ (⟨f,hf'⟩ : Idx ↪ Idx) = v := funext hf
  exact k ▸ B.ind.comp_embedding ⟨f,hf'⟩

theorem Spans.child (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r) (hi : i ∈ S) :
    Spans (replaceAt A i c) := by
  obtain ⟨B,hB⟩ := fr
  exact (body_move hB sub ctr hi).1

theorem stalled_insert (hz : Z ∉ S) : stalled (insert Z S) = positive S {Z} := by
  ext x
  constructor
  · rintro ⟨w,t,z,hw,ht,hs,_,hx⟩
    obtain rfl : t = 0 := ht
    rw [sum_insert hz,add_zero,add_comm] at hs
    rw [sum_insert hz,zero_smul,add_zero,add_comm] at hx
    exact ⟨w,w Z,Z,fun p hp => hw p (mem_insert_of_mem hp),hw _ (mem_insert_self _ _),
      hs,rfl,hx⟩
  · rintro ⟨w,t,z,hw,ht,hs,hz',hx⟩
    obtain rfl : z = Z := hz'
    let f (p : E) := if p = z then t else w p
    have same (p : E) (hp : p ∈ S) : f p = w p :=
      if_neg (show p ≠ z from fun e => hz (e ▸ hp))
    refine ⟨f,0,0,?_,rfl,?_,Set.mem_univ _,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | m
      · simpa [f] using ht
      rw [same p m]
      exact hw _ m
    · rw [sum_insert hz,sum_congr rfl same,show f z = t from if_pos rfl,add_zero,add_comm]
      exact hs
    · rw [sum_insert hz,sum_congr rfl (fun p h => congrArg (· • p) (same p h)),
        show f z = t from if_pos rfl,zero_smul,add_zero,add_comm]
      exact hx

theorem pyramid_frame (C : Flag.Chain S) (eqd : ∀ p ∈ S, dist Z p = R)
    (rise : C.r S < R) : Spans (insert Z S) ∧ stalled (insert Z S) = positive S {Z} := by
  have out : Z ∉ affineSpan ℝ (S : Set E) := by
    intro mem
    have e := C.whole.unique mem eqd
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by rw [C.size]; decide)
    have k := C.whole.eqdist p hp
    rw [e,eqd p hp] at k
    exact rise.ne k.symm
  have leg : legal S S := ⟨Subset.refl _,card_pos.mp (by rw [C.size]; decide),C.c S,
    C.r S,C.whole.small,C.whole.eqdist⟩
  let v := fun i : S => (i : E)
  have h : AffineIndependent ℝ (adjoin v Z) := by
    refine AffineIndependent.affineIndependent_of_notMem_span (i := none) ?_ ?_
    · rw [← affineIndependent_equiv (someEquiv S)]
      exact leg.indep C.packed
    · have sub : adjoin v Z '' { j | j ≠ none } ⊆ (S : Set E) := by
        rintro _ ⟨_|i,hi,rfl⟩
        · exact False.elim (hi rfl)
        exact i.property
      exact fun m => out (affineSpan_mono ℝ sub m)
  have pts : points (adjoin v Z) = insert Z S := by
    ext p
    rw [mem_points,mem_insert]
    constructor
    · rintro ⟨_|i,rfl⟩
      · exact Or.inl rfl
      exact Or.inr i.property
    rintro (rfl|hp)
    · exact ⟨none,rfl⟩
    exact ⟨some ⟨p,hp⟩,rfl⟩
  refine ⟨?_,stalled_insert (fun m => out (mem_affineSpan ℝ m))⟩
  rw [← pts]
  exact spans_of (by simp [C.size]) h

end Split
open D4.Cell.Flag.Split

theorem face_volume {S : Finset E} {c : E} {r : ℝ} (n : S.card = 5)
    (pack : Separated S) (h : Centre S c r) {i : E} (hi : i ∈ S) :
    volume.real (positive (S.erase i) {c}) = bary S c i * volume.real (full S) := by
  obtain ⟨w,f⟩ := Flag.fan_of n pack h
  have fr : Spans S := by
    have q := spans_of (by simp [n]) (f.legal.indep pack)
    rwa [subtype_points] at q
  have out : c ∉ S.erase i := by
    intro m
    have z := h.eqdist c (mem_erase.mp m).2
    rw [dist_self] at z
    have k := f.radius.1
    rw [← z] at k
    norm_num at k
  have body : full S = stalled S := by
    rw [full,mixed_eq,f.legal.normal_empty pack n,Set.union_eq_self_of_subset_right]
    rintro _ ⟨_,_,_,_,_,_,m,_⟩
    exact False.elim m
  rw [← stalled_insert out,body]
  exact fr.volume (Subset.refl _) h hi

end D4.Cell.Flag
