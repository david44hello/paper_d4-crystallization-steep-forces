-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellObtuse

@[expose] public section

/-! Labelled point sets. A labelling `v : I → E` gives the finite set
`points v`. `Separated v` says that distinct labels are at distance at
least 2, and `squareData v` is the table of squared distances. Four-site
cells are handled through these tables.
Paper: simplex facts used for the score `eq:score` and the splits of `signs:split`.
-/

noncomputable section
namespace D4.Cell

section
variable {I : Type*} [Fintype I]

open scoped Classical in
def points (v : I → E) : Finset E := Finset.univ.image v

theorem mem_points {v : I → E} {p : E} : p ∈ points v ↔ ∃ i, v i = p := by
  classical
  simp [points]

end

section
open Filter Set
open scoped Classical Topology
variable {I : Type*} [Fintype I] {v : I → E}

def Separated (v : I → E) : Prop := ∀ i j, i ≠ j → 2 ≤ dist (v i) (v j)

omit [Fintype I] in
theorem Separated.inj (s : Separated v) : Function.Injective v := by
  intro i j eq
  by_contra n
  have h := s i j n
  rw [eq,dist_self] at h
  norm_num at h

theorem Separated.packed (s : Separated v) :
    ((points v) : Set E).Pairwise fun p q => 2 ≤ dist p q := by
  intro p hp q hq ne
  obtain ⟨i,rfl⟩ := mem_points.mp hp
  obtain ⟨j,rfl⟩ := mem_points.mp hq
  exact s i j (ne_of_apply_ne v ne)

lemma points_card (s : Separated v) : (points v).card = Fintype.card I := by
  rw [points,Finset.card_image_of_injective _ s.inj,Finset.card_univ]

lemma independent_points (s : Separated v) (h : legal (points v) (points v)) :
    AffineIndependent ℝ v := by
  let f : I ↪ (points v) := ⟨fun i => ⟨v i,mem_points.mpr ⟨i,rfl⟩⟩,fun _ _ he =>
    s.inj (congrArg Subtype.val he)⟩
  exact (h.indep s.packed).comp_embedding f

def frame (m : Fintype.card I = 5) (hi : AffineIndependent ℝ v) : AffineBasis I ℝ E :=
  ⟨v,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [m,E])⟩

end

namespace SphereGram
open scoped Classical

def squareData {I : Type*} (v : I → E) (i j : I) := dist (v i) (v j)^2

end SphereGram

end D4.Cell
