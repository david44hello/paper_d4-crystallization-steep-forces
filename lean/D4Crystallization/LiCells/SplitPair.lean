-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SplitFrames
public import D4Crystallization.LiCells.SplitScore
public import D4Crystallization.LiCells.FlagPair
public import D4Crystallization.LiCells.LabelledScore

@[expose] public section

/-! A pair of endpoint flags as one labelled simplex. The old support
consists of the two sites and their common edge only.
Paper: cells as unions of simplices, `signs:split` and `signs:double`.
-/
noncomputable section
namespace D4.Cell.Flag.Split
open MeasureTheory Deformation Finset SphereGram
open scoped Classical

def pair (p q t u z : E) : Idx → E := adjoin ![p,q,t,u] z

lemma points_pair (p q t u z : E) :
    points (pair p q t u z) = insert t (insert u (insert z {p,q})) := by
  ext x
  rw [mem_points]
  constructor
  · rintro ⟨_|j,rfl⟩
    · simp [pair,adjoin]
    fin_cases j <;> simp [pair,adjoin]
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨some 2,rfl⟩
    · exact ⟨some 3,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some 0,rfl⟩
    · exact ⟨some 1,rfl⟩

variable {A S F L : Finset E} {m p q t u z : E} {a b c d : ℝ}

lemma pair_data (B : Basis4) (order : ⇑B = pair p q t u z)
    (hf : F ⊆ S) (hl : ({p,q} : Finset E) ⊆ F) (hL : Centre {p,q} m a)
    (hF : Centre F t b) (hS : Centre S u c) (eqd : ∀ x ∈ S, dist z x = d) :
    PairData B (a^2) (b^2) (c^2) (d^2) := by
  have hp : p ∈ F := hl (by simp)
  have hq : q ∈ F := hl (by simp)
  have tu := pyth hF.mem hF.eqdist (fun x hx => hS.eqdist _ (hf hx))
  have tz := pyth hF.mem hF.eqdist (fun x hx => eqd _ (hf hx))
  have uz := pyth hS.mem hS.eqdist eqd
  constructor <;> rw [squareData,order]
  · change dist p q ^ 2 = _
    rw [Flag.pair_radius hL]
    ring
  · change dist p t ^ 2 = _
    rw [dist_comm,hF.eqdist _ hp]
  · change dist p u ^ 2 = _
    rw [dist_comm,hS.eqdist _ (hf hp)]
  · change dist p z ^ 2 = _
    rw [dist_comm,eqd _ (hf hp)]
  · change dist q t ^ 2 = _
    rw [dist_comm,hF.eqdist _ hq]
  · change dist q u ^ 2 = _
    rw [dist_comm,hS.eqdist _ (hf hq)]
  · change dist q z ^ 2 = _
    rw [dist_comm,eqd _ (hf hq)]
  · exact eq_sub_of_add_eq' tu.symm
  · exact eq_sub_of_add_eq' tz.symm
  · exact eq_sub_of_add_eq' uz.symm

theorem pair_labelled (angles : AnglePair) (fr : Spans A)
    (vertices : A = insert t (insert u (insert z L))) (hf : F ⊆ S)
    (hl : L ⊆ F) (nl : L.card = 2) (hL : Centre L m a)
    (hF : Centre F t b) (hS : Centre S u c) (eqd : ∀ x ∈ S, dist z x = d)
    (lt : a^2 < b^2) :
    labelled L (stalled A) = volume.real (stalled A) * score (a^2) (b^2) (c^2) (d^2) := by
  obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp nl
  have pts := (points_pair p q t u z).trans vertices.symm
  let B : Basis4 := frame (by simp [Idx]) (fr.ind pts)
  have g := pair_data B (show ⇑B = pair p q t u z from rfl) hf hl hL hF hS eqd
  have body : stalled A = openSimplex B := by
    rw [← pts]
    exact stalled_eq B.ind.injective
  rw [labelled_pair ne,body]
  exact angles B _ _ _ _ g lt (small hL).le

end D4.Cell.Flag.Split
