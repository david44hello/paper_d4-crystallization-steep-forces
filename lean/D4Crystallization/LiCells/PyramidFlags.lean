-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SplitPair
public import D4Crystallization.LiCells.AverageNested

@[expose] public section

/-! Exact physical score of a strict pyramid. The apex may be a normal
endpoint or the centre of a strict cell on five sites.
Paper: the pyramid identity, `signs:pyramid`.
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Deformation Finset
open scoped Classical

namespace Split
variable {S A : Finset E} {c : E} {r : ℝ}

lemma average_step (fr : Spans A) (sub : S ⊆ A) (ctr : Centre S c r) (sz : 2 < S.card)
    (f : E → ℝ)
    (parts : ∀ i ∈ S, labelled (S.erase i) (stalled (replaceAt A i c)) =
      volume.real (stalled (replaceAt A i c)) * f i) :
    labelled S (stalled A) = volume.real (stalled A) * (∑ i ∈ S, bary S c i * f i) := by
  rw [labelled_children fr sub ctr sz,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [parts i hi,fr.volume sub ctr hi]
  ring

lemma centre_ne (C : Flag.Chain S) {p : E} (hp : p ∈ S) : C.c S ≠ p := by
  intro eq
  have z := C.whole.eqdist p hp
  rw [eq,dist_self] at z
  obtain ⟨q,hq,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p} : Finset E).card < S.card by rw [card_singleton,C.size]; decide)
  have k := C.whole.eqdist q hq
  rw [eq,← z] at k
  exact n (mem_singleton.mpr (dist_eq_zero.mp k).symm)

end Split
open D4.Cell.Flag.Split

theorem pyramid_eq (angles : AnglePair) {S : Finset E} (C : Flag.Chain S)
    {Z : E} {R : ℝ} (eqd : ∀ p ∈ S, dist Z p = R) (rise : C.r S < R) :
    pyramid S Z = volume.real (positive S {Z}) * nested C (R^2) := by
  obtain ⟨fr,body⟩ := pyramid_frame C eqd rise
  have base : S ⊆ insert Z S := subset_insert _ _
  have apex (p : E) (hp : p ∈ S) : Z ≠ p :=
    dist_ne_zero.mp ((eqd p hp).trans_ne (C.whole.nonneg.trans_lt rise).ne')
  rw [← labelled_pyramid,← body,nested]
  apply average_step fr base C.whole (by rw [C.size]; decide)
  intro i hi
  have fr1 := fr.child base C.whole hi
  have sub : S.erase i ⊆ replaceAt (insert Z S) i (C.c S) :=
    fun _ m => keep base m
  have tri := triangle_centre C hi
  apply average_step fr1 sub tri (by rw [triangle_size C hi]; decide)
  intro j hj
  have line := edge_centre C hi hj
  have hj' := (mem_erase.mp hj).2
  have fr2 := fr1.child sub tri hj
  have lt := gap_strict tri line (separated_sub C.packed (erase_subset i S)) hj
  apply pair_labelled angles fr2 _ (erase_subset _ _) (erase_subset _ _) (edge_size C hi hj)
    line tri C.whole eqd lt
  rw [replaceAt,replaceAt,erase_insert_of_ne (apex i hi),erase_insert_of_ne (centre_ne C hj'),
    erase_insert_of_ne (apex j hj')]

end D4.Cell.Flag
