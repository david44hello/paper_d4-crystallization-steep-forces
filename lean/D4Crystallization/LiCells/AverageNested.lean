-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AverageTransfer
public import D4Crystallization.LiCells.AverageSum

@[expose] public section

/-! Apply the pointwise comparison twice. At the first stage the
triangle radius is fixed, at the second only the tetrahedron radius
and apex level are fixed. This lets the two correction terms cancel
in sequence, even when their coefficients vary between faces.
Paper: the averaging step and the nested bound, `signs:step` and `signs:nested`.
-/
noncomputable section
namespace D4.Cell.Flag
open scoped Classical
open Finset
set_option maxHeartbeats 1200000

variable {S : Finset E} (C : Flag.Chain S) {i j : E} {d : ℝ}

include C in
theorem triangle_size (hi : i ∈ S) : (S.erase i).card = 3 := by
  rw [card_erase_of_mem hi,C.size]

include C in
theorem edge_size (hi : i ∈ S) (hj : j ∈ S.erase i) :
    ((S.erase i).erase j).card = 2 := by
  rw [card_erase_of_mem hj,triangle_size C hi]

theorem triangle_centre (hi : i ∈ S) :
    Centre (S.erase i) (C.c (S.erase i)) (C.r (S.erase i)) :=
  C.centre _ (erase_subset _ _) (card_pos.mp (by rw [triangle_size C hi]; decide))

theorem edge_centre (hi : i ∈ S) (hj : j ∈ S.erase i) :
    Centre ((S.erase i).erase j) (C.c ((S.erase i).erase j)) (C.r ((S.erase i).erase j)) :=
  C.centre _ ((erase_subset _ _).trans (erase_subset _ _))
    (card_pos.mp (by rw [edge_size C hi hj]; decide))

theorem fits (hi : i ∈ S) (hj : j ∈ S.erase i)
    (cd : C.r S ^ 2 < d) (top : d ≤ 2) (gap : C.r S ^ 2 * d ≤ 4*d-4) :
    Fits (C.r ((S.erase i).erase j)^2) (C.r (S.erase i)^2) (C.r S^2) d := by
  have pack := separated_sub C.packed (erase_subset i S)
  have a := edge_centre C hi hj
  have b := triangle_centre C hi
  have c := C.whole
  have p := moment_nonneg a (separated_sub pack (erase_subset j _))
  have q := moment_nonneg b pack
  have r := moment_nonneg c C.packed
  rw [moment,edge_size C hi hj] at p
  rw [moment,triangle_size C hi] at q
  rw [moment,C.size] at r
  push_cast at p q r
  have clo : 3/2 ≤ C.r S^2 := by linarith only [r]
  have dd := mul_le_mul_of_nonneg_right clo ((sq_nonneg _).trans cd.le)
  exact ⟨by linarith only [p], by linarith only [q], clo, by linarith only [gap,dd],
    gap_strict b a pack hj, gap_strict c b C.packed hi, cd, top,
    gap_bound b a pack hj,gap_bound c b C.packed hi,gap⟩

def level (d : ℝ) := -((2-d)*(5*d-8))/80
def rate (d : ℝ) := (3*d-4)/120

theorem stage (hi : i ∈ S) (L U : ℝ) (hl : 0 ≤ L)
    (bound : ∀ j ∈ S.erase i,
          let a := C.r ((S.erase i).erase j) ^ 2
          let b := C.r (S.erase i) ^ 2
          let c := C.r S ^ 2
          target a b c d + L * first a b + U * second a b c ≤ score a b c d) :
    level d + rate d * (surplus (S.erase i) + moment S (C.r S ^ 2)) +
      U*localTerm S i (C.r S ^ 2) (C.r (S.erase i)^2) ≤
    ∑ j ∈ S.erase i, bary (S.erase i) (C.c (S.erase i)) j *
      score (C.r ((S.erase i).erase j) ^ 2) (C.r (S.erase i) ^ 2) (C.r S ^ 2) d := by
  let P := level d + rate d * moment S (C.r S ^ 2) -
    U * (((S.card:ℝ)-2)*(2-C.r S ^ 2)*moment S (C.r S^2))
  let Q := rate d + U * offset (S.erase i) (C.r S ^ 2) (C.r (S.erase i)^2)
  apply le_trans _ (merge (triangle_centre C hi) (separated_sub C.packed (erase_subset i S))
    (by rw [triangle_size C hi]) (fun j => C.c ((S.erase i).erase j))
    (fun j => C.r ((S.erase i).erase j)) (fun _ hj => edge_centre C hi hj)
    P Q L hl (fun j => score (C.r ((S.erase i).erase j) ^ 2)
      (C.r (S.erase i) ^ 2) (C.r S ^ 2) d) ?_)
  · unfold P Q localTerm
    exact le_of_eq (by ring)
  · intro j hj
    apply le_trans _ (bound j hj)
    unfold P Q localTerm offset level rate target first second
    rw [surplus_two (edge_centre C hi hj) (edge_size C hi hj)]
    simp only [moment,C.size,triangle_size C hi,edge_size C hi hj]
    push_cast
    exact le_of_eq (by ring)

theorem nested_bound (cmp : Comparison) (ct : 0 ≤ contact)
    (cd : C.r S ^ 2 < d) (hi : d ≤ 2) (gap : C.r S ^ 2 * d ≤ 4*d-4) :
    compensation S d ≤ nested C d := by
  obtain ⟨L,U,hL,hU,H⟩ := cmp
  rw [show compensation S d = level d + rate d * surplus S by unfold compensation level rate; ring]
  refine merge C.whole C.packed (by rw [C.size]; decide)
    (fun i => C.c (S.erase i)) (fun i => C.r (S.erase i))
    (fun _ h => triangle_centre C h) _ _ (U (C.r S ^ 2) d) (hU _ _)
    (fun i => ∑ j ∈ S.erase i, bary (S.erase i) (C.c (S.erase i)) j *
      score (C.r ((S.erase i).erase j)^2) (C.r (S.erase i)^2) (C.r S^2) d) ?_
  intro i hx
  refine stage C hx (L (C.r (S.erase i)^2) (C.r S^2) d) _ (hL _ _ _) ?_
  intro j hj
  have eq := H _ _ _ _ (fits C hx hj cd hi gap)
  dsimp only
  linarith only [ct,eq]

theorem nested_two (cmp : Comparison) (ct : 0 ≤ contact) : 0 ≤ nested C 2 := by
  have h := small C.whole
  apply le_trans _ (nested_bound C cmp ct h le_rfl (by linarith only [h]))
  unfold compensation
  linarith only [surplus_nonneg C.packed]

end D4.Cell.Flag
