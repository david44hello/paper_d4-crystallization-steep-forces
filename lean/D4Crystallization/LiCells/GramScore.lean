-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.GramInverse
public import D4Crystallization.LiCells.LabelledScore

@[expose] public section

/-!
# The angular part of the simplex and pyramid score

For a pyramid the last site is the apex and has no vertex charge or
incident credit. The four-centre score doubles the labelled result.
All dihedrals, edge weights and multiplicities are computed from squared
distances. The simplex volume and the apex angle are kept separate.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/

noncomputable section
namespace D4.Cell.Gram
open SphereGram Deformation MeasureTheory Real
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

def cost (D : I → I → ℝ) (d : Finset I) : ℝ :=
  (∑ i ∈ d, ∑ j ∈ d.erase i, Physical.weight √(D i j)) / 2

def edgeCredit (D : I → I → ℝ) (g : J → J → ℝ) (e : I → J) (d : Finset I) : ℝ :=
  cost D d * (theta g (Finset.univ \ d.image e) - π)

def angular (D : I → I → ℝ) (g : J → J → ℝ) (e : I → J) : ℝ :=
  12 - (3 / π) * theta g Finset.univ +
    (∑ d ∈ Finset.univ.powersetCard 2, edgeCredit D g e d) / (12*π)

omit [Fintype I] in
lemma cost_pair (v : I → E) {i j : I} (ne : i ≠ j) :
    cost (squareData v) {i,j} = Physical.weight (dist (v i) (v j)) := by
  simp [cost,squareData,ne,ne.symm,sqrt_sq dist_nonneg,dist_comm (v j) (v i)]

lemma edge_credit (B : AffineBasis J ℝ E) (n : Fintype.card J = 5)
    {v : I → E} (hv : Function.Injective v) {e : I → J} (he : ∀ i, v i = B (e i))
    (d : Finset I) (hd : d.card = 2) :
    pairTerm v (openSimplex B) d =
      edgeCredit (squareData v) (dual B) e d / (4*π) := by
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp hd
  have ne' : e i ≠ e j := fun h => hv.ne ne ((he i).trans ((congrArg B h).trans (he j).symm))
  have eq : Finset.univ \ ({i,j} : Finset I).image e =
      (Finset.univ.erase (e i)).erase (e j) := by
    ext k
    simp [and_comm]
  rw [pairTerm_pair hv _ ne,edgeCredit,cost_pair v ne,eq,he i,he j,gram_edge B n ne',mul_div_assoc]

theorem edge_credit_sum (B : AffineBasis J ℝ E) (n : Fintype.card J = 5)
    {v : I → E} (hv : Function.Injective v) {e : I → J} (he : ∀ i, v i = B (e i)) :
    (∑ d ∈ Finset.univ.powersetCard 2, pairTerm v (openSimplex B) d) =
      (∑ d ∈ Finset.univ.powersetCard 2, edgeCredit (squareData v) (dual B) e d) / (4*π) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun d hd =>
    edge_credit B n hv he d (Finset.mem_powersetCard.mp hd).2

variable {v : I → E} {w : Option I → E}

theorem pyramid_score (n : Fintype.card I = 4) (h : CellOK v)
    {z : E} (hz : z ∈ normal (points v)) :
    pyramid (points v) z =
      volume.real (openSimplex (adjoin v z)) +
      angular (squareData v) (border (SphereGram.cap (squareData v))⁻¹) some +
      12 * angleAt (openSimplex (adjoin v z)) z := by
  have m : Fintype.card (Option I) = 5 := by simp [n]
  let B := frame m (pyramid_independent h.sep h.ok hz)
  rw [← labelled_pyramid,pyramid_body h.sep.inj,labelled_index h.sep.inj]
  have ea := gram_vertex B m
  have eb := edge_credit_sum B m (e := some) h.sep.inj (fun _ => rfl)
  have eq : dual B = border (SphereGram.cap (squareData v))⁻¹ := by
    rw [dual_eq,← pyramid_matrix hz]
    rfl
  rw [eq] at ea eb
  rw [Fintype.sum_option] at ea
  have sa : (∑ i : I, angleAt (openSimplex B) (v i)) =
      theta (border (SphereGram.cap (squareData v))⁻¹) Finset.univ / (4*π) - 1 -
      angleAt (openSimplex B) z := eq_sub_of_add_eq' ea
  change volume.real (openSimplex B) - 12 * (∑ i, angleAt (openSimplex B) (v i)) +
    (1/3) * (∑ d ∈ Finset.univ.powersetCard 2, pairTerm v (openSimplex B) d) =
    volume.real (openSimplex B) + angular (squareData v) (border (SphereGram.cap (squareData v))⁻¹) some +
      12 * angleAt (openSimplex B) z
  rw [sa,eb,angular]
  ring

theorem four_score (n : Fintype.card I = 4) (h : CellOK v)
    {z : E} (hz : z ∈ normal (points v)) :
    score (squareData v) = 2 * (volume.real (openSimplex (adjoin v z)) +
      angular (squareData v) (border (SphereGram.cap (squareData v))⁻¹) some +
      12 * angleAt (openSimplex (adjoin v z)) z) := by
  rw [score_data,four_double h.ok h.sep.packed ((points_card h.sep).trans n) hz,pyramid_score n h hz]

end D4.Cell.Gram
