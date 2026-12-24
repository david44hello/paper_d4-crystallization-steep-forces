-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FourSiteBound
public import D4Crystallization.LiCells.RegularAngles
public import D4Crystallization.LiCells.ScoreTables

@[expose] public section

/-! The regular contact tetrahedron. Its score is zero (`Contact.formula`).
The physical contact identity then determines the scalar value `contact`
at the common regular flag: each face of the regular base has zero excess,
so `contact = 0` once the pyramid identity holds.
Paper: the regular contact case, `cells:contact`.
-/
noncomputable section
namespace D4.Cell
open SphereGram Gram
open scoped Classical

namespace Contact

theorem formula : score4 D = 0 := by
  change 2 * (Real.sqrt (SphereGram.cap D).det / 24 + angular D B some +
    12 * phi (normalizeGram (SphereGram.cap D)⁻¹)) = 0
  have rt : Real.sqrt 16 = 4 := by
    rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  rw [determinant,rt,angular_eq,apex]
  norm_num

end Contact

end D4.Cell

namespace D4.Cell.Flag
open MeasureTheory Real Finset
open scoped Classical

def AtContact (S : Finset E) : Prop := ∀ i ∈ S, ∀ j ∈ S, excess i j = 0

lemma AtContact.face {S T : Finset E} (h : AtContact S) (sub : T ⊆ S) : AtContact T :=
  fun i hi j hj => h i (sub hi) j (sub hj)

lemma AtContact.moment_zero {S : Finset E} {c : E} {r : ℝ} (h : AtContact S)
    (g : Centre S c r) : moment S (r^2) = 0 := by
  rw [← moment_eq g]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [star,Finset.sum_eq_zero (fun j hj => h i hi j hj),mul_zero]

lemma AtContact.nested_contact {S : Finset E} (h : AtContact S) (C : Flag.Chain S) :
    nested C 2 = contact := by
  have sq₄ : C.r S ^ 2 = 3/2 := by
    have p := h.moment_zero C.whole
    rw [moment,C.size] at p
    push_cast at p
    linarith only [p]
  unfold nested
  trans ∑ i ∈ S, bary S (C.c S) i * contact
  · apply Finset.sum_congr rfl
    intro i hi
    apply congrArg (bary S (C.c S) i * ·)
    have ht := h.face (erase_subset i S)
    have sq₃ : C.r (S.erase i) ^ 2 = 4/3 := by
      have p := ht.moment_zero (triangle_centre C hi)
      rw [moment,triangle_size C hi] at p
      push_cast at p
      linarith only [p]
    trans ∑ j ∈ S.erase i, bary (S.erase i) (C.c (S.erase i)) j * contact
    · apply Finset.sum_congr rfl
      intro j hj
      have sq₂ : C.r ((S.erase i).erase j) ^ 2 = 1 := by
        have p := (ht.face (erase_subset j _)).moment_zero (edge_centre C hi hj)
        rw [moment,edge_size C hi hj] at p
        push_cast at p
        linarith only [p]
      rw [sq₂,sq₃,sq₄,contact]
    rw [← Finset.sum_mul,(bary_spec (triangle_centre C hi)).2.1,one_mul]
  rw [← Finset.sum_mul,(bary_spec C.whole).2.1,one_mul]

open SphereGram Deformation Gram

lemma all_contact {v : Fin 4 → E} (e : squareData v = Contact.D) :
    AtContact (points v) := by
  intro p hp q hq
  obtain ⟨i,rfl⟩ := mem_points.mp hp
  obtain ⟨j,rfl⟩ := mem_points.mp hq
  unfold excess
  split
  · rfl
  · rename_i ne
    have n : i ≠ j := fun h => ne (congrArg v h)
    have dist : dist (v i) (v j)^2 = 4 := by
      change squareData v i j = 4
      rw [e,Contact.D,Layout.matrix,if_neg n]
    rw [dist]
    norm_num

theorem contact_eq_zero_of_fan (fan : FanFour) : contact = 0 := by
  obtain ⟨v,e,hv,_⟩ := Contact.fits.bounded fourLayout.size
  have n := (points_card hv.sep).trans (Fintype.card_fin 4)
  obtain ⟨C⟩ := Flag.chain_of hv.ok hv.sep.packed n
  obtain ⟨Z,hZ⟩ := four_normal_exists hv.ok hv.sep.packed n
  have eq : fullScore (points v) = 0 := by
    rw [← score_data,data4 hv,e,Contact.formula]
  have vol : volume.real (positive (points v) {Z}) = 1/6 := by
    rw [pyramid_body hv.sep.inj,simplex_volume,pyramid_matrix hZ,e,Contact.determinant,
      show √(16:ℝ) = 4 by rw [show (16:ℝ) = 4^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]]
    norm_num
  rw [four_double hv.ok hv.sep.packed n hZ,fan C hZ,vol,(all_contact e).nested_contact C] at eq
  linarith only [eq]

end D4.Cell.Flag
