-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.StandardVolume
public import D4Crystallization.LiCells.GramInverse

@[expose] public section

/-!
The simplex volume term in the physical score. Dependences and repeated
points are allowed, in which case the linear image has zero four-volume.
Paper: the cell score `eq:score`.
-/
noncomputable section
namespace D4.Cell
open MeasureTheory Set Real Deformation SphereGram
open scoped Classical RealInnerProductSpace

namespace Standard

def chart (x : E) : ℝ × ℝ × ℝ × ℝ := (x 0, x 1, x 2, x 3)

def chamber : Set E := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

theorem chartPreserving : MeasurePreserving chart := by
  have a : MeasurePreserving (fun x : Fin 4 → ℝ => (x 0, fun i : Fin 3 => x i.succ)) := by
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have b : MeasurePreserving (fun x : Fin 3 → ℝ => (x 0, fun i : Fin 2 => x i.succ)) := by
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have c : MeasurePreserving (fun x : Fin 2 → ℝ => (x 0, x 1)) :=
    volume_preserving_finTwoArrow ℝ
  have i := MeasurePreserving.id (volume : Measure ℝ)
  exact (i.prod ((i.prod c).comp b)).comp (a.comp (PiLp.volume_preserving_ofLp (Fin 4)))

theorem chartSimplex : chamber = chart ⁻¹' simplex 1 := by
  ext x
  change ((∀ i, 0 < x i) ∧ ∑ i, x i < 1) ↔ (x 0,x 1,x 2,x 3) ∈ simplex 1
  simp only [simplex,tetrahedron,triangle,mem_ofPred_eq,mem_Ioo,Fin.sum_univ_four]
  constructor
  · rintro ⟨hp,ht⟩
    have a := hp 0
    have b := hp 1
    have c := hp 2
    have d := hp 3
    refine ⟨⟨a,?_⟩,⟨b,?_⟩,⟨c,?_⟩,d,?_⟩ <;> linarith
  · rintro ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,d,e⟩
    refine ⟨?_,by linarith⟩
    intro i
    fin_cases i <;> assumption

theorem chamber_volume : volume.real chamber = 1/24 := by
  rw [chartSimplex,chartPreserving.measureReal_preimage
    (simplexOpen _).measurableSet.nullMeasurableSet,simplexVol zero_le_one,one_pow]

end Standard

namespace Gram
open Standard

def rayMatrix (v : Option (Fin 4) → E) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (v (some j) - v none) i

def rayMap (v : Option (Fin 4) → E) : Endo :=
  (Matrix.toEuclideanLin (rayMatrix v)).toContinuousLinearMap

theorem rayApply (v : Option (Fin 4) → E) (x : E) :
    rayMap v x = ∑ i, x i • (v (some i) - v none) := by
  ext j
  change (∑ i : Fin 4, rayMatrix v j i * x i) = _
  simp only [rayMatrix,Matrix.of_apply,Fin.sum_univ_four,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul]
  ring

theorem rayImage (v : Option (Fin 4) → E) :
    shift (v none) (rayMap v) '' chamber = openSimplex v := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    let w := fun i : Option (Fin 4) => match i with
      | none => 1 - ∑ j, x j
      | some j => x j
    refine ⟨w,?_,?_,?_⟩
    · rintro (_|i)
      · exact sub_pos.mpr h
      exact hx i
    · rw [Fintype.sum_option]
      exact sub_add_cancel _ _
    rw [Fintype.sum_option,shift,rayApply]
    simp only [w, smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sub_smul,one_smul]
    abel
  · rintro ⟨w,hp,hs,rfl⟩
    let x : E := WithLp.toLp 2 (fun i : Fin 4 => w (some i))
    rw [Fintype.sum_option] at hs
    refine ⟨x,⟨fun i => hp (some i),?_⟩,?_⟩
    · change (∑ i : Fin 4, w (some i)) < 1
      linarith only [hs,hp none]
    rw [Fintype.sum_option,shift,rayApply]
    simp only [x, smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
      show w none = 1 - ∑ i : Fin 4, w (some i) by linarith, sub_smul, one_smul]
    abel

theorem rayGramEq (v : Option (Fin 4) → E) :
    rayGram (squareData v) = (rayMatrix v).transpose * rayMatrix v := by
  ext i j
  have a : rayGram (squareData v) i j = ⟪v (some i)-v none,v (some j)-v none⟫ := by
    simp only [rayGram, Matrix.of_apply, squareData]
    linarith only [dist_inner (v none) (v (some i)) (v (some j))]
  rw [a,PiLp.inner_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,rayMatrix,Matrix.of_apply,Real.inner_apply]

theorem rayDet (v : Option (Fin 4) → E) :
    |(rayMap v).det| = √(rayGram (squareData v)).det := by
  rw [rayGramEq,Matrix.det_mul, Matrix.det_transpose, ← sq,Real.sqrt_sq_eq_abs,
    rayMap,LinearMap.det_toContinuousLinearMap,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin]

theorem simplex_volume (v : Option (Fin 4) → E) :
    volume.real (openSimplex v) = √(rayGram (squareData v)).det / 24 := by
  rw [← rayImage,volume_shift,rayDet,chamber_volume]
  ring

end Gram
end D4.Cell
