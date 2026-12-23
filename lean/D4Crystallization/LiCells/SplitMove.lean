-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BarycentricCone
public import D4Crystallization.LiCells.PyramidFrame
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! Moving one vertex to a point of a face. The determinant equals the
barycentric coordinate of the new vertex at the old one.
Paper: cells as unions of simplices, `signs:split` and `signs:double`.
-/
noncomputable section
namespace D4.Cell.Flag.Split
open MeasureTheory Deformation
open scoped Classical

theorem rank_one (f : E →ₗ[ℝ] ℝ) (v : E) :
    LinearMap.det (LinearMap.id + f.smulRight v) = 1 + f v := by
  let b := Module.finBasis ℝ E
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,LinearMap.toMatrix_smulRight,
    Matrix.vecMulVec_eq Unit,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have e := congrArg f (b.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  simp only [dotProduct,Function.comp_apply]
  simp_rw [mul_comm (f _)]
  rw [e]

def move (f : E →ᵃ[ℝ] ℝ) (v : E) : E →ᵃ[ℝ] E where
  toFun x := x + f x • v
  linear := LinearMap.id + f.linear.smulRight v
  map_vadd' x y := by
    simp only [vadd_eq_add,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smulRight_apply]
    have e := f.map_vadd x y
    simp only [vadd_eq_add] at e
    rw [e,add_smul]
    abel

theorem move_image (f : E →ᵃ[ℝ] ℝ) (v : E) (K : Set E) :
    volume.real (move f v '' K) = |1 + f.linear v| * volume.real K := by
  let L := (LinearMap.id + f.linear.smulRight v).toContinuousLinearMap
  have e : ⇑(move f v) = shift (f 0 • v) L := by
    funext x
    change x + f x • v = f 0 • v + (x + f.linear x • v)
    have h := f.linearMap_vsub x 0
    simp only [vsub_eq_sub,sub_zero] at h
    rw [h,sub_smul]
    abel
  rw [e,volume_shift]
  unfold L
  rw [LinearMap.det_toContinuousLinearMap,rank_one]

theorem move_coord (f g : E →ᵃ[ℝ] ℝ) (p c x : E) :
    g (move f (c-p) x) = g x + f x * (g c - g p) := by
  have q := g.linearMap_vsub c p
  simp only [vsub_eq_sub] at q
  change g (x + f x • (c-p)) = _
  have e := g.map_vadd x (f x • (c-p))
  simp only [vadd_eq_add,map_smul,smul_eq_mul,q] at e
  rw [add_comm x,e,add_comm]

theorem move_inj {f : E →ᵃ[ℝ] ℝ} {p c : E} (hp : f p = 1) (hc : 0 < f c) :
    Function.Injective (move f (c-p)) := by
  intro x y eq
  have e := congrArg f eq
  rw [move_coord,move_coord,hp] at e
  have t : f x = f y := mul_right_cancel₀ hc.ne' (by linarith only [e])
  change x + f x • (c-p) = y + f y • (c-p) at eq
  rw [t] at eq
  exact add_right_cancel eq

end D4.Cell.Flag.Split
