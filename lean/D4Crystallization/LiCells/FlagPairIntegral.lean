-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FlagPairMetric
public import D4Crystallization.LiCells.FlagResize

@[expose] public section

/-! Evaluation of the section integrals by the nested endpoint parameters.
Paper: the score of a flag simplex, `cells:flag` and `signs:flag`. -/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Standard Real Set
open Cone

namespace PairData
variable {B : Frame} {a b c d : ℝ} (h : PairData B a b c d)
include h

lemma vertex_integral (ab : a < b) :
    12 / π^2 * (∫ x in T₃, 1 / flagV a b c d x ^ 2) =
      Flag.vertex a b c d / 2 := by
  have ct : Continuous (fun x => 1 / flagV a b c d x ^ 2) := by
    apply Continuous.div continuous_const
    · unfold flagV
      fun_prop
    exact fun x => pow_ne_zero _ (h.vertex_pos ab x).ne'
  let F := fun z u v : ℝ => z^2*u * (1 / flagV a b c d (1-z,z-z*u,z*u-z*u*v) ^ 2)
  have cf : Continuous (fun p : Tet => F p.1 p.2.1 p.2.2) := by
    exact (by fun_prop : Continuous (fun p : Tet => p.1^2*p.2.1)).mul
      (ct.comp (show Continuous (fun p : Tet => (1-p.1,p.1-p.1*p.2.1,p.1*p.2.1-p.1*p.2.1*p.2.2))
        by fun_prop))
  rw [tetrahedron_integral ct,rotate_integral (F:=F) cf,Flag.vertex,mul_div_assoc]
  congr 1
  rw [div_eq_mul_one_div,← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr ?_
  intro u _
  dsimp only
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr ?_
  intro v _
  dsimp only
  have eq (z : ℝ) : F z u v = u * (z^2 /
      (a*(2-z)^2 + (q b c d u v + 1 - a)*z^2)^2) := by
    have e : flagV a b c d (1-z,z-z*u,z*u-z*u*v) =
        a*(2-z)^2 + (q b c d u v + 1 - a)*z^2 := by
      unfold flagV q
      dsimp
      ring
    unfold F
    rw [e]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,resize h.gaps.1 (h.shifted_pos ab u v)]
  ring

lemma edge_integral (ab : a < b) :
    3 / (π * √a) * (∫ x in T₂, 1 / (√(flagE a b c d x)) ^ 3) =
      Flag.edge a b c d / 2 := by
  have ct : Continuous (fun x => 1 / (√(flagE a b c d x)) ^ 3) := by
    apply Continuous.div continuous_const
    · unfold flagE
      fun_prop
    exact fun x => pow_ne_zero _ (sqrt_pos.mpr (h.edge_pos ab x)).ne'
  rw [triangle_integral zero_le_one ct,Flag.edge,← div_mul_eq_mul_div]
  congr 1
  · ring
  refine intervalIntegral.integral_congr ?_
  intro u _
  refine intervalIntegral.integral_congr ?_
  intro v _
  have e : flagE a b c d (1-1*u,1*u-1*u*v) = q b c d u v + 1 - a := by
    unfold flagE q
    dsimp
    ring
  dsimp only
  rw [e]
  ring

end PairData
end D4.Cell.Flag
