-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FlagPairMetric

@[expose] public section

/-! Endpoint symmetry and agreement with the physical cutoff weight.
Paper: the score of a flag simplex, `cells:flag` and `signs:flag`. -/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real Deformation SphereGram
open Cone

def reversePair : Equiv.Perm (Option (Fin 4)) := Equiv.swap (some 0) (some 1)

namespace PairData
variable {B : Frame} {a b c d : ℝ} (h : PairData B a b c d)
include h

lemma swap : PairData (B.reindex reversePair) a b c d := by
  have eq : squareData B (some 1) (some 0) = 4*a := by
    rw [← h.pq,squareData,squareData,dist_comm]
  exact ⟨eq,h.qt,h.qu,h.qz,h.pt,h.pu,h.pz,h.tu,h.tz,h.uz⟩

lemma weight_eq (hi : a ≤ 2) :
    Physical.weight (dist (B (some 0)) (B (some 1))) = Flag.weight a := by
  have p := h.gaps.1
  have eq : dist (B (some 0)) (B (some 1)) = 2 * √a := by
    have v := h.pq
    rw [squareData] at v
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [v,mul_pow,sq_sqrt p.le]
    ring
  have rad : R = 2 * √2 := by
    apply (sq_eq_sq₀ (by linarith [radLow]) (by positivity)).mp
    rw [radSquare,mul_pow,sq_sqrt (by norm_num)]
    ring
  have pos : 0 < R-2 := by linarith [radLow]
  rw [Physical.weight,eq,max_eq_right (show 0 ≤ R-2*√a from
    sub_nonneg.mpr (by rw [rad]; gcongr)),Flag.weight]
  congr 1
  rw [div_eq_iff pos.ne',rad]
  linear_combination (-2+2*√a) * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

end PairData
end D4.Cell.Flag
