-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FlagPair

@[expose] public section

/-! Orthogonal chains and their two radial coordinates.
Paper: the score of a flag simplex, `cells:flag` and `signs:flag`. -/
noncomputable section
namespace D4.Cell.Flag
open Cone
open MeasureTheory Standard Gram Real Set Deformation SphereGram
open scoped Classical RealInnerProductSpace

def flagV (a b c d : ℝ) (x : Tet) : ℝ :=
  a*(1+x.1)^2 + (b-a)*(1-x.1)^2 + (c-b)*(1-x.1-x.2.1)^2 + (d-c)*(1-x.1-x.2.1-x.2.2)^2

def flagE (a b c d : ℝ) (x : Tri) : ℝ :=
  b-a + (c-b)*(1-x.1)^2 + (d-c)*(1-x.1-x.2)^2

namespace PairData
variable {B : Frame} {a b c d : ℝ} (h : PairData B a b c d)
include h

lemma gaps : 0 < a ∧ b < c ∧ c < d := by
  have pos (i j : Option (Fin 4)) (ne : i ≠ j) : 0 < squareData B i j :=
    sq_pos_of_pos (dist_pos.mpr (B.ind.injective.ne ne))
  have pq : 0 < 4*a := h.pq ▸ pos _ _ (by decide)
  exact ⟨by linarith,
    sub_pos.mp (h.tu ▸ pos _ _ (by decide)),sub_pos.mp (h.uz ▸ pos _ _ (by decide))⟩

lemma square (x : E) :
    ‖rayMap B x‖^2 = a*(x 0-x 1)^2 + (b-a)*(x 0+x 1)^2 +
      (c-b)*(x 0+x 1+x 2)^2 + (d-c)*(x 0+x 1+x 2+x 3)^2 := by
  have symm (i j : Option (Fin 4)) : squareData B j i = squareData B i j := by
    simp only [squareData,dist_comm]
  have diag (i : Option (Fin 4)) : squareData B i i = 0 := by simp [squareData]
  rw [← real_inner_self_eq_norm_sq,rayApply]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,← gram_entry B]
  simp only [rayGram,Matrix.of_apply,Fin.sum_univ_four,diag,symm (some _) none,
    symm (some 0) (some 1),symm (some 0) (some 2),symm (some 0) (some 3),
    symm (some 1) (some 2),symm (some 1) (some 3),symm (some 2) (some 3),
    h.pq,h.pt,h.pu,h.pz,h.qt,h.qu,h.qz,h.tu,h.tz,h.uz]
  ring

lemma normV (r : ℝ) (x : Tet) :
    ‖rayMap B (fromV (r,r • x))‖^2 = r^2*flagV a b c d x := by
  rw [h.square]
  simp [fromV,flagV]
  ring

lemma normE (r t : ℝ) (x : Tri) :
    ‖rayMap B (fromE ((r,r • x),t))‖^2 =
      (2*√a*t+r*√a)^2 + r^2*flagE a b c d x := by
  rw [h.square,show 2*√a*t+r*√a = √a*(2*t+r) by ring, mul_pow,sq_sqrt h.gaps.1.le]
  simp [fromE,flagE]
  ring

lemma vertex_pos (q : a < b) (x : Tet) : 0 < flagV a b c d x := by
  obtain ⟨p,s,t⟩ := h.gaps
  have e : 0 < a*(1+x.1)^2 + (b-a)*(1-x.1)^2 := by
    by_cases v : 1+x.1 = 0
    · have w : 1-x.1 ≠ 0 := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg p.le (sq_nonneg _))
        (mul_pos (sub_pos.mpr q) (sq_pos_of_ne_zero w))
    exact add_pos_of_pos_of_nonneg (mul_pos p (sq_pos_of_ne_zero v))
      (mul_nonneg (sub_nonneg.mpr q.le) (sq_nonneg _))
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg e (mul_nonneg (sub_nonneg.mpr s.le) (sq_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr t.le) (sq_nonneg _))

lemma edge_pos (q : a < b) (x : Tri) : 0 < flagE a b c d x := by
  obtain ⟨_,s,t⟩ := h.gaps
  unfold flagE
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (sub_pos.mpr q) (mul_nonneg (sub_nonneg.mpr s.le) (sq_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr t.le) (sq_nonneg _))

lemma shifted_pos (ab : a < b) (u v : ℝ) : 0 < q b c d u v + 1 - a := by
  obtain ⟨_,bc,cd⟩ := h.gaps
  unfold q
  linarith only [ab, mul_nonneg (sub_nonneg.mpr bc.le) (sq_nonneg u),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr cd.le) (sq_nonneg u)) (sq_nonneg v)]

end PairData
end D4.Cell.Flag
