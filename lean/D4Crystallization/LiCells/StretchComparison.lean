-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.StretchVertex
public import D4Crystallization.LiCells.StretchWeight
public import D4Crystallization.LiCells.StretchChecked

@[expose] public section

/-! The score at the same projected coordinate q improves by s times the
polynomial G when the first squared radius grows from 1 to 1+s.
Paper: the stretch bound, `cells:stretch`.
-/
noncomputable section
namespace D4.Cell.Flag
open Real

namespace Stretch
lemma edge_credit {s y z g v w : ℝ}
    (hy : 0 < y) (hz : 0 < z)
    (ht : z^3*(1+s*y^3*(2*π*g-144*v/π)) ≤ w) :
    1/(2*π*y^3) + s*g ≤ 72/π^2*(s*v) + w/(2*π*(y*z)^3) := by
  calc
    _ = 72/π^2*(s*v) +
        (z^3*(1+s*y^3*(2*π*g-144*v/π)))/(2*π*(y*z)^3) := by field_simp; ring
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right ht (by positivity))

lemma stretch {s q : ℝ} (hs : 0 ≤ s) (sq : s < q) (lo : 1/3 ≤ q) (hi : q ≤ 1) :
    1/(2*π*(√q)^3) + s*G s q ≤
      72/π^2*(s*vertex5 s q) + W s/(2*π*(√(q-s))^3) := by
  let y := √q
  let z := √(1-s/q)
  have qp : 0 < q := hs.trans_lt sq
  have yp : 0 < y := sqrt_pos.mpr qp
  have ey : y^2 = q := sq_sqrt qp.le
  have hp : 0 < 1-s/q := sub_pos.mpr ((div_lt_one qp).mpr sq)
  have zp : 0 < z := sqrt_pos.mpr hp
  have ez : z^2 = 1-s/q := sq_sqrt hp.le
  have ys : 577/1000 ≤ y := by nlinarith only [ey,yp,lo]
  have yh : y ≤ 1 := by nlinarith only [ey,hi]
  have zh : z ≤ 1 := by nlinarith only [ez,div_nonneg hs qp.le]
  have zs : q*(1-z^2) = s := by rw [ez,sub_sub_cancel]; field_simp
  have eq : √(q-s) = y*z := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg yp.le zp.le)).mp
    rw [sq_sqrt (sub_nonneg.mpr sq.le),mul_pow,ey]
    linarith only [zs]
  have t := checked_edge ys yh zp.le zh ey zs
  have pv := (vertex_change hs sq.le hi).1
  have g := G_nonneg hs sq lo hi
  have up := mul_le_mul_of_nonneg_left (weight_bound hs (sq.le.trans hi)) cap_pos.le
  have ht := edge_scaled (w:=W s) hs yp.le zp.le g pv (t.trans (by rw [mul_assoc capPi]; exact up))
  rw [eq]
  exact edge_credit yp zp ht

end Stretch

theorem edge_comparison : EdgeComparison := by
  intro s q hs sq lo hi
  have h := Stretch.stretch hs sq lo hi
  have e := mul_le_mul_of_nonneg_left (Stretch.vertex_change hs sq.le hi).2
    (show (0:ℝ) ≤ 72/π^2 by positivity)
  rw [K,K,Stretch.weight_zero,sub_zero]
  linarith only [h,e]

end D4.Cell.Flag
