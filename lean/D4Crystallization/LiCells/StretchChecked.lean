-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarKernel
public import D4Crystallization.LiCells.PolyBiSigns
public import D4Crystallization.LiCells.PiBounds

@[expose] public section

/-! Extract the edge comparison from its certified polynomial on a rectangle.
Paper: the stretch bound, `cells:stretch`. -/
noncomputable section
namespace D4.Cell.Flag.Stretch
open Real

def capPi : ℝ := 31415927/10000000

lemma pi_cap : π ≤ capPi := pi_limits.2

lemma cap_pos : 0 < capPi := pi_pos.trans_le pi_cap

lemma G_nonneg {s q : ℝ} (hs : 0 ≤ s) (sq : s < q) (lo : 1/3 ≤ q) (hi : q ≤ 1) :
    0 ≤ G s q := by
  simpa only [Poly.testG,Poly.val_g,Form.val_x,Form.val_y,G] using
    Poly.nonnegG s q hs (sq.le.trans hi) lo hi

lemma checked_edge {s q y z : ℝ}
    (yl : 577/1000 ≤ y) (yh : y ≤ 1) (zl : 0 ≤ z) (zh : z ≤ 1)
    (ey : y^2 = q) (ez : q*(1-z^2) = s) :
    z^3 * (capPi + s*y^3*(2*capPi^2*G s q - 144*vertex5 s q)) ≤
      capPi*(1-s)^3*value Poly.W5 s := by
  have t := Poly.nonnegEdge y z yl yh zl zh
  have h : Form.val y z 0 Poly.ph = capPi := by
    rw [Poly.ph,Form.val_frac _ (by decide),capPi]
    norm_num
  simp only [Poly.testEdge,Form.val_sub,Form.val_mul,Form.val_add,Form.val_pow,Form.val_x,
    Form.val_y,Poly.val_one,Poly.val_two,Poly.val_144,Poly.val_series,
    Poly.val_g,Poly.val_vertex5,h,ey,ez] at t
  exact sub_nonneg.mp t

lemma edge_scaled {s y z g v w : ℝ}
    (hs : 0 ≤ s) (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (ht : z^3*(capPi+s*y^3*(2*capPi^2*g-144*v)) ≤ capPi*w) :
    z^3*(1+s*y^3*(2*π*g-144*v/π)) ≤ w := by
  have p := pi_pos
  have b := cap_pos
  have e : 2*π*g-144*v/π ≤ 2*capPi*g-144*v/capPi := by
    exact sub_le_sub (by gcongr; exact pi_cap) (by gcongr; exact pi_cap)
  refine le_trans (b:=z^3*(1+s*y^3*(2*capPi*g-144*v/capPi))) (by gcongr) ?_
  apply le_of_mul_le_mul_left _ b
  refine le_trans (le_of_eq ?_) ht
  field_simp

end D4.Cell.Flag.Stretch
