-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarKernel
public import D4Crystallization.LiCells.PolyUniSigns
public import D4Crystallization.LiCells.PiBounds

@[expose] public section

/-! Clear the two positive denominators in each verified sign and
restore the exact factors of π by monotonicity.
Paper: the Lipschitz bound for the vertex integral, `cells:lipschitz`.
-/
noncomputable section
namespace D4.Cell.Flag.Contact
open Real

def lowPi : ℝ := 31415926 / 10000000
def highPi : ℝ := 31415927 / 10000000

lemma pi_range : 0 < lowPi ∧ lowPi ≤ π ∧ π ≤ highPi := by
  unfold lowPi highPi
  exact ⟨by norm_num,pi_limits⟩

lemma clear_lower {y a p h l : ℝ} (hy : 0 < y) (hh : 0 < h) (hl : 0 < l)
    (test : 0 ≤ (72*a - h^2*p)*y^5*(4*l) - 3*h^2) :
    p ≤ 72*a/h^2 - 3/(4*l*y^5) := by
  field_simp
  linarith only [test]

lemma clear_upper {y a p h l : ℝ} (hy : 0 < y) (hh : 0 < h) (hl : 0 < l)
    (test : 0 ≤ (l^2*p - 72*a)*y^5*(4*h) + 3*l^2) :
    72*a/l^2 - 3/(4*h*y^5) ≤ p := by
  field_simp
  linarith only [test]

theorem checked {q y : ℝ} (lo : 577/1000 ≤ y) (hi : y ≤ 1) (eq : y^2 = q) :
    slope Poly.P9 q - 1/1250 ≤ 72*bound8 q/highPi^2 - 3/(4*lowPi*y^5) ∧
    72*(bound8 q + 1/125000)/lowPi^2 - 3/(4*highPi*y^5) ≤ slope Poly.P9 q + 1/1250 := by
  have h0 := Poly.nonnegH0 y lo hi
  have h1 := Poly.nonnegH1 y lo hi
  have l : Form.val y 0 0 Poly.pl = lowPi := by
    rw [Poly.pl,Form.val_frac _ (by decide),lowPi]
    norm_num
  have h : Form.val y 0 0 Poly.ph = highPi := by
    rw [Poly.ph,Form.val_frac _ (by decide),highPi]
    norm_num
  have e : Form.val y 0 0 Poly.eps = 1/1250 := by
    rw [Poly.eps,Form.val_frac _ (by decide)]
    norm_num
  have k : Form.val y 0 0 (Form.frac 1 125000) = 1/125000 := by
    rw [Form.val_frac _ (by decide)]
    norm_num
  simp only [Poly.testH0,Poly.testH1,Form.val_mul,Form.val_sub,Form.val_add,Form.val_pow,
    Form.val_x,Poly.val_72,Poly.val_three,Poly.val_four,Poly.val_a8,Poly.val_slope,
    l,h,e,k,eq] at h0 h1
  have hy : 0 < y := by linarith only [lo]
  have cap := pi_pos.trans_le pi_range.2.2
  exact ⟨clear_lower hy cap pi_range.1 h0,clear_upper hy cap pi_range.1 h1⟩

theorem exact_pi {q y v : ℝ} (lo : 577/1000 ≤ y) (hi : y ≤ 1) (eq : y^2 = q)
    (nz : 0 ≤ bound8 q) (vl : bound8 q ≤ v) (vu : v ≤ bound8 q + 1/125000) :
    |72*v/π^2 - 3/(4*π*y^5) - slope Poly.P9 q| ≤ 1/1250 := by
  have hy : 0 < y := by linarith only [lo]
  obtain ⟨l,h⟩ := checked lo hi eq
  obtain ⟨p,a,b⟩ := pi_range
  have pos := pi_pos
  have cap := pi_pos.trans_le b
  have nv := nz.trans vl
  have lower : 72*bound8 q/highPi^2 - 3/(4*lowPi*y^5) ≤ 72*v/π^2 - 3/(4*π*y^5) := by
    gcongr
  have upper : 72*v/π^2 - 3/(4*π*y^5) ≤
      72*(bound8 q + 1/125000)/lowPi^2 - 3/(4*highPi*y^5) := by
    gcongr
  exact abs_le.mpr ⟨by linarith only [l,lower],by linarith only [h,upper]⟩

end D4.Cell.Flag.Contact
