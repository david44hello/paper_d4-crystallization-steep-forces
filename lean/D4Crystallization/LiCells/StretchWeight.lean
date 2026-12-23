-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarKernel
public import D4Crystallization.LiCells.PolyUniSigns

@[expose] public section

/-! The physical radical weight is bounded below by the checked polynomial.
Paper: the stretch bound, `cells:stretch`. -/
noncomputable section
namespace D4.Cell.Flag.Stretch
open Real

lemma checked_weight (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 207107/500000) :
    (1+x)*(1+(207107/500000)*x)^3 * value Poly.W5 (x*(2+x)) ≤ 1 := by
  have t := Poly.nonnegW x lo hi
  have h : Form.val x 0 0 Poly.h = 207107/500000 := by
    rw [Poly.h,Form.val_frac _ (by decide)]
    norm_num
  simp only [Poly.testW,Form.val_sub,Form.val_mul,Form.val_add,Form.val_pow,Form.val_x,
    Poly.val_one,Poly.val_two,Poly.val_series,h] at t
  exact sub_nonneg.mp t

lemma weight_zero : W 0 = 1 := by
  rw [W,weight,add_zero,sqrt_one,div_one]
  ring

lemma radical_eq {s x : ℝ} (eq : 1+x = √(1+s)) (v : x*(2+x) = s) :
    (2+√2-(1+√2)*√(1+s)) * (1 + (√2-1)*x) = 1-s := by
  rw [← eq,← v]
  linear_combination -x^2 * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma weight_bound {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1) :
    (1-s)^3 * value Poly.W5 s ≤ W s := by
  let x := √(1+s)-1
  have h := sq_sqrt (show 0 ≤ 1+s by positivity)
  have p := sqrt_nonneg (1+s)
  have x0 : 0 ≤ x := by unfold x; nlinarith
  have e : 1+x = √(1+s) := by unfold x; ring
  have v : x*(2+x) = s := by unfold x; nlinarith
  have rt : √2-1 ≤ (207107:ℝ)/500000 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ix : x ≤ 207107/500000 := by
    refine le_trans ?_ rt
    exact sub_le_sub_right (sqrt_le_sqrt (by linarith : 1+s ≤ 2)) _
  have pw : 0 ≤ value Poly.W5 s := by
    simpa only [Poly.testWpos,Poly.val_series,Form.val_x] using Poly.nonnegWpos s lo hi
  have pp := checked_weight x x0 ix
  rw [v] at pp
  have rt0 : 0 ≤ √2-1 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have pd : 0 < 1+(√2-1)*x := by positivity
  have rb : (1+x)*(1+(√2-1)*x)^3 * value Poly.W5 s ≤ 1 := by
    apply le_trans _ pp
    gcongr
  have ps : 0 < 1+x := by positivity
  apply le_of_mul_le_mul_right _ (mul_pos ps (pow_pos pd 3))
  calc
    _ = (1-s)^3 * ((1+x)*(1+(√2-1)*x)^3 * value Poly.W5 s) := by ring
    _ ≤ (1-s)^3 * 1 := mul_le_mul_of_nonneg_left rb (pow_nonneg (sub_nonneg.mpr hi) _)
    _ = W s * ((1+x)*(1+(√2-1)*x)^3) := by
      rw [W,weight,mul_one,← radical_eq e v,mul_pow,← e]
      field_simp

end D4.Cell.Flag.Stretch
