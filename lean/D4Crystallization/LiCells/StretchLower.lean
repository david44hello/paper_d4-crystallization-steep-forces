-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarKernel
public import D4Crystallization.LiCells.PolyUniSigns

@[expose] public section

/-! Integration of a nonnegative polynomial lower bound for the
derivative of the negative inverse square.
Paper: the stretch bound, `cells:stretch`.
-/
noncomputable section
namespace D4.Cell.Flag.Stretch
open MeasureTheory Real Set

lemma lowerB {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ value Poly.B5 x ∧ value Poly.B5 x ≤ 2 / (1+x)^3 := by
  have q := Poly.nonnegB5 x hx.1 hx.2
  have p := Poly.nonnegB5pos x hx.1 hx.2
  simp only [Poly.testB5,Poly.testB5pos,Form.val_sub,Form.val_mul,Form.val_add,
    Poly.val_two,Poly.val_one,Form.val_pow,Form.val_x,Poly.val_series] at p q
  refine ⟨p,?_⟩
  have hp := hx.1
  rw [le_div_iff₀ (by positivity),mul_comm]
  linarith only [q]

lemma value_cont (p : List ℤ) : Continuous (value p) := by
  unfold value
  fun_prop

def rate (v w : ℝ) := ∫ t in (0:ℝ)..1, value Poly.B5 (w*t+v)

lemma rate_between {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hi : v+w ≤ 1) :
    0 ≤ rate v w ∧ w * rate v w ≤ 1/(1+v)^2 - 1/(1+v+w)^2 := by
  have in_range (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w*t+v ∈ Icc (0:ℝ) 1 := by
    exact ⟨add_nonneg (mul_nonneg hw ht.1) hv,
      by linarith only [hi,mul_le_mul_of_nonneg_left ht.2 hw]⟩
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one
      fun t ht => (lowerB (in_range t ht)).1
  let F := fun t : ℝ => -(1 / (1+(w*t+v))^2)
  let d := fun t : ℝ => w * (2 / (1+(w*t+v))^3)
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1+(w*t+v) := by
    linarith only [(in_range t ht).1]
  have dif (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt F (d t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hp := pos t ht
    have hd := ((((hasDerivAt_id' t).const_mul w).add_const v).const_add 1).pow 2
    apply ((hasDerivAt_const t (1:ℝ)).div hd (pow_ne_zero 2 hp.ne')).neg.congr_deriv
    unfold d
    norm_num
    field_simp
  have ig : IntervalIntegrable d volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact continuousOn_const.mul (continuousOn_const.div (by fun_prop)
      (fun t ht => pow_ne_zero _ (pos t ht).ne'))
  have c : Continuous (fun t : ℝ => w * value Poly.B5 (w*t+v)) :=
    continuous_const.mul ((value_cont _).comp (by fun_prop))
  unfold rate
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on zero_le_one (c.intervalIntegrable _ _) ig
    (fun t ht => mul_le_mul_of_nonneg_left (lowerB (in_range t ht)).2 hw)).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dif ig]
  simp only [F,mul_one,mul_zero,zero_add,show 1+(w+v) = 1+v+w by ring]
  ring

end D4.Cell.Flag.Stretch
