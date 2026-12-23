-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Differentiate the exact vertex integral on the positive half line.
The uniform majorant on the integration interval is 2 z⁴.
Paper: the Lipschitz bound for the vertex integral, `cells:lipschitz`.
-/
noncomputable section
namespace D4.Cell.Flag.Contact
open MeasureTheory Real Set Filter
open scoped Topology

def kernel (q z : ℝ) := z^2 / (1+q*z^2)^2
def rate (q z : ℝ) := z^4 * (2 / (1+q*z^2)^3)
def rateAvg (q : ℝ) := ∫ z in (0:ℝ)..1, rate q z

variable {q : ℝ}

lemma kernel_cont (h : 0 < q) : Continuous (kernel q) := by
  unfold kernel
  exact Continuous.div (by fun_prop) (by fun_prop) (fun z => by positivity)

lemma rate_cont (h : 0 < q) : Continuous (rate q) := by
  unfold rate
  exact Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    (fun z => by positivity))

lemma kernel_deriv (h : 0 < q) (z : ℝ) :
    HasDerivAt (fun x => kernel x z) (-rate q z) q := by
  have pos : 0 < 1 + q*z^2 := by positivity
  have d := (((hasDerivAt_id' q).mul_const (z^2)).const_add 1).pow 2
  convert (hasDerivAt_const q (z^2)).div d (pow_ne_zero 2 pos.ne') using 1 <;> try rfl
  unfold rate
  norm_num
  field_simp

lemma dominated (h : 0 < q) (z : ℝ) : ‖-rate q z‖ ≤ z^4 * 2 := by
  have d : 1 ≤ (1 + q*z^2)^3 :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [norm_neg,Real.norm_eq_abs,rate,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (div_le_self (by norm_num) d) (by positivity)

theorem vertex_deriv (h : 0 < q) : HasDerivAt (J 0) (-rateAvg q) q := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have m : ∀ᶠ x in 𝓝 q, AEStronglyMeasurable (kernel x) μ := by
    filter_upwards [lt_mem_nhds h] with x hx
    exact (kernel_cont hx).aestronglyMeasurable
  have i : Integrable (kernel q) μ := (kernel_cont h).integrableOn_Ioc
  have b : Integrable (fun z : ℝ => z^4*2) μ :=
    (by fun_prop : Continuous (fun z : ℝ => z^4*2)).integrableOn_Ioc
  have a := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (F' := fun x z => -rate x z) (bound := fun z => z^4*2)
    (show Ioi (0:ℝ) ∈ 𝓝 q from lt_mem_nhds h) m i
    (rate_cont h).neg.aestronglyMeasurable
    (Eventually.of_forall fun z x hx => dominated hx z)
    b (Eventually.of_forall fun z x hx => kernel_deriv hx z)).2
  rw [show J 0 = fun x => ∫ z in (0:ℝ)..1, kernel x z by
    funext x; simp only [J,zero_mul,add_zero,kernel]]
  simpa only [rateAvg,intervalIntegral.integral_of_le zero_le_one,
    integral_neg,μ,kernel] using a

theorem edge_deriv (h : 0 < q) :
    HasDerivAt (fun x => 1 / (2*π*(√x)^3)) (-(3 / (4*π*(√q)^5))) q := by
  have y : 0 < √q := sqrt_pos_of_pos h
  have d := ((hasDerivAt_sqrt h.ne').pow 3).const_mul (2*π)
  convert (hasDerivAt_const q (1:ℝ)).div d (show 2*π*(√q)^3 ≠ 0 by positivity) using 1 <;> try rfl
  norm_num
  field_simp
  ring

def change (q : ℝ) := 72 * rateAvg q / π^2 - 3 / (4*π*(√q)^5)

theorem K_deriv (h : 0 < q) : HasDerivAt (K 0) (change q) q := by
  have w : W 0 = 1 := by
    rw [W,weight,add_zero,sqrt_one]
    ring
  have e : K 0 = fun x => 1 - (72/π^2) * J 0 x + 1 / (2*π*(√x)^3) := by
    funext x
    simp only [K,w,sub_zero]
  rw [e]
  convert (((vertex_deriv h).const_mul (72/π^2)).const_sub 1).add (edge_deriv h) using 1 <;> try rfl
  unfold change
  ring

theorem P_deriv (q : ℝ) : HasDerivAt P (slope Poly.P9 q) q := by
  unfold P value slope
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [mul_assoc] using (hasDerivAt_pow i q).const_mul (coefR Poly.P9 i)

end D4.Cell.Flag.Contact
