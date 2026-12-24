-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ConeForm

@[expose] public section

/-! Two one-dimensional radial integrals in dimension four.
Paper: the vertex and edge fractions of a flag simplex, `cells:flag`. -/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Real Standard Set D4.Lower intervalIntegral

lemma ribMoment :
    (∫ t in (0:ℝ)..1, t^2 * √(1 - t^2)) = π / 16 := by
  have h := integral_comp_mul_deriv (a:=0) (b:=π/2) (f:=sin) (f':=cos)
    (g:=fun x => x^2 * √(1-x^2)) (fun x _ => hasDerivAt_sin x)
    continuous_cos.continuousOn (by fun_prop)
  rw [sin_zero,sin_pi_div_two] at h
  have e : (∫ x in (0:ℝ)..π/2, ((fun y => y^2 * √(1-y^2)) ∘ sin) x * cos x) =
      ∫ x in (0:ℝ)..π/2, sin x ^ 2 * cos x ^ 2 := by
    apply integral_congr
    rw [uIcc_of_le (by positivity)]
    intro x hx
    have hc := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [hx.1,pi_pos],hx.2⟩)
    simp only [Function.comp_apply,show 1 - sin x ^ 2 = cos x ^ 2 by linarith [sin_sq_add_cos_sq x],sqrt_sq hc]
    ring
  let F := fun x => (x - sin x * cos x * (1 - 2*sin x^2))/8
  have d (x : ℝ) : HasDerivAt F (sin x ^ 2 * cos x ^ 2) x := by
    have t := ((hasDerivAt_id' x).sub
      (((hasDerivAt_sin x).mul (hasDerivAt_cos x)).mul
        ((((hasDerivAt_sin x).pow 2).const_mul 2).const_sub 1))).div_const 8
    apply t.congr_deriv
    simp only [Pi.pow_apply,Pi.mul_apply]
    linear_combination (-(1 + 2*sin x^2)/8) * (sin_sq_add_cos_sq x)
  rw [← h,e,integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((by fun_prop : Continuous (fun x => sin x ^ 2 * cos x ^ 2)).intervalIntegrable _ _)]
  simp [F]
  ring

lemma vertexRadial {q : ℝ} (hq : 0 < q) :
    (∫ r in (0:ℝ)..(1/√q), r^3) = 1 / 4 * (1/q^2) := by
  have h := cubicIntegral 0 1 (1/√q)
  simp only [zero_mul,zero_add,one_mul,zero_div] at h
  rw [h,div_pow,show (√q)^4 = q^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt hq.le]]
  ring

lemma edgeRadial {q : ℝ} (hq : 0 < q) :
    (∫ r in (0:ℝ)..(1/√q), r^2 * (2 * √(1 - r^2*q))) = π/8 * (1/(√q)^3) := by
  have h := integral_comp_mul_right (a:=0) (b:=1/√q)
    (fun t => t^2 * √(1 - t^2)) (sqrt_pos.mpr hq).ne'
  rw [zero_mul,div_mul_cancel₀ _ (sqrt_pos.mpr hq).ne',ribMoment,smul_eq_mul] at h
  have e : (∫ r in (0:ℝ)..(1/√q), r^2 * (2 * √(1 - r^2*q))) =
      2/q * (∫ r in (0:ℝ)..(1/√q), (r * √q)^2 * √(1 - (r * √q)^2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro r _
    simp only [mul_pow,sq_sqrt hq.le]
    field_simp
  rw [e,h]
  have p := sqrt_pos.mpr hq
  field_simp
  nlinarith [sq_sqrt hq.le]

end D4.Cell.Cone
