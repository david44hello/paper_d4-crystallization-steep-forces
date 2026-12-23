-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.FlagSlices

@[expose] public section

/-! Passing from the paired simplex to one endpoint by changing the first scale.
Paper: the score of a flag simplex, `cells:flag` and `signs:flag`. -/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Standard Real Set

lemma paired_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (z : ℝ) :
    0 < a*(2-z)^2 + r*z^2 := by
  by_cases hz : z = 0
  · subst z
    positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
    (mul_pos hr (sq_pos_of_ne_zero hz))

lemma resize {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ z in (0:ℝ)..1, z^2 / (a*(2-z)^2 + r*z^2)^2) =
      1/2 * ∫ t in (0:ℝ)..1, t^2 / (a+r*t^2)^2 := by
  let f := fun t : ℝ => 2*t/(1+t)
  let g := fun t : ℝ => 2/(1+t)^2
  let h := fun z : ℝ => z^2 / (a*(2-z)^2+r*z^2)^2
  have cf (t : ℝ) (ht : t ∈ uIcc 0 1) : 0 < 1+t := by
    rw [uIcc_of_le zero_le_one] at ht
    linarith [ht.1]
  have d (t : ℝ) (ht : t ∈ uIcc 0 1) : HasDerivAt f (g t) t := by
    apply (((hasDerivAt_id' t).const_mul 2).div ((hasDerivAt_id' t).const_add 1)
      (cf t ht).ne').congr_deriv
    unfold g
    ring
  have cg : ContinuousOn g (uIcc 0 1) := by
    unfold g
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    exact fun t ht => pow_ne_zero _ (cf t ht).ne'
  have ch : Continuous h := by
    unfold h
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun z => pow_ne_zero _ (paired_pos ha hr z).ne'
  have e := intervalIntegral.integral_comp_mul_deriv d cg ch
  rw [show f 0 = 0 by norm_num [f],show f 1 = 1 by norm_num [f]] at e
  change (∫ z in (0:ℝ)..1, h z) = _
  rw [← e,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  intro t ht
  have p := cf t ht
  have den : a*(2-f t)^2 + r*(f t)^2 = 4*(a+r*t^2)/(1+t)^2 := by
    unfold f
    field_simp
    ring
  simp only [Function.comp_apply,h,den,g]
  unfold f
  field_simp
  ring

end D4.Cell.Cone
