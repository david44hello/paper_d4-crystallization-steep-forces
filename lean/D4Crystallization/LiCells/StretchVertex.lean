-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.StretchIntegral

@[expose] public section

/-! The vertex change dominates the exact polynomial with nonnegative sign.
Paper: the stretch bound, `cells:stretch`. -/
noncomputable section
namespace D4.Cell.Flag.Stretch
open MeasureTheory Real Set

variable {s q : ℝ}

lemma point (hs : 0 ≤ s) (sq : s ≤ q) (hq : q ≤ 1) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ integrand s q z ∧ s * integrand s q z ≤
      z^2 / (1+q*z^2)^2 - z^2/(1+q*z^2+s*(1-z^2))^2 := by
  have x : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  have t : q*z^2+s*(1-z^2) ≤ 1 := by
    linarith only [hq,mul_le_mul_of_nonneg_right sq x]
  obtain ⟨p,l⟩ := rate_between (mul_nonneg (hs.trans sq) (sq_nonneg _)) (mul_nonneg hs x) t
  constructor
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) x) p
  · unfold integrand
    exact (show s * (z^2 * (1-z^2) * rate (q*z^2) (s*(1-z^2))) = z^2 * (s*(1-z^2) * rate (q*z^2) (s*(1-z^2))) by ring).le.trans
      ((mul_le_mul_of_nonneg_left l (sq_nonneg _)).trans_eq (by ring))

lemma jm (hs : 0 ≤ s) (sq : s ≤ q) :
    IntervalIntegrable (fun z => z^2/(1+q*z^2+s*(1-z^2))^2) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  have p := hs.trans sq
  have r : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  exact pow_ne_zero _ (by positivity)

lemma vertex_change (hs : 0 ≤ s) (sq : s ≤ q) (hq : q ≤ 1) :
    0 ≤ vertex5 s q ∧ s * vertex5 s q ≤ J 0 q - J s q := by
  rw [← integrand_integral]
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun _ hz => (point hs sq hq hz).1
  · have jt := jm hs sq
    have j₀ := jm (s:=0) le_rfl (hs.trans sq)
    unfold J
    rw [← intervalIntegral.integral_sub j₀ jt,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul (integrand_cont s q)).intervalIntegrable _ _) (j₀.sub jt) ?_
    intro z hz
    simpa only [zero_mul,add_zero] using (point hs sq hq hz).2

end D4.Cell.Flag.Stretch
