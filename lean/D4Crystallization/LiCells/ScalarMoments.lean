-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarKernel

@[expose] public section

/-! Exact one-dimensional beta moments on the interval.
Paper: averages of polynomials, `cells:moments`. -/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real Set intervalIntegral

lemma den_succ (n j : ℕ) : Poly.denominator n (j+1) =
    Poly.denominator n j * (n+2*j+3) := rfl

lemma den_shift (n j : ℕ) :
    Poly.denominator (n+2) j * (n+1) = Poly.denominator n (j+1) := by
  induction j with
  | zero => simp [Poly.denominator]; ring
  | succ j ih =>
    rw [den_succ (n+2) j,mul_right_comm,ih,den_succ n (j+1)]
    congr 1
    omega

lemma moment_step (n j : ℕ) :
    momentR n j - momentR (n+2) j = momentR n (j+1) := by
  have h : (↑(n+2*j+3 : ℕ):ℝ) ≠ 0 := by positivity
  have k : (↑(n+1 : ℕ):ℝ) ≠ 0 := by positivity
  unfold momentR
  rw [← mul_div_mul_right _ _ h,← mul_div_mul_right (↑(Poly.numerator j) : ℝ)
    (↑(Poly.denominator (n+2) j) : ℝ) k,← Nat.cast_mul,← Nat.cast_mul,
    ← Nat.cast_mul,← Nat.cast_mul,den_shift,← den_succ n j,Poly.numerator]
  push_cast
  ring

theorem integral_moment (n j : ℕ) :
    (∫ z in (0:ℝ)..1, z^n * (1-z^2)^j) = momentR n j := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero,mul_one,integral_pow,momentR,Poly.numerator,Poly.denominator]
    simp
  | succ j h =>
    have e (z : ℝ) : z^n * (1-z^2)^(j+1) =
        z^n * (1-z^2)^j - z^(n+2)*(1-z^2)^j := by
      rw [pow_succ,pow_add]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub, h n, h (n+2),moment_step]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

end D4.Cell.Flag
