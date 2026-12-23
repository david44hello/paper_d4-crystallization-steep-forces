-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.StretchLower
public import D4Crystallization.LiCells.ScalarMoments

@[expose] public section

/-! The finite polynomial for a stretched vertex is the integrated
polynomial derivative. Both substitutions include their endpoint values.
Paper: the stretch bound, `cells:stretch`.
-/
noncomputable section
namespace D4.Cell.Flag.Stretch
open MeasureTheory Real Set Finset

def part (n i : ℕ) (v w : ℝ) :=
  (n.choose i : ℝ) * (1 / (↑(i+1 : ℕ) : ℝ)) * w^i * v^(n-i)

lemma power_integral (v w : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, (w*t+v)^n) =
      ∑ i ∈ range (n+1), part n i v w := by
  simp_rw [add_pow,mul_pow]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul,integral_pow]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,part,Nat.cast_add,Nat.cast_one]
    ring
  · exact fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _

lemma rate_eq (v w : ℝ) :
    rate v w = ∑ n ∈ range Poly.B5.length, coefR Poly.B5 n *
      ∑ i ∈ range (n+1), part n i v w := by
  unfold rate value
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun n _ => by
      rw [intervalIntegral.integral_const_mul,power_integral]
  · exact fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _

def integrand (s q z : ℝ) := z^2 * (1-z^2) * rate (q*z^2) (s*(1-z^2))

lemma integrand_cont (s q : ℝ) : Continuous (integrand s q) := by
  change Continuous (fun z => z^2 * (1-z^2) * rate (q*z^2) (s*(1-z^2)))
  simp_rw [rate_eq,part]
  fun_prop

lemma expand_term (s q : ℝ) (n i : ℕ) :
    (∫ z in (0:ℝ)..1, z^2*(1-z^2)*part n i (q*z^2) (s*(1-z^2))) =
      part n i q s * momentR (2*(n-i)+2) (i+1) := by
  rw [← integral_moment,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  intro z _
  simp only [part,mul_pow,pow_add,pow_mul]
  ring

lemma integrand_integral (s q : ℝ) :
    (∫ z in (0:ℝ)..1, integrand s q z) = vertex5 s q := by
  have e (z : ℝ) : integrand s q z = ∑ n ∈ range Poly.B5.length,
      coefR Poly.B5 n * ∑ i ∈ range (n+1),
        z^2*(1-z^2)*part n i (q*z^2) (s*(1-z^2)) := by
    rw [integrand,rate_eq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_left_comm,Finset.mul_sum]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum,vertex5]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
    · exact congrArg (coefR Poly.B5 n * ·) (Finset.sum_congr rfl fun i _ => expand_term s q n i)
    · exact fun _ _ => Continuous.intervalIntegrable (by unfold part; fun_prop) _ _
  · exact fun _ _ => Continuous.intervalIntegrable (by unfold part; fun_prop) _ _

end D4.Cell.Flag.Stretch
