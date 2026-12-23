-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarMean
public import D4Crystallization.LiCells.ScalarMoments

@[expose] public section

/-! A weighted average of powers of a nested convex combination.
The two sums come from separate binomial expansions.
Paper: averages of polynomials, `cells:moments`.
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real Set Finset
set_option maxHeartbeats 1200000

def along (c d v : ℝ) := c*(1-v^2) + d*v^2
def mix (b c d u v : ℝ) := b*(1-u^2) + u^2*along c d v

theorem reg_mix (b c d : ℝ) : Reg (mix b c d) := by
  unfold Reg mix along
  fun_prop

theorem integral_along (c d : ℝ) (n : ℕ) :
    (∫ v in (0:ℝ)..1, (along c d v)^n) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * c^j * d^(n-j) * momentR (2*(n-j)) j := by
  let f (j : ℕ) (v : ℝ) :=
    (n.choose j : ℝ) * c^j * d^(n-j) * (v^(2*(n-j)) * (1-v^2)^j)
  have e (v : ℝ) : (along c d v)^n = ∑ j ∈ range (n+1), f j v := by
    rw [along,add_pow]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    rw [mul_pow,mul_pow,pow_mul]
    ring
  have fi (j : ℕ) (_ : j ∈ range (n+1)) : IntervalIntegrable (f j) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fi]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_moment]

theorem mean_split (a b : ℝ → ℝ) :
    mean (fun u v => a u * b v) =
    (∫ u in (0:ℝ)..1, 2*u*a u) * (∫ v in (0:ℝ)..1, b v) := by
  unfold mean
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

def piece (b c d : ℝ) (n i : ℕ) (u v : ℝ) : ℝ :=
  ((n.choose i : ℝ)*b^i * (u^(2*(n-i))*(1-u^2)^i)) * (along c d v)^(n-i)

theorem mean_piece (b c d : ℝ) (n i : ℕ) :
    mean (piece b c d n i) =
      (n.choose i : ℝ)*b^i * (2*momentR (2*(n-i)+1) i) *
      ∑ j ∈ range (n-i+1), ((n-i).choose j : ℝ) * c^j * d^(n-i-j) * momentR (2*(n-i-j)) j := by
  unfold piece
  rw [mean_split,integral_along]
  congr 1
  rw [← integral_moment,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [pow_succ]
  ring

theorem mean_pow_mix (b c d : ℝ) (n : ℕ) :
    mean (fun u v => (mix b c d u v)^n) = avgPower b c d n := by
  have e (u v : ℝ) : (mix b c d u v)^n = ∑ i ∈ range (n+1), piece b c d n i u v := by
    rw [mix,add_pow]
    refine sum_congr rfl fun i _ => ?_
    unfold piece
    rw [mul_pow,mul_pow,pow_mul]
    ring
  have hp (i : ℕ) (_ : i ∈ range (n+1)) : Reg (piece b c d n i) := by
    unfold Reg piece along
    fun_prop
  simp_rw [e]
  rw [mean_sum hp]
  exact sum_congr rfl fun i _ => mean_piece b c d n i

theorem Reg.value {f : ℝ → ℝ → ℝ} (hf : Reg f) (p : List ℤ) :
    Reg (fun u v => Flag.value p (f u v)) := by
  unfold Flag.value
  exact Reg.sum (a:=fun i u v => coefR p i * f u v ^ i) fun i _ =>
    Reg.cmul _ (hf.pow i)

theorem mean_value (p : List ℤ) (m t r : ℝ) :
    mean (fun u v => value p (mix ((1+2*m)/3) ((1+t)/2) (1-2*r/5) u v)) =
      avg p m t r := by
  let b := (1+2*m)/3
  let c := (1+t)/2
  let d := 1-2*r/5
  let F (n : ℕ) (u v : ℝ) := coefR p n * (mix b c d u v)^n
  have hf (n : ℕ) (_ : n ∈ range p.length) : Reg (F n) :=
    Reg.cmul _ ((reg_mix b c d).pow n)
  unfold value avg
  rw [mean_sum hf]
  refine sum_congr rfl fun n _ => ?_
  unfold F
  rw [mean_cmul,mean_pow_mix]

end D4.Cell.Flag
