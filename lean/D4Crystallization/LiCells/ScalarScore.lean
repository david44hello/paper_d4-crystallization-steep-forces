-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarMean

@[expose] public section

/-! The physical normalized score as a probability integral.
Paper: the angular average, `cells:ranges`. -/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Set Real
set_option maxHeartbeats 900000

variable {a b c d u v s : ℝ}

theorem Reg.q (b c d : ℝ) : Reg (Flag.q b c d) := by
  unfold Reg Flag.q
  fun_prop

theorem contact_fits : Fits 1 (4/3) (3/2) 2 := by constructor <;> norm_num

theorem q_bounds (h : Fits a b c d) (hu : u ∈ unit) (hv : v ∈ unit) :
    a-1 < q b c d u v ∧ 1/3 ≤ q b c d u v ∧ q b c d u v ≤ 1 := by
  have h₁ : u^2 ≤ 1 := by nlinarith [hu.1,hu.2]
  have h₂ : v^2 ≤ 1 := by nlinarith [hv.1,hv.2]
  have m := sub_nonneg.mpr h.bc.le
  have n := sub_nonneg.mpr h.cd.le
  have p : b-1 ≤ q b c d u v := by
    unfold q
    linarith only [mul_nonneg m (sq_nonneg u),mul_nonneg (mul_nonneg n (sq_nonneg u)) (sq_nonneg v)]
  refine ⟨by linarith only [h.ab,p],by linarith only [h.blo,p],?_⟩
  unfold q
  linarith only [h.dhi,mul_le_of_le_one_right m h₁,mul_le_of_le_one_right n h₁,
    mul_le_of_le_one_right (mul_nonneg n (sq_nonneg u)) h₂]

theorem J_cont (hs : 0 ≤ s) : ContinuousOn (J s) unit := by
  let f (t z : ℝ) := z^2 / (1+t*z^2+s*(1-z^2))^2
  have hf : Reg f := by
    unfold Reg f
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have k : 0 ≤ 1-y^2 := by nlinarith [hy.1,hy.2]
    have t : 0 ≤ x := hx.1
    dsimp only
    exact (pow_pos (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hs k)) 2).ne'
  exact hf.continuous_integral

def Jq (a b c d u v : ℝ) := J (a-1) (q b c d u v)
def EqInv (a b c d u v : ℝ) := 1/(√(q b c d u v + 1 - a))^3

theorem reg_Jq (h : Fits a b c d) : Reg (Jq a b c d) := by
  refine (J_cont (sub_nonneg.mpr h.alo)).comp
    (f:=fun p : ℝ × ℝ => q b c d p.1 p.2) (Reg.q b c d) ?_
  intro p hp
  have z := q_bounds h hp.1 hp.2
  exact ⟨by linarith only [z.2.1],z.2.2⟩

theorem reg_EqInv (h : Fits a b c d) : Reg (EqInv a b c d) := by
  unfold Reg EqInv q
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro p hp
  have e : 0 < q b c d p.1 p.2 + 1 - a := by linarith only [(q_bounds h hp.1 hp.2).1]
  exact (pow_pos (sqrt_pos.mpr e) 3).ne'

def angular (a b c d u v : ℝ) := K (a-1) (q b c d u v)

theorem angular_eq (a b c d : ℝ) :
    angular a b c d = fun u v =>
      1 - 72/π^2*Jq a b c d u v + W (a-1)/(2*π) * EqInv a b c d u v := by
  funext u v
  unfold angular K Jq EqInv
  rw [show q b c d u v - (a-1) = q b c d u v + 1 - a by ring]
  ring

theorem reg_angular (h : Fits a b c d) : Reg (angular a b c d) := by
  rw [angular_eq]
  exact ((Reg.const _).sub (Reg.cmul _ (reg_Jq h))).add (Reg.cmul _ (reg_EqInv h))

theorem mean_twice (f : ℝ → ℝ → ℝ) :
    mean f = 2 * ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, u*f u v := by
  unfold mean
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [intervalIntegral.integral_const_mul]
  ring

theorem Jq_eq (a b c d u v : ℝ) :
    Jq a b c d u v =
      ∫ z in (0:ℝ)..1, z^2 / (a + (q b c d u v + 1 - a)*z^2)^2 := by
  unfold Jq J
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [show 1+q b c d u v*z^2+(a-1)*(1-z^2) = a + (q b c d u v + 1 - a)*z^2 by ring]

theorem score_mean (h : Fits a b c d) :
    score a b c d = mean (angular a b c d) := by
  have j := Reg.cmul (72/π^2) (reg_Jq h)
  have e := Reg.cmul (W (a-1)/(2*π)) (reg_EqInv h)
  rw [angular_eq,mean_add ((Reg.const 1).sub j) e,mean_sub (Reg.const 1) j,
    mean_const,mean_cmul,mean_cmul,mean_twice,mean_twice,score,vertex,edge]
  simp_rw [Jq_eq,EqInv,mul_one_div,W,show 1+(a-1) = a by ring]
  ring

end D4.Cell.Flag
